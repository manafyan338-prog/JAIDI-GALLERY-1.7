package com.jaidigallery.app

import android.content.ContentUris
import android.content.Context
import android.graphics.Bitmap
import android.graphics.BitmapFactory
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.Matrix
import android.media.ThumbnailUtils
import android.os.Build
import android.provider.MediaStore
import android.util.Size
import android.widget.ImageView
import androidx.exifinterface.media.ExifInterface
import androidx.recyclerview.widget.RecyclerView
import coil.load
import coil.request.CachePolicy
import coil.size.Scale
import com.caverock.androidsvg.SVG
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.withContext
import java.io.ByteArrayOutputStream
import java.io.File
import java.io.FileInputStream
import java.io.RandomAccessFile
import java.util.Locale

/**
 * Ultra-lightweight offline media decoder (API 24 -> API 35+).
 * Supported Image Formats (7 ONLY): JPG, JPEG, PNG, WEBP, GIF, SVG, DNG.
 * Zero TIFF libraries, zero ExoPlayer/MediaMetadataRetriever video engines, zero ICO/WBMP parsers.
 * Videos rely solely on Android's pre-cached OS MediaStore thumbnail lookup for folder preview.
 */
object SafeMediaDecoder {

    private val RAW_EXTENSIONS = setOf("dng")
    private val SVG_EXTENSIONS = setOf("svg")
    private val VIDEO_EXTENSIONS = setOf("mp4", "mkv", "webm", "mov", "3gp")

    const val GRID_THUMB_SIZE = 400
    const val MAX_VIEWER_DECODE_SIZE = 2560
    const val MAX_GL_TEXTURE_SIZE = 4096
    private const val MAX_RAW_SCAN_BYTES = 16L * 1024L * 1024L

    @JvmStatic
    fun isRawExtension(ext: String): Boolean = RAW_EXTENSIONS.contains(ext.lowercase(Locale.ROOT))

    @JvmStatic
    fun isSvgExtension(ext: String): Boolean = SVG_EXTENSIONS.contains(ext.lowercase(Locale.ROOT))

    @JvmStatic
    fun isVideoExtension(ext: String): Boolean = VIDEO_EXTENSIONS.contains(ext.lowercase(Locale.ROOT))

    @JvmStatic
    fun needsNativePreviewBridge(ext: String): Boolean = isRawExtension(ext)

    @JvmStatic
    fun loadGridThumbnail(imageView: ImageView, file: File) {
        try {
            imageView.load(file) {
                size(GRID_THUMB_SIZE, GRID_THUMB_SIZE)
                scale(Scale.FILL)
                decoderDispatcher(Dispatchers.IO)
                fetcherDispatcher(Dispatchers.IO)
                memoryCachePolicy(CachePolicy.ENABLED)
                diskCachePolicy(CachePolicy.ENABLED)
                crossfade(false)
                placeholder(R.drawable.ic_media_fallback)
                error(R.drawable.ic_media_fallback)
                fallback(R.drawable.ic_media_fallback)
            }
        } catch (_: Throwable) {
            try {
                imageView.setImageResource(R.drawable.ic_media_fallback)
            } catch (_: Throwable) {
            }
        }
    }

    @JvmStatic
    fun optimizeRecyclerView(recyclerView: RecyclerView) {
        try {
            recyclerView.setHasFixedSize(true)
            recyclerView.setItemViewCacheSize(30)
            recyclerView.recycledViewPool.setMaxRecycledViews(0, 48)
        } catch (_: Throwable) {
        }
    }

    suspend fun decodeThumbnail(path: String, maxSize: Int = GRID_THUMB_SIZE): Bitmap? =
        withContext(Dispatchers.IO) {
            decodeThumbnailBlocking(path, maxSize)
        }

    @JvmStatic
    fun decodeThumbnailBlocking(path: String, maxSize: Int = GRID_THUMB_SIZE): Bitmap? =
        decodeThumbnailBlocking(null, path, maxSize)

    @JvmStatic
    fun decodeThumbnailBlocking(context: Context?, path: String, maxSize: Int = GRID_THUMB_SIZE): Bitmap? {
        return try {
            val file = File(path)
            if (!file.exists() || !file.isFile || !file.canRead()) return null
            val ext = file.extension.lowercase(Locale.ROOT)
            when {
                isVideoExtension(ext) -> loadOsVideoThumbnailOnly(context, file.absolutePath, maxSize)
                isRawExtension(ext) -> decodeDngPreview(file.absolutePath, maxSize)
                isSvgExtension(ext) -> decodeSvgThumbnail(file.absolutePath, maxSize)
                else -> decodeStandardThumbnail(file.absolutePath, maxSize)
            }
        } catch (_: Throwable) {
            null
        }
    }

    @JvmStatic
    fun decodeThumbnailBytesBlocking(path: String, maxSize: Int = GRID_THUMB_SIZE): ByteArray? =
        decodeThumbnailBytesBlocking(null, path, maxSize)

    @JvmStatic
    fun decodeThumbnailBytesBlocking(context: Context?, path: String, maxSize: Int = GRID_THUMB_SIZE): ByteArray? {
        var bmp: Bitmap? = null
        return try {
            bmp = decodeThumbnailBlocking(context, path, maxSize) ?: return null
            val quality = if (maxSize <= GRID_THUMB_SIZE) 82 else 92
            ByteArrayOutputStream().use { out ->
                bmp.compress(Bitmap.CompressFormat.JPEG, quality, out)
                out.toByteArray()
            }
        } catch (_: Throwable) {
            null
        } finally {
            try {
                if (bmp != null && !bmp.isRecycled) bmp.recycle()
            } catch (_: Throwable) {
            }
        }
    }

    @JvmStatic
    fun decodeBitmapForFullView(path: String, maxSize: Int = 4096): Bitmap? =
        decodeThumbnailBlocking(null, path, minOf(maxSize, MAX_GL_TEXTURE_SIZE))

    /**
     * Fetches pre-cached OS thumbnail via ContentResolver.loadThumbnail, falling back to
     * Android's built-in ThumbnailUtils.createVideoThumbnail (no video playback engine).
     */
    private fun loadOsVideoThumbnailOnly(context: Context?, path: String, maxSize: Int): Bitmap? {
        if (context != null) {
            try {
                val cr = context.contentResolver
                val proj = arrayOf(MediaStore.Video.Media._ID)
                val sel = "${MediaStore.Video.Media.DATA}=?"
                cr.query(MediaStore.Video.Media.EXTERNAL_CONTENT_URI, proj, sel, arrayOf(path), null)?.use { c ->
                    if (c.moveToFirst()) {
                        val id = c.getLong(0)
                        val bmp = if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
                            val uri = ContentUris.withAppendedId(MediaStore.Video.Media.EXTERNAL_CONTENT_URI, id)
                            cr.loadThumbnail(uri, Size(maxSize, maxSize), null)
                        } else {
                            @Suppress("DEPRECATION")
                            MediaStore.Video.Thumbnails.getThumbnail(
                                cr,
                                id,
                                MediaStore.Video.Thumbnails.MINI_KIND,
                                null
                            )
                        }
                        if (bmp != null) return downscaleIfNeeded(bmp, maxSize)
                    }
                }
            } catch (_: Throwable) {
            }
        }
        return try {
            val file = File(path)
            if (!file.exists() || !file.canRead()) return null
            val bmp = if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
                ThumbnailUtils.createVideoThumbnail(file, Size(maxSize, maxSize), null)
            } else {
                @Suppress("DEPRECATION")
                ThumbnailUtils.createVideoThumbnail(path, MediaStore.Images.Thumbnails.MINI_KIND)
            }
            if (bmp != null) downscaleIfNeeded(bmp, maxSize) else null
        } catch (_: Throwable) {
            null
        }
    }

    /**
     * Lightweight DNG embedded-JPEG preview extractor (zero TIFF/LibRaw library).
     */
    private fun decodeDngPreview(path: String, maxSize: Int): Bitmap? {
        try {
            val exif = ExifInterface(path)
            val embedded = exif.thumbnailBitmap ?: run {
                val bytes = exif.thumbnailBytes
                if (bytes != null && bytes.isNotEmpty()) {
                    decodeByteArrayDownsampled(bytes, 0, bytes.size, maxSize)
                } else {
                    null
                }
            }
            if (embedded != null && !embedded.isRecycled && embedded.width > 0 && embedded.height > 0) {
                if (maxOf(embedded.width, embedded.height) >= minOf(240, maxSize)) {
                    return applyExifOrientation(path, downscaleIfNeeded(embedded, maxSize))
                } else {
                    try { embedded.recycle() } catch (_: Throwable) {}
                }
            }
        } catch (_: Throwable) {
        }

        try {
            val embeddedJpeg = extractLargestEmbeddedJpeg(path, maxSize)
            if (embeddedJpeg != null) {
                return applyExifOrientation(path, downscaleIfNeeded(embeddedJpeg, maxSize))
            }
        } catch (_: Throwable) {
        }

        return decodeStandardThumbnail(path, maxSize)
    }

    private fun extractLargestEmbeddedJpeg(path: String, maxSize: Int): Bitmap? {
        val file = File(path)
        if (!file.exists() || !file.canRead()) return null
        val scanLen = minOf(file.length(), MAX_RAW_SCAN_BYTES).toInt()
        if (scanLen < 1024) return null

        val buf = try {
            ByteArray(scanLen)
        } catch (_: OutOfMemoryError) {
            return null
        }
        RandomAccessFile(file, "r").use { raf ->
            var offset = 0
            while (offset < scanLen) {
                val r = raf.read(buf, offset, scanLen - offset)
                if (r <= 0) break
                offset += r
            }
        }

        var bestStart = -1
        var bestEnd = -1
        var bestLen = 0
        var i = 0
        while (i < scanLen - 16) {
            if (buf[i] == 0xFF.toByte() && buf[i + 1] == 0xD8.toByte() && buf[i + 2] == 0xFF.toByte()) {
                val start = i
                var j = i + 3
                var foundEnd = -1
                while (j < scanLen - 1) {
                    if (buf[j] == 0xFF.toByte() && buf[j + 1] == 0xD9.toByte()) {
                        foundEnd = j + 2
                        break
                    }
                    j++
                }
                if (foundEnd > start) {
                    val len = foundEnd - start
                    if (len in 8_192..16_000_000 && len > bestLen) {
                        val bounds = BitmapFactory.Options().apply { inJustDecodeBounds = true }
                        BitmapFactory.decodeByteArray(buf, start, len, bounds)
                        if (bounds.outWidth >= 160 && bounds.outHeight >= 120) {
                            bestStart = start
                            bestEnd = foundEnd
                            bestLen = len
                        }
                    }
                    i = foundEnd
                    continue
                }
            }
            i++
        }

        if (bestStart >= 0 && bestEnd > bestStart) {
            return decodeByteArrayDownsampled(buf, bestStart, bestEnd - bestStart, minOf(maxSize, MAX_VIEWER_DECODE_SIZE))
        }
        return null
    }

    private fun decodeSvgThumbnail(path: String, maxSize: Int): Bitmap? {
        return try {
            val svg = FileInputStream(path).use { SVG.getFromInputStream(it) } ?: return null
            val vb = svg.documentViewBox
            val rawW = when {
                svg.documentWidth > 0f -> svg.documentWidth
                vb != null && vb.width() > 0f -> vb.width()
                else -> maxSize.toFloat()
            }
            val rawH = when {
                svg.documentHeight > 0f -> svg.documentHeight
                vb != null && vb.height() > 0f -> vb.height()
                else -> maxSize.toFloat()
            }
            val scale = maxSize.toFloat() / maxOf(rawW, rawH, 1f)
            val w = maxOf(1, (rawW * scale).toInt())
            val h = maxOf(1, (rawH * scale).toInt())
            val bmp = Bitmap.createBitmap(w, h, Bitmap.Config.ARGB_8888)
            val canvas = Canvas(bmp)
            canvas.drawColor(Color.WHITE)
            svg.setDocumentWidth(w.toFloat())
            svg.setDocumentHeight(h.toFloat())
            svg.renderToCanvas(canvas)
            bmp
        } catch (_: Throwable) {
            null
        }
    }

    private fun decodeByteArrayDownsampled(bytes: ByteArray, offset: Int, length: Int, maxSize: Int): Bitmap? {
        val bounds = BitmapFactory.Options().apply { inJustDecodeBounds = true }
        BitmapFactory.decodeByteArray(bytes, offset, length, bounds)
        if (bounds.outWidth <= 0 || bounds.outHeight <= 0) return null
        val opts = BitmapFactory.Options().apply {
            inSampleSize = calculateInSampleSize(bounds.outWidth, bounds.outHeight, maxSize, maxSize)
            inPreferredConfig = if (maxSize <= GRID_THUMB_SIZE) Bitmap.Config.RGB_565 else Bitmap.Config.ARGB_8888
        }
        return BitmapFactory.decodeByteArray(bytes, offset, length, opts)
    }

    private fun decodeStandardThumbnail(path: String, maxSize: Int): Bitmap? {
        return try {
            val bounds = BitmapFactory.Options().apply {
                inJustDecodeBounds = true
            }
            BitmapFactory.decodeFile(path, bounds)
            if (bounds.outWidth <= 0 || bounds.outHeight <= 0) {
                try {
                    FileInputStream(path).use { fis ->
                        BitmapFactory.decodeStream(fis, null, bounds)
                    }
                } catch (_: Throwable) {
                }
            }
            if (bounds.outWidth <= 0 || bounds.outHeight <= 0) return null

            val safeMax = minOf(maxOf(1, maxSize), MAX_GL_TEXTURE_SIZE)
            val isUltraHighRes = maxOf(bounds.outWidth, bounds.outHeight) >= 4000
            var sampleSize = calculateInSampleSize(bounds.outWidth, bounds.outHeight, safeMax, safeMax)
            var config = if (safeMax <= GRID_THUMB_SIZE || isUltraHighRes) {
                Bitmap.Config.RGB_565
            } else {
                Bitmap.Config.ARGB_8888
            }

            var bmp: Bitmap? = null
            var attempt = 0
            while (attempt < 4 && bmp == null) {
                val opts = BitmapFactory.Options().apply {
                    inSampleSize = sampleSize
                    inPreferredConfig = config
                }
                bmp = try {
                    val direct = BitmapFactory.decodeFile(path, opts)
                    direct ?: try {
                        FileInputStream(path).use { fis ->
                            BitmapFactory.decodeStream(fis, null, opts)
                        }
                    } catch (_: Throwable) {
                        null
                    }
                } catch (_: OutOfMemoryError) {
                    sampleSize = maxOf(2, sampleSize * 2)
                    config = Bitmap.Config.RGB_565
                    null
                }
                if (bmp == null) {
                    sampleSize = maxOf(2, sampleSize * 2)
                    config = Bitmap.Config.RGB_565
                }
                attempt++
            }
            if (bmp == null) return null
            val scaled = downscaleIfNeeded(bmp, safeMax)
            applyExifOrientation(path, scaled)
        } catch (_: Throwable) {
            null
        }
    }

    private fun applyExifOrientation(path: String, src: Bitmap): Bitmap {
        return try {
            if (src.isRecycled) return src
            val exif = ExifInterface(path)
            val orientation = exif.getAttributeInt(
                ExifInterface.TAG_ORIENTATION,
                ExifInterface.ORIENTATION_NORMAL
            )
            val matrix = Matrix()
            when (orientation) {
                ExifInterface.ORIENTATION_ROTATE_90 -> matrix.postRotate(90f)
                ExifInterface.ORIENTATION_ROTATE_180 -> matrix.postRotate(180f)
                ExifInterface.ORIENTATION_ROTATE_270 -> matrix.postRotate(270f)
                ExifInterface.ORIENTATION_FLIP_HORIZONTAL -> matrix.postScale(-1f, 1f)
                ExifInterface.ORIENTATION_FLIP_VERTICAL -> matrix.postScale(1f, -1f)
                ExifInterface.ORIENTATION_TRANSPOSE -> {
                    matrix.postRotate(90f)
                    matrix.postScale(-1f, 1f)
                }
                ExifInterface.ORIENTATION_TRANSVERSE -> {
                    matrix.postRotate(270f)
                    matrix.postScale(-1f, 1f)
                }
                else -> return src
            }
            val rotated = Bitmap.createBitmap(src, 0, 0, src.width, src.height, matrix, true)
            if (rotated != src) {
                try { src.recycle() } catch (_: Throwable) {}
            }
            rotated
        } catch (_: Throwable) {
            src
        }
    }

    private fun downscaleIfNeeded(src: Bitmap, maxSize: Int): Bitmap {
        return try {
            if (src.isRecycled || src.width <= 0 || src.height <= 0) return src
            val safeMax = minOf(maxOf(1, maxSize), MAX_GL_TEXTURE_SIZE)
            val largest = maxOf(src.width, src.height)
            if (largest <= safeMax) return src
            val ratio = safeMax.toFloat() / largest.toFloat()
            val w = maxOf(1, (src.width * ratio).toInt())
            val h = maxOf(1, (src.height * ratio).toInt())
            val scaled = Bitmap.createScaledBitmap(src, w, h, true)
            if (scaled != src) {
                try { src.recycle() } catch (_: Throwable) {}
            }
            scaled
        } catch (_: Throwable) {
            src
        }
    }

    private fun calculateInSampleSize(width: Int, height: Int, reqW: Int, reqH: Int): Int {
        var inSampleSize = 1
        if (height > reqH || width > reqW) {
            val halfH = height / 2
            val halfW = width / 2
            while (halfH / inSampleSize >= reqH && halfW / inSampleSize >= reqW) {
                inSampleSize *= 2
            }
        }
        return maxOf(1, inSampleSize)
    }
}
