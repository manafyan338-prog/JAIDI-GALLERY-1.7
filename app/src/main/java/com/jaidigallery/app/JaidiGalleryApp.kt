package com.jaidigallery.app

import android.app.Application
import android.os.Build
import coil.ImageLoader
import coil.ImageLoaderFactory
import coil.decode.GifDecoder
import coil.decode.ImageDecoderDecoder
import coil.decode.SvgDecoder
import coil.disk.DiskCache
import coil.memory.MemoryCache

/**
 * Global Application configuring lightweight Coil 2.7.0 for 60fps/120fps scrolling:
 * - 25% RAM memory cache
 * - 250 MB disk cache
 * - Native ImageDecoderDecoder on API 28+, GifDecoder on API 24-27
 * - SvgDecoder for vector artwork
 */
class JaidiGalleryApp : Application(), ImageLoaderFactory {

    override fun newImageLoader(): ImageLoader {
        return ImageLoader.Builder(this)
            .memoryCache {
                MemoryCache.Builder(this)
                    .maxSizePercent(0.25)
                    .build()
            }
            .diskCache {
                DiskCache.Builder()
                    .directory(cacheDir.resolve("jaidi_image_cache"))
                    .maxSizeBytes(250L * 1024L * 1024L)
                    .build()
            }
            .components {
                if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.P) {
                    add(ImageDecoderDecoder.Factory())
                } else {
                    add(GifDecoder.Factory())
                }
                add(SvgDecoder.Factory())
            }
            .allowHardware(Build.VERSION.SDK_INT >= Build.VERSION_CODES.P)
            .crossfade(false)
            .error(R.drawable.ic_media_fallback)
            .fallback(R.drawable.ic_media_fallback)
            .build()
    }
}
