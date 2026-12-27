package com.jaidigallery.app;

import android.Manifest;
import android.annotation.SuppressLint;
import android.app.Activity;
import android.app.ActivityManager;
import android.app.RecoverableSecurityException;
import android.app.WallpaperManager;
import android.content.ClipData;
import android.content.ComponentName;
import android.content.ContentResolver;
import android.content.ContentUris;
import android.content.ContentValues;
import android.content.Context;
import android.content.Intent;
import android.content.SharedPreferences;
import android.content.pm.ActivityInfo;
import android.content.pm.PackageManager;
import android.content.pm.ResolveInfo;
import android.database.ContentObserver;
import android.database.Cursor;
import android.graphics.Bitmap;
import android.graphics.BitmapFactory;
import android.graphics.Color;
import android.graphics.Rect;
import android.media.AudioManager;
import android.media.MediaScannerConnection;
import android.net.Uri;
import android.os.Build;
import android.os.Bundle;
import android.os.Environment;
import android.os.Handler;
import android.os.Looper;
import android.os.Process;
import android.provider.MediaStore;
import android.provider.Settings;
import android.util.Base64;
import android.util.LruCache;
import android.util.Size;
import android.view.View;
import android.view.ViewGroup;
import android.view.WindowManager;
import android.view.animation.DecelerateInterpolator;
import android.webkit.JavascriptInterface;
import android.webkit.MimeTypeMap;
import android.webkit.ValueCallback;
import android.webkit.WebChromeClient;
import android.webkit.WebResourceRequest;
import android.webkit.WebResourceResponse;
import android.webkit.WebSettings;
import android.webkit.WebView;
import android.webkit.WebViewClient;
import android.widget.Toast;

import androidx.activity.OnBackPressedCallback;
import androidx.activity.result.ActivityResultLauncher;
import androidx.activity.result.IntentSenderRequest;
import androidx.activity.result.contract.ActivityResultContracts;
import androidx.annotation.NonNull;
import androidx.annotation.Nullable;
import androidx.appcompat.app.AppCompatActivity;
import androidx.core.content.ContextCompat;
import androidx.core.content.FileProvider;
import androidx.core.graphics.Insets;
import androidx.core.view.ViewCompat;
import androidx.core.view.WindowCompat;
import androidx.core.view.WindowInsetsCompat;
import androidx.core.view.WindowInsetsControllerCompat;
import androidx.documentfile.provider.DocumentFile;
import androidx.exifinterface.media.ExifInterface;
import androidx.webkit.WebViewAssetLoader;

import com.google.mlkit.vision.common.InputImage;
import com.google.mlkit.vision.text.Text;
import com.google.mlkit.vision.text.TextRecognition;
import com.google.mlkit.vision.text.TextRecognizer;
import com.google.mlkit.vision.text.latin.TextRecognizerOptions;

import org.json.JSONArray;
import org.json.JSONObject;

import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.File;
import java.io.FileInputStream;
import java.io.FileOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.security.MessageDigest;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.Comparator;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Iterator;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.CountDownLatch;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.Semaphore;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicBoolean;

public class MainActivity extends AppCompatActivity {

    private static final String ASSET_HOST = "appassets.androidplatform.net";
    private static final String START_URL = "https://" + ASSET_HOST + "/index.html";
    private static final String LOCAL_PREFIX = "/__local/";

    private static final Set<String> IMAGE_EXTS = new HashSet<>(Arrays.asList(
            "jpg", "jpeg", "png", "webp", "gif", "svg", "dng"
    ));

    private static final Set<String> RAW_PRO_EXTS = new HashSet<>(Collections.singletonList(
            "dng"
    ));

    private static final Set<String> VIDEO_EXTS = new HashSet<>(Arrays.asList(
            "mp4", "mkv", "webm", "mov", "3gp"
    ));

    private LruCache<String, byte[]> thumbMemoryCache;
    private final ConcurrentHashMap<String, Uri> mediaUriCache = new ConcurrentHashMap<>();
    private final ConcurrentHashMap<String, String> folderPathCache = new ConcurrentHashMap<>();
    private final AtomicBoolean scanInFlight = new AtomicBoolean(false);
    private final AtomicBoolean scanPending = new AtomicBoolean(false);
    private final AtomicBoolean scanForcePending = new AtomicBoolean(false);
    private volatile long lastScanFinishedMs = 0L;
    private volatile String lastMediaSignature = "";
    private ContentObserver mediaStoreObserver;
    private final Handler mediaObserverHandler = new Handler(Looper.getMainLooper());
    private final Runnable debouncedRescanRunnable = () -> scanDeviceMediaAsync(false);
    private volatile String pendingTrashPath = null;
    private volatile List<String> pendingBatchPaths = null;
    private volatile boolean pendingBatchSkipTrash = false;
    private volatile String pendingMoveSrcPath = null;
    private volatile String pendingMoveDstPath = null;
    private volatile String pendingMoveDstFolder = null;
    private volatile List<String> pendingBatchMoveSrcs = null;
    private volatile List<String> pendingBatchMoveDsts = null;
    private volatile String pendingBatchMoveFolder = null;
    private volatile JSONArray pendingBatchMoveAlreadyOk = null;
    private volatile String pendingRestorePath = null;

    private static final String PREFS_NAME = "jaidi_gallery_prefs";
    private static final String PREFS_KEY_JSON = "settings_snapshot_json";
    private static final String PREFS_KEY_SD_TREE_URI = "saf_sd_tree_uri";
    private static final String PREFS_KEY_TRASH_MANIFEST = "trash_manifest_json";
    private static final String PREFS_KEY_MEDIA_SIG = "media_store_sig";
    private static final String MEDIA_INDEX_CACHE_FILE = "media_index_cache.json";
    private static final long SPLASH_DURATION_MS = 650L;

    private WebView webView;
    private View splashOverlay;
    private WebViewAssetLoader assetLoader;
    private ValueCallback<Uri[]> fileUploadCallback;
    private final ExecutorService executor = Executors.newFixedThreadPool(6);
    private final ExecutorService preloadExecutor = Executors.newFixedThreadPool(4);
    private final ExecutorService ocrExecutor = Executors.newSingleThreadExecutor();
    private final ExecutorService fileOpExecutor = Executors.newSingleThreadExecutor();
    private final ExecutorService duplicateExecutor = Executors.newSingleThreadExecutor();
    private final Semaphore thumbDecodePermits = new Semaphore(10);
    private volatile File thumbDiskDir;
    private final Handler splashHandler = new Handler(Looper.getMainLooper());
    private Runnable splashHideRunnable;
    private Runnable splashForceHideRunnable;
    private boolean splashDismissed = false;
    private boolean lastStorageGranted = false;
    private boolean lastSdCardGranted = false;

    private final ActivityResultLauncher<IntentSenderRequest> trashRequestLauncher =
            registerForActivityResult(new ActivityResultContracts.StartIntentSenderForResult(), result -> {
                boolean ok = (result.getResultCode() == Activity.RESULT_OK);

                // Case 1: Pending Scoped Storage Restore from system Trash
                if (pendingRestorePath != null) {
                    String rPath = pendingRestorePath;
                    pendingRestorePath = null;
                    if (ok) {
                        MediaScannerConnection.scanFile(MainActivity.this, new String[]{rPath}, null, null);
                        scanDeviceMediaAsync();
                    }
                    notifyRestoreResult(rPath, ok);
                    return;
                }

                // Case 2: Pending Move cleanup (source deletion after destination copy succeeded)
                if (pendingMoveSrcPath != null) {
                    String mSrc = pendingMoveSrcPath;
                    String mDst = pendingMoveDstPath;
                    String mFolder = pendingMoveDstFolder;
                    pendingMoveSrcPath = null;
                    pendingMoveDstPath = null;
                    pendingMoveDstFolder = null;
                    if (ok) {
                        purgeMediaStoreEntry(mSrc, getExtension(mSrc));
                        evictThumbCacheForPath(mSrc);
                        MediaScannerConnection.scanFile(MainActivity.this, new String[]{mSrc, mDst}, null, null);
                        scanDeviceMediaAsync();
                    }
                    notifyMoveResult(mSrc, mDst, mFolder, ok);
                    return;
                }

                // Case 2b: Pending Batch Move cleanup (ONE single system dialog for all remaining sources)
                if (pendingBatchMoveSrcs != null) {
                    List<String> srcs = pendingBatchMoveSrcs;
                    List<String> dsts = pendingBatchMoveDsts != null ? pendingBatchMoveDsts : Collections.<String>emptyList();
                    String fld = pendingBatchMoveFolder != null ? pendingBatchMoveFolder : "";
                    JSONArray itemsArr = pendingBatchMoveAlreadyOk != null ? pendingBatchMoveAlreadyOk : new JSONArray();
                    pendingBatchMoveSrcs = null;
                    pendingBatchMoveDsts = null;
                    pendingBatchMoveFolder = null;
                    pendingBatchMoveAlreadyOk = null;
                    JSONObject res = new JSONObject();
                    try {
                        List<String> toScan = new ArrayList<>();
                        if (ok) {
                            for (int i = 0; i < srcs.size(); i++) {
                                String sPath = srcs.get(i);
                                String dPath = i < dsts.size() ? dsts.get(i) : "";
                                if (sPath != null && !sPath.isEmpty()) {
                                    purgeMediaStoreEntry(sPath, getExtension(sPath));
                                    evictThumbCacheForPath(sPath);
                                    toScan.add(sPath);
                                }
                                if (dPath != null && !dPath.isEmpty()) {
                                    toScan.add(dPath);
                                    JSONObject item = new JSONObject();
                                    item.put("srcPath", sPath);
                                    item.put("dstPath", dPath);
                                    item.put("dstFolder", fld);
                                    itemsArr.put(item);
                                }
                            }
                            if (!toScan.isEmpty()) {
                                MediaScannerConnection.scanFile(MainActivity.this, toScan.toArray(new String[0]), null, null);
                            }
                            scanDeviceMediaAsync();
                            res.put("ok", itemsArr.length() > 0);
                            res.put("items", itemsArr);
                            res.put("failedCount", 0);
                        } else {
                            // Roll back only the unconfirmed deferred copies so originals stay safe with zero dupes
                            for (String dPath : dsts) {
                                if (dPath == null || dPath.isEmpty()) continue;
                                try {
                                    File cf = new File(dPath);
                                    if (cf.exists()) cf.delete();
                                    purgeMediaStoreEntry(dPath, getExtension(dPath));
                                } catch (Throwable ignored) {}
                            }
                            res.put("ok", itemsArr.length() > 0);
                            res.put("items", itemsArr);
                            res.put("failedCount", srcs.size());
                            res.put("error", "Cancelled — original files kept");
                        }
                    } catch (Throwable ignored) {}
                    notifyBatchFileOpComplete("move", res.toString());
                    return;
                }

                // Case 3: Batch delete / Recycle Bin request (Android 11-15+ single system prompt for all URIs)
                if (pendingBatchPaths != null) {
                    List<String> batch = pendingBatchPaths;
                    boolean skipTrash = pendingBatchSkipTrash;
                    pendingBatchPaths = null;
                    pendingBatchSkipTrash = false;
                    if (ok) {
                        List<String> verified = new ArrayList<>();
                        for (String bp : batch) {
                            if (bp == null || bp.isEmpty()) continue;
                            File f = new File(bp);
                            // On API 30+, createTrashRequest hides the file; on createDeleteRequest, file is removed
                            if (skipTrash) {
                                if (f.exists()) {
                                    try { f.delete(); } catch (Throwable ignored) {}
                                }
                                purgeMediaStoreEntry(bp, getExtension(bp));
                            } else {
                                mediaUriCache.remove(bp);
                            }
                            evictThumbCacheForPath(bp);
                            verified.add(bp);
                        }
                        if (!verified.isEmpty()) {
                            MediaScannerConnection.scanFile(MainActivity.this, verified.toArray(new String[0]), null, null);
                        }
                        scanDeviceMediaAsync();
                        if (!skipTrash) notifyTrashUpdated();
                        notifyBatchTrashResult(verified, true, skipTrash);
                    } else {
                        notifyBatchTrashResult(batch, false, skipTrash);
                    }
                    return;
                }

                // Case 4: Legacy single-item delete / trash request
                String path = pendingTrashPath;
                boolean skipTrash = pendingBatchSkipTrash;
                pendingTrashPath = null;
                pendingBatchSkipTrash = false;
                if (ok && path != null && !path.isEmpty()) {
                    if (skipTrash) {
                        File f = new File(path);
                        if (f.exists()) {
                            try { f.delete(); } catch (Throwable ignored) {}
                        }
                        purgeMediaStoreEntry(path, getExtension(path));
                    } else {
                        mediaUriCache.remove(path);
                    }
                    evictThumbCacheForPath(path);
                    MediaScannerConnection.scanFile(MainActivity.this, new String[]{path}, null, null);
                    scanDeviceMediaAsync();
                    if (!skipTrash) notifyTrashUpdated();
                    notifyBatchTrashResult(Collections.singletonList(path), true, skipTrash);
                } else {
                    notifyTrashResult(path, false);
                }
            });

    private final ActivityResultLauncher<Intent> sdCardTreeLauncher =
            registerForActivityResult(new ActivityResultContracts.StartActivityForResult(), result -> {
                boolean granted = false;
                if (result.getResultCode() == Activity.RESULT_OK && result.getData() != null) {
                    Uri treeUri = result.getData().getData();
                    if (treeUri != null) {
                        try {
                            int flags = result.getData().getFlags()
                                    & (Intent.FLAG_GRANT_READ_URI_PERMISSION | Intent.FLAG_GRANT_WRITE_URI_PERMISSION);
                            if (flags == 0) {
                                flags = Intent.FLAG_GRANT_READ_URI_PERMISSION | Intent.FLAG_GRANT_WRITE_URI_PERMISSION;
                            }
                            getContentResolver().takePersistableUriPermission(treeUri, flags);
                            getSharedPreferences(PREFS_NAME, Context.MODE_PRIVATE)
                                    .edit()
                                    .putString(PREFS_KEY_SD_TREE_URI, treeUri.toString())
                                    .apply();
                            granted = true;
                        } catch (Throwable ignored) {
                        }
                    }
                }
                notifySdCardAccessChanged(granted || hasPersistedSdCardAccess());
            });

    private final ActivityResultLauncher<String[]> permissionLauncher =
            registerForActivityResult(new ActivityResultContracts.RequestMultiplePermissions(), result -> {
                boolean granted = false;
                for (Boolean ok : result.values()) {
                    if (Boolean.TRUE.equals(ok)) {
                        granted = true;
                        break;
                    }
                }
                if (granted) {
                    lastStorageGranted = true;
                    notifyPermissionChanged(true);
                    scanDeviceMediaAsync();
                } else {
                    boolean hasAny = hasStorageAccess();
                    lastStorageGranted = hasAny;
                    notifyPermissionChanged(hasAny);
                }
            });

    private final ActivityResultLauncher<Intent> filePickerLauncher =
            registerForActivityResult(new ActivityResultContracts.StartActivityForResult(), result -> {
                if (fileUploadCallback == null) return;
                Uri[] uris = null;
                if (result.getResultCode() == Activity.RESULT_OK && result.getData() != null) {
                    Intent data = result.getData();
                    if (data.getClipData() != null) {
                        int count = data.getClipData().getItemCount();
                        uris = new Uri[count];
                        for (int i = 0; i < count; i++) {
                            uris[i] = data.getClipData().getItemAt(i).getUri();
                        }
                    } else if (data.getData() != null) {
                        uris = new Uri[]{data.getData()};
                    }
                }
                fileUploadCallback.onReceiveValue(uris);
                fileUploadCallback = null;
            });

    @SuppressLint("SetJavaScriptEnabled")
    @Override
    protected void onCreate(@Nullable Bundle savedInstanceState) {
        super.onCreate(savedInstanceState);

        initThumbMemoryCache();
        lastStorageGranted = hasStorageAccess();
        lastSdCardGranted = hasPersistedSdCardAccess();
        registerMediaStoreObserver();
        WindowCompat.setDecorFitsSystemWindows(getWindow(), false);
        applySystemBarsTheme(readSavedIsLightTheme());

        setContentView(R.layout.activity_main);
        View rootContainer = findViewById(R.id.root_container);
        if (rootContainer != null) {
            ViewCompat.setOnApplyWindowInsetsListener(rootContainer, (v, insets) -> {
                Insets safe = insets.getInsets(
                        WindowInsetsCompat.Type.systemBars()
                                | WindowInsetsCompat.Type.displayCutout()
                                | WindowInsetsCompat.Type.ime()
                );
                v.setPadding(safe.left, safe.top, safe.right, safe.bottom);
                return WindowInsetsCompat.CONSUMED;
            });
            ViewCompat.requestApplyInsets(rootContainer);
        }
        webView = findViewById(R.id.webview);
        if (webView == null) {
            finish();
            return;
        }
        webView.setBackgroundColor(Color.BLACK);

        // Start native pure-black splash screen (720ms + 220ms fade)
        setupNativeSplashOverlay(savedInstanceState == null);

        // Composition wrapper (AssetsPathHandler is final in androidx.webkit 1.11.0)
        final WebViewAssetLoader.AssetsPathHandler rawAssets =
                new WebViewAssetLoader.AssetsPathHandler(this);
        assetLoader = new WebViewAssetLoader.Builder()
                .setDomain(ASSET_HOST)
                .addPathHandler("/", path -> {
                    String clean = path.startsWith("/") ? path.substring(1) : path;
                    if (clean.isEmpty()) clean = "index.html";
                    return rawAssets.handle("www/" + clean);
                })
                .build();

        WebSettings settings = webView.getSettings();
        settings.setJavaScriptEnabled(true);
        settings.setDomStorageEnabled(true);
        settings.setDatabaseEnabled(true);
        settings.setAllowFileAccess(false);
        settings.setAllowContentAccess(true);
        settings.setSupportZoom(false);
        settings.setBuiltInZoomControls(false);
        settings.setDisplayZoomControls(false);
        settings.setLoadWithOverviewMode(true);
        settings.setUseWideViewPort(true);
        settings.setCacheMode(WebSettings.LOAD_DEFAULT);
        settings.setMixedContentMode(WebSettings.MIXED_CONTENT_NEVER_ALLOW);
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.M) {
            settings.setOffscreenPreRaster(true);
        }
        webView.setLayerType(View.LAYER_TYPE_HARDWARE, null);
        webView.setVerticalScrollBarEnabled(false);
        webView.setHorizontalScrollBarEnabled(false);
        webView.setOverScrollMode(View.OVER_SCROLL_NEVER);

        webView.addJavascriptInterface(new JaidiGalleryBridge(), "JaidiGallery");

        webView.setWebViewClient(new WebViewClient() {
            @Nullable
            @Override
            public WebResourceResponse shouldInterceptRequest(WebView view, WebResourceRequest request) {
                Uri uri = request.getUrl();
                if (ASSET_HOST.equals(uri.getHost())) {
                    String uriPath = uri.getPath();
                    if (uriPath != null && uriPath.startsWith(LOCAL_PREFIX)) {
                        boolean wantFull = "1".equals(uri.getQueryParameter("full"));
                        boolean wantThumb = !wantFull && "1".equals(uri.getQueryParameter("thumb"));
                        // Use getEncodedPath() so filenames literally containing %20 or % are decoded ONCE cleanly
                        String encPath = uri.getEncodedPath();
                        String rawTail = (encPath != null && encPath.startsWith(LOCAL_PREFIX))
                                ? encPath.substring(LOCAL_PREFIX.length())
                                : uriPath.substring(LOCAL_PREFIX.length());
                        boolean alreadyDecoded = (encPath == null || !encPath.startsWith(LOCAL_PREFIX));
                        return serveLocalMediaFile(rawTail, alreadyDecoded, wantThumb);
                    }
                    WebResourceResponse res = assetLoader.shouldInterceptRequest(uri);
                    if (res != null) return res;
                    // SPA fallback for unknown app routes
                    if (uriPath != null && !uriPath.contains(".")) {
                        return rawAssets.handle("www/index.html");
                    }
                }
                return super.shouldInterceptRequest(view, request);
            }

            @Override
            public void onPageFinished(WebView view, String url) {
                super.onPageFinished(view, url);
                if (splashDismissed && splashOverlay != null && splashOverlay.getVisibility() != View.GONE) {
                    splashOverlay.setVisibility(View.GONE);
                }
            }

            @Override
            public boolean onRenderProcessGone(WebView view, android.webkit.RenderProcessGoneDetail detail) {
                try {
                    if (view != null && isAlive()) {
                        view.reload();
                    }
                } catch (Throwable ignored) {
                }
                return true;
            }

            @Override
            public boolean shouldOverrideUrlLoading(WebView view, WebResourceRequest request) {
                Uri uri = request.getUrl();
                if (ASSET_HOST.equals(uri.getHost())) {
                    return false;
                }
                openExternalUri(uri);
                return true;
            }
        });

        webView.setWebChromeClient(new WebChromeClient() {
            @Override
            public boolean onShowFileChooser(WebView view, ValueCallback<Uri[]> callback,
                                             FileChooserParams params) {
                if (fileUploadCallback != null) {
                    fileUploadCallback.onReceiveValue(null);
                }
                fileUploadCallback = callback;
                try {
                    Intent intent = params.createIntent();
                    filePickerLauncher.launch(intent);
                    return true;
                } catch (Exception e) {
                    fileUploadCallback = null;
                    return false;
                }
            }
        });

        getOnBackPressedDispatcher().addCallback(this, new OnBackPressedCallback(true) {
            @Override
            public void handleOnBackPressed() {
                if (webView != null) {
                    webView.evaluateJavascript(
                            "window.__jgOnBackPressed ? window.__jgOnBackPressed() : false;",
                            value -> {
                                if (!isAlive()) return;
                                if (!"true".equals(value)) {
                                    if (webView != null && webView.canGoBack()) {
                                        webView.goBack();
                                    } else {
                                        finish();
                                    }
                                }
                            }
                    );
                } else {
                    finish();
                }
            }
        });

        if (savedInstanceState == null) {
            webView.loadUrl(START_URL);
        } else {
            webView.restoreState(savedInstanceState);
        }
    }

    @Override
    protected void onSaveInstanceState(@NonNull Bundle outState) {
        super.onSaveInstanceState(outState);
        try {
            if (webView != null) webView.saveState(outState);
        } catch (Throwable ignored) {
        }
    }

    @Override
    protected void onDestroy() {
        try {
            if (splashHideRunnable != null) {
                splashHandler.removeCallbacks(splashHideRunnable);
                splashHideRunnable = null;
            }
            if (splashForceHideRunnable != null) {
                splashHandler.removeCallbacks(splashForceHideRunnable);
                splashForceHideRunnable = null;
            }
            splashHandler.removeCallbacksAndMessages(null);
            mediaObserverHandler.removeCallbacksAndMessages(null);
            if (mediaStoreObserver != null) {
                getContentResolver().unregisterContentObserver(mediaStoreObserver);
                mediaStoreObserver = null;
            }
        } catch (Throwable ignored) {
        }
        try { executor.shutdownNow(); } catch (Throwable ignored) {}
        try { preloadExecutor.shutdownNow(); } catch (Throwable ignored) {}
        try { ocrExecutor.shutdownNow(); } catch (Throwable ignored) {}
        try { fileOpExecutor.shutdownNow(); } catch (Throwable ignored) {}
        try { duplicateExecutor.shutdownNow(); } catch (Throwable ignored) {}
        try {
            if (fileUploadCallback != null) {
                fileUploadCallback.onReceiveValue(null);
                fileUploadCallback = null;
            }
        } catch (Throwable ignored) {
        }
        if (webView != null) {
            try {
                View parent = (View) webView.getParent();
                if (parent instanceof ViewGroup) {
                    ((ViewGroup) parent).removeView(webView);
                }
                webView.stopLoading();
                webView.clearHistory();
                webView.removeAllViews();
                webView.destroy();
            } catch (Throwable ignored) {
            }
            webView = null;
        }
        if (splashOverlay != null) {
            try {
                View logoCard = findViewById(R.id.splash_logo_card);
                View companyLogo = findViewById(R.id.splash_company_logo);
                if (logoCard != null) logoCard.animate().cancel();
                if (companyLogo != null) companyLogo.animate().cancel();
                splashOverlay.animate().cancel();
            } catch (Throwable ignored) {
            }
            splashOverlay = null;
        }
        try {
            if (thumbMemoryCache != null) {
                thumbMemoryCache.evictAll();
                thumbMemoryCache = null;
            }
        } catch (Throwable ignored) {
        }
        super.onDestroy();
    }

    @Override
    protected void onResume() {
        super.onResume();
        boolean currentGranted = hasStorageAccess();
        if (currentGranted != lastStorageGranted) {
            lastStorageGranted = currentGranted;
            notifyPermissionChanged(currentGranted);
            if (currentGranted) {
                scanDeviceMediaAsync();
            }
        } else if (currentGranted && (System.currentTimeMillis() - lastScanFinishedMs > 4000L)) {
            // Silently check lightweight MediaStore signature and refresh only if media changed
            scanDeviceMediaAsync(false);
        }
        boolean currentSdGranted = hasPersistedSdCardAccess();
        if (currentSdGranted != lastSdCardGranted) {
            lastSdCardGranted = currentSdGranted;
            notifySdCardAccessChanged(currentSdGranted);
        }
        // Keep Recycle Bin subtitle count accurate whenever returning to the app
        notifyTrashUpdated();
    }

    private void registerMediaStoreObserver() {
        if (mediaStoreObserver != null) return;
        try {
            mediaStoreObserver = new ContentObserver(mediaObserverHandler) {
                @Override
                public void onChange(boolean selfChange) {
                    scheduleDebouncedRescan();
                }

                @Override
                public void onChange(boolean selfChange, @Nullable Uri uri) {
                    scheduleDebouncedRescan();
                }
            };
            ContentResolver cr = getContentResolver();
            cr.registerContentObserver(MediaStore.Images.Media.EXTERNAL_CONTENT_URI, true, mediaStoreObserver);
            cr.registerContentObserver(MediaStore.Video.Media.EXTERNAL_CONTENT_URI, true, mediaStoreObserver);
        } catch (Throwable ignored) {
        }
    }

    private void scheduleDebouncedRescan() {
        if (!isAlive() || !hasStorageAccess()) return;
        mediaObserverHandler.removeCallbacks(debouncedRescanRunnable);
        mediaObserverHandler.postDelayed(debouncedRescanRunnable, 500L);
    }

    private boolean isAlive() {
        return !isFinishing() && !isDestroyed();
    }

    private boolean readSavedIsLightTheme() {
        try {
            SharedPreferences prefs = getSharedPreferences(PREFS_NAME, Context.MODE_PRIVATE);
            String raw = prefs.getString(PREFS_KEY_JSON, "");
            if (raw != null && !raw.isEmpty()) {
                JSONObject obj = new JSONObject(raw);
                return "light".equals(obj.optString("appTheme"));
            }
        } catch (Throwable ignored) {
        }
        return false;
    }

    private void applySystemBarsTheme(boolean isLight) {
        try {
            int barColor = isLight ? Color.parseColor("#F3F5F9") : Color.BLACK;
            getWindow().setStatusBarColor(barColor);
            getWindow().setNavigationBarColor(barColor);
            WindowInsetsControllerCompat controller =
                    new WindowInsetsControllerCompat(getWindow(), getWindow().getDecorView());
            controller.setAppearanceLightStatusBars(isLight);
            controller.setAppearanceLightNavigationBars(isLight);
            View root = findViewById(R.id.root_container);
            if (root != null) root.setBackgroundColor(barColor);
            if (webView != null) webView.setBackgroundColor(barColor);
        } catch (Throwable ignored) {
        }
    }

    private void setupNativeSplashOverlay(boolean shouldShow) {
        splashOverlay = findViewById(R.id.splash_overlay);
        if (splashOverlay == null) return;
        if (!shouldShow) {
            splashOverlay.setVisibility(View.GONE);
            splashDismissed = true;
            return;
        }
        splashDismissed = false;
        splashOverlay.setVisibility(View.VISIBLE);
        splashOverlay.setAlpha(1f);

        final View logoCard = findViewById(R.id.splash_logo_card);
        final View companyLogo = findViewById(R.id.splash_company_logo);

        // Clean standard static splash screen (no scale, glow, or motion effects)
        if (logoCard != null) {
            logoCard.setAlpha(1f);
            logoCard.setScaleX(1f);
            logoCard.setScaleY(1f);
        }

        if (companyLogo != null) {
            companyLogo.setAlpha(1f);
            companyLogo.setTranslationY(0f);
        }

        // Smooth opacity fade straight into main screen (plus hard fallback if animations are disabled)
        splashOverlay.setOnClickListener(v -> dismissSplashOverlay());
        splashHideRunnable = this::dismissSplashOverlay;
        splashForceHideRunnable = () -> {
            if (!isAlive() || splashOverlay == null) return;
            splashDismissed = true;
            try { splashOverlay.animate().cancel(); } catch (Throwable ignored) {}
            splashOverlay.setAlpha(0f);
            splashOverlay.setVisibility(View.GONE);
        };
        splashHandler.postDelayed(splashHideRunnable, SPLASH_DURATION_MS);
        splashHandler.postDelayed(splashForceHideRunnable, SPLASH_DURATION_MS + 350L);
    }

    private void dismissSplashOverlay() {
        if (splashDismissed || !isAlive()) return;
        splashDismissed = true;
        if (splashHideRunnable != null) {
            splashHandler.removeCallbacks(splashHideRunnable);
            splashHideRunnable = null;
        }
        if (splashOverlay == null) return;
        splashOverlay.animate()
                .alpha(0f)
                .setDuration(220L)
                .setInterpolator(new DecelerateInterpolator(1.4f))
                .withEndAction(() -> {
                    if (splashOverlay != null) {
                        splashOverlay.setVisibility(View.GONE);
                    }
                    if (splashForceHideRunnable != null) {
                        splashHandler.removeCallbacks(splashForceHideRunnable);
                        splashForceHideRunnable = null;
                    }
                })
                .start();
    }

    private void notifyPermissionChanged(boolean granted) {
        runOnUiThread(() -> {
            if (!isAlive() || webView == null) return;
            try {
                webView.evaluateJavascript(
                        "window.__jgOnPermissionChanged && window.__jgOnPermissionChanged(" + (granted ? "true" : "false") + ");",
                        null
                );
            } catch (Throwable ignored) {
            }
        });
    }

    private String hashCacheKey(String input) {
        try {
            MessageDigest md = MessageDigest.getInstance("SHA-256");
            byte[] digest = md.digest(input.getBytes("UTF-8"));
            StringBuilder sb = new StringBuilder(32);
            for (int i = 0; i < 16 && i < digest.length; i++) {
                sb.append(String.format(Locale.ROOT, "%02x", digest[i] & 0xFF));
            }
            return sb.toString();
        } catch (Throwable t) {
            return String.valueOf(input.hashCode() & 0x7fffffff);
        }
    }

    private void initThumbMemoryCache() {
        int cacheBytes = 24 * 1024 * 1024;
        try {
            ActivityManager am = (ActivityManager) getSystemService(Context.ACTIVITY_SERVICE);
            if (am != null) {
                int memClassMb = Math.max(64, am.getMemoryClass());
                int quarterBytes = (memClassMb / 4) * 1024 * 1024;
                cacheBytes = Math.max(16 * 1024 * 1024, Math.min(64 * 1024 * 1024, quarterBytes));
            }
        } catch (Throwable ignored) {
        }
        thumbMemoryCache = new LruCache<String, byte[]>(cacheBytes) {
            @Override
            protected int sizeOf(String key, byte[] value) {
                return value != null ? value.length : 0;
            }
        };
    }

    private void notifyTrashResult(@Nullable String path, boolean ok) {
        runOnUiThread(() -> {
            if (!isAlive() || webView == null || path == null) return;
            try {
                String safePath = JSONObject.quote(path);
                webView.evaluateJavascript(
                        "window.__jgOnTrashResult && window.__jgOnTrashResult(" + safePath + ", " + (ok ? "true" : "false") + ");",
                        null
                );
            } catch (Throwable ignored) {
            }
        });
    }

    private void notifyBatchTrashResult(@Nullable List<String> paths, boolean ok, boolean skippedTrash) {
        runOnUiThread(() -> {
            if (!isAlive() || webView == null || paths == null || paths.isEmpty()) return;
            try {
                JSONArray arr = new JSONArray();
                for (String p : paths) {
                    if (p != null && !p.isEmpty()) arr.put(p);
                }
                String safeJson = JSONObject.quote(arr.toString());
                webView.evaluateJavascript(
                        "window.__jgOnBatchTrashResult && window.__jgOnBatchTrashResult(" + safeJson + ", " + (ok ? "true" : "false") + ", " + (skippedTrash ? "true" : "false") + ");",
                        null
                );
            } catch (Throwable ignored) {
            }
        });
    }

    private void notifyMoveResult(@Nullable String srcPath, @Nullable String dstPath, @Nullable String dstFolder, boolean ok) {
        runOnUiThread(() -> {
            if (!isAlive() || webView == null || srcPath == null) return;
            try {
                webView.evaluateJavascript(
                        "window.__jgOnMoveResult && window.__jgOnMoveResult("
                                + JSONObject.quote(srcPath) + ", "
                                + JSONObject.quote(dstPath != null ? dstPath : "") + ", "
                                + JSONObject.quote(dstFolder != null ? dstFolder : "") + ", "
                                + (ok ? "true" : "false") + ");",
                        null
                );
            } catch (Throwable ignored) {
            }
        });
    }

    private void notifyRestoreResult(@Nullable String originalPath, boolean ok) {
        runOnUiThread(() -> {
            if (!isAlive() || webView == null || originalPath == null) return;
            try {
                webView.evaluateJavascript(
                        "window.__jgOnRestoreResult && window.__jgOnRestoreResult("
                                + JSONObject.quote(originalPath) + ", "
                                + (ok ? "true" : "false") + ");",
                        null
                );
            } catch (Throwable ignored) {
            }
        });
    }

    private void notifyFileOpProgress(String op, int done, int total, String currentName) {
        runOnUiThread(() -> {
            if (!isAlive() || webView == null) return;
            try {
                String safeName = JSONObject.quote(currentName != null ? currentName : "");
                webView.evaluateJavascript(
                        "window.__jgOnFileOpProgress && window.__jgOnFileOpProgress("
                                + JSONObject.quote(op) + "," + done + "," + total + "," + safeName + ");",
                        null
                );
            } catch (Throwable ignored) {
            }
        });
    }

    private void notifyBatchFileOpComplete(String op, String resultJson) {
        runOnUiThread(() -> {
            if (!isAlive() || webView == null) return;
            try {
                webView.evaluateJavascript(
                        "window.__jgOnBatchFileOpComplete && window.__jgOnBatchFileOpComplete("
                                + JSONObject.quote(op) + "," + JSONObject.quote(resultJson != null ? resultJson : "{}") + ");",
                        null
                );
            } catch (Throwable ignored) {
            }
        });
    }

    private void notifyTrashUpdated() {
        executor.execute(() -> {
            String json = buildTrashItemsJson();
            runOnUiThread(() -> {
                if (!isAlive() || webView == null) return;
                try {
                    webView.evaluateJavascript(
                            "window.__jgOnTrashUpdated && window.__jgOnTrashUpdated("
                                    + JSONObject.quote(json) + ");",
                            null
                    );
                } catch (Throwable ignored) {
                }
            });
        });
    }

    private void notifyDuplicatesScanned(String resultJson) {
        runOnUiThread(() -> {
            if (!isAlive() || webView == null) return;
            try {
                webView.evaluateJavascript(
                        "window.__jgOnDuplicatesScanned && window.__jgOnDuplicatesScanned("
                                + JSONObject.quote(resultJson != null ? resultJson : "{\"groups\":[],\"totalDuplicates\":0}") + ");",
                        null
                );
            } catch (Throwable ignored) {
            }
        });
    }

    private String bytesToHex(byte[] bytes) {
        char[] hexChars = "0123456789abcdef".toCharArray();
        char[] out = new char[bytes.length * 2];
        for (int i = 0; i < bytes.length; i++) {
            int v = bytes[i] & 0xFF;
            out[i * 2] = hexChars[v >>> 4];
            out[i * 2 + 1] = hexChars[v & 0x0F];
        }
        return new String(out);
    }

    @Nullable
    private String computeSha256Partial(File file) {
        try {
            long len = file.length();
            if (len <= 0L) return null;
            MessageDigest md = MessageDigest.getInstance("SHA-256");
            byte[] buf = new byte[65536];
            try (java.io.RandomAccessFile raf = new java.io.RandomAccessFile(file, "r")) {
                int head = raf.read(buf, 0, (int) Math.min(buf.length, len));
                if (head > 0) md.update(buf, 0, head);
                if (len > 131072L) {
                    raf.seek(len - 65536L);
                    int tail = raf.read(buf, 0, 65536);
                    if (tail > 0) md.update(buf, 0, tail);
                }
            }
            return bytesToHex(md.digest());
        } catch (Throwable ignored) {
            return null;
        }
    }

    @Nullable
    private String computeSha256Full(File file) {
        try {
            if (file.length() <= 0L) return null;
            MessageDigest md = MessageDigest.getInstance("SHA-256");
            byte[] buf = new byte[65536];
            try (InputStream in = new FileInputStream(file)) {
                int n;
                while ((n = in.read(buf)) > 0) {
                    md.update(buf, 0, n);
                }
            }
            return bytesToHex(md.digest());
        } catch (Throwable ignored) {
            return null;
        }
    }

    private String buildTrashItemsJson() {
        JSONArray out = new JSONArray();
        try {
            JSONObject manifest = readTrashManifest();
            boolean manifestDirty = false;
            Set<String> seenTrashPaths = new HashSet<>();
            List<String> staleKeys = new ArrayList<>();

            Iterator<String> keys = manifest.keys();
            while (keys.hasNext()) {
                String originalPath = keys.next();
                Object raw = manifest.opt(originalPath);
                String trashPath = extractTrashPath(raw);
                if (trashPath == null || trashPath.isEmpty()) {
                    staleKeys.add(originalPath);
                    manifestDirty = true;
                    continue;
                }
                File tf = new File(trashPath);
                if (!tf.exists() || !tf.isFile()) {
                    staleKeys.add(originalPath);
                    manifestDirty = true;
                    continue;
                }
                seenTrashPaths.add(tf.getAbsolutePath());

                long deletedAtMs = tf.lastModified();
                long sizeBytes = tf.length();
                if (raw instanceof JSONObject) {
                    JSONObject j = (JSONObject) raw;
                    long d = j.optLong("deletedAtMs", 0L);
                    if (d > 0L) deletedAtMs = d;
                }
                File origFile = new File(originalPath);
                String name = origFile.getName();
                if (name == null || name.isEmpty()) name = tf.getName();
                String ext = getExtension(name);
                String type = VIDEO_EXTS.contains(ext) ? "video" : "image";
                String parent = origFile.getParentFile() != null ? origFile.getParentFile().getName() : "Recycle Bin";
                String encoded = Uri.encode(tf.getAbsolutePath().startsWith("/") ? tf.getAbsolutePath().substring(1) : tf.getAbsolutePath(), "/");

                JSONObject item = new JSONObject();
                item.put("id", "trash_" + originalPath.hashCode());
                item.put("name", name);
                item.put("path", originalPath);
                item.put("folder", parent);
                item.put("type", type);
                item.put("ext", ext);
                item.put("isRawOrPro", RAW_PRO_EXTS.contains(ext));
                item.put("sizeBytes", sizeBytes);
                item.put("width", 0);
                item.put("height", 0);
                item.put("dateTakenMs", tf.lastModified());
                item.put("lastModifiedMs", tf.lastModified());
                item.put("deletedAtMs", deletedAtMs);
                item.put("src", "https://" + ASSET_HOST + LOCAL_PREFIX + encoded);
                out.put(item);
            }

            for (String k : staleKeys) {
                manifest.remove(k);
            }
            if (manifestDirty) {
                writeTrashManifest(manifest);
            }

            File trashRoot = getExternalFilesDir(null);
            if (trashRoot != null) {
                for (String dirName : new String[]{".RecycleBin", ".jaidi_trash"}) {
                    File dir = new File(trashRoot, dirName);
                    if (!dir.exists() || !dir.isDirectory()) continue;
                    File[] files = dir.listFiles();
                    if (files == null) continue;
                    for (File f : files) {
                        if (!f.isFile() || seenTrashPaths.contains(f.getAbsolutePath())) continue;
                        String name = f.getName();
                        if (name.startsWith(".")) continue;
                        String ext = getExtension(name);
                        if (!IMAGE_EXTS.contains(ext) && !VIDEO_EXTS.contains(ext)) continue;
                        String encoded = Uri.encode(f.getAbsolutePath().startsWith("/") ? f.getAbsolutePath().substring(1) : f.getAbsolutePath(), "/");
                        JSONObject item = new JSONObject();
                        item.put("id", "trash_orphan_" + f.getAbsolutePath().hashCode());
                        item.put("name", name);
                        item.put("path", f.getAbsolutePath());
                        item.put("folder", "Recycle Bin");
                        item.put("type", VIDEO_EXTS.contains(ext) ? "video" : "image");
                        item.put("ext", ext);
                        item.put("isRawOrPro", RAW_PRO_EXTS.contains(ext));
                        item.put("sizeBytes", f.length());
                        item.put("width", 0);
                        item.put("height", 0);
                        item.put("dateTakenMs", f.lastModified());
                        item.put("lastModifiedMs", f.lastModified());
                        item.put("deletedAtMs", f.lastModified());
                        item.put("src", "https://" + ASSET_HOST + LOCAL_PREFIX + encoded);
                        out.put(item);
                    }
                }
            }
        } catch (Throwable ignored) {
        }
        return out.toString();
    }

    private void evictThumbCacheForPath(@Nullable String path) {
        if (path == null || path.isEmpty() || thumbMemoryCache == null) return;
        try {
            if ("all".equals(path) || "trash".equals(path)) {
                thumbMemoryCache.evictAll();
                return;
            }
            if ("batch".equals(path)) {
                return;
            }
            String prefix = path + ":";
            for (String key : new ArrayList<>(thumbMemoryCache.snapshot().keySet())) {
                if (key != null && key.startsWith(prefix)) {
                    thumbMemoryCache.remove(key);
                }
            }
        } catch (Throwable ignored) {
        }
    }

    private void purgeMediaStoreEntry(@Nullable String path, String ext) {
        if (path == null || path.isEmpty()) return;
        try {
            // Never call ContentResolver.delete on a file that still exists on disk (avoids system delete prompt)
            File checkFile = new File(path);
            if (checkFile.exists() && checkFile.isFile()) return;
            ContentResolver cr = getContentResolver();
            Set<String> variants = new HashSet<>();
            variants.add(path);
            try {
                variants.add(new File(path).getCanonicalPath());
            } catch (Throwable ignored) {
            }
            try {
                String primary = Environment.getExternalStorageDirectory().getAbsolutePath();
                if (path.startsWith(primary + "/")) {
                    variants.add("/sdcard/" + path.substring(primary.length() + 1));
                } else if (path.startsWith("/sdcard/")) {
                    variants.add(primary + "/" + path.substring("/sdcard/".length()));
                }
            } catch (Throwable ignored) {
            }
            for (String v : variants) {
                mediaUriCache.remove(v);
            }

            List<Uri> collections = new ArrayList<>();
            boolean isVideo = VIDEO_EXTS.contains(ext);
            boolean isImage = IMAGE_EXTS.contains(ext);
            List<String> volumeNames = new ArrayList<>();
            volumeNames.add("external");
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
                try {
                    for (String vol : MediaStore.getExternalVolumeNames(this)) {
                        if (vol != null && !volumeNames.contains(vol)) volumeNames.add(vol);
                    }
                } catch (Throwable ignored) {
                }
            }
            for (String vol : volumeNames) {
                if (isVideo) collections.add(MediaStore.Video.Media.getContentUri(vol));
                else if (isImage) collections.add(MediaStore.Images.Media.getContentUri(vol));
                collections.add(MediaStore.Files.getContentUri(vol));
            }
            String sel = MediaStore.MediaColumns.DATA + "=?";
            for (Uri col : collections) {
                for (String v : variants) {
                    try {
                        cr.delete(col, sel, new String[]{v});
                    } catch (Throwable ignored) {
                    }
                }
            }
        } catch (Throwable ignored) {
        }
    }

    private JSONObject readTrashManifest() {
        try {
            SharedPreferences prefs = getSharedPreferences(PREFS_NAME, Context.MODE_PRIVATE);
            String raw = prefs.getString(PREFS_KEY_TRASH_MANIFEST, "{}");
            return new JSONObject(raw != null && !raw.isEmpty() ? raw : "{}");
        } catch (Throwable ignored) {
            return new JSONObject();
        }
    }

    private void writeTrashManifest(JSONObject manifest) {
        try {
            SharedPreferences prefs = getSharedPreferences(PREFS_NAME, Context.MODE_PRIVATE);
            prefs.edit().putString(PREFS_KEY_TRASH_MANIFEST, manifest.toString()).apply();
        } catch (Throwable ignored) {
        }
    }

    @Nullable
    private File getRecycleBinDir() {
        File trashRoot = getExternalFilesDir(null);
        if (trashRoot == null) return null;
        File dir = new File(trashRoot, ".RecycleBin");
        if (!dir.exists()) {
            try { dir.mkdirs(); } catch (Throwable ignored) {}
        }
        try {
            File nomedia = new File(dir, ".nomedia");
            if (!nomedia.exists()) nomedia.createNewFile();
        } catch (Throwable ignored) {
        }
        return dir;
    }

    private void recordTrashMapping(String originalPath, String trashFilePath) {
        try {
            JSONObject manifest = readTrashManifest();
            JSONObject entry = new JSONObject();
            File tf = new File(trashFilePath);
            entry.put("trashPath", trashFilePath);
            entry.put("deletedAtMs", System.currentTimeMillis());
            entry.put("sizeBytes", tf.exists() ? tf.length() : 0L);
            manifest.put(originalPath, entry);
            writeTrashManifest(manifest);
            notifyTrashUpdated();
        } catch (Throwable ignored) {
        }
    }

    @Nullable
    private String extractTrashPath(Object rawVal) {
        if (rawVal instanceof JSONObject) {
            String p = ((JSONObject) rawVal).optString("trashPath", "");
            return p.isEmpty() ? null : p;
        }
        if (rawVal instanceof String) {
            String s = ((String) rawVal).trim();
            if (s.startsWith("{")) {
                try {
                    String p = new JSONObject(s).optString("trashPath", "");
                    return p.isEmpty() ? null : p;
                } catch (Throwable ignored) {
                }
            }
            return s.isEmpty() ? null : s;
        }
        return null;
    }

    @Nullable
    private String popTrashMapping(String originalPath) {
        try {
            JSONObject manifest = readTrashManifest();
            if (manifest.has(originalPath)) {
                Object raw = manifest.opt(originalPath);
                manifest.remove(originalPath);
                writeTrashManifest(manifest);
                return extractTrashPath(raw);
            }
        } catch (Throwable ignored) {
        }
        return null;
    }

    @Nullable
    private Uri findTrashedMediaStoreUri(String path, String ext) {
        if (Build.VERSION.SDK_INT < Build.VERSION_CODES.R) return null;
        try {
            ContentResolver cr = getContentResolver();
            boolean isVideo = VIDEO_EXTS.contains(ext);
            Uri col = isVideo ? MediaStore.Video.Media.EXTERNAL_CONTENT_URI : MediaStore.Images.Media.EXTERNAL_CONTENT_URI;
            Bundle args = new Bundle();
            args.putInt(MediaStore.QUERY_ARG_MATCH_TRASHED, MediaStore.MATCH_ONLY);
            args.putString(ContentResolver.QUERY_ARG_SQL_SELECTION, MediaStore.MediaColumns.DATA + "=?");
            args.putStringArray(ContentResolver.QUERY_ARG_SQL_SELECTION_ARGS, new String[]{path});
            try (Cursor c = cr.query(col, new String[]{MediaStore.MediaColumns._ID}, args, null)) {
                if (c != null && c.moveToFirst()) {
                    long id = c.getLong(0);
                    return ContentUris.withAppendedId(col, id);
                }
            }
        } catch (Throwable ignored) {
        }
        return null;
    }

    private void notifySdCardAccessChanged(boolean granted) {
        runOnUiThread(() -> {
            if (!isAlive() || webView == null) return;
            try {
                webView.evaluateJavascript(
                        "window.__jgOnSdCardAccessChanged && window.__jgOnSdCardAccessChanged(" + (granted ? "true" : "false") + ");",
                        null
                );
            } catch (Throwable ignored) {
            }
        });
    }

    private boolean isRemovableSdPath(String path) {
        try {
            if (path == null || path.isEmpty()) return false;
            String canonical = new File(path).getCanonicalPath();
            String primary = Environment.getExternalStorageDirectory().getCanonicalPath();
            return canonical.startsWith("/storage/")
                    && !canonical.startsWith(primary)
                    && !canonical.startsWith("/storage/emulated/");
        } catch (Throwable t) {
            return path != null && path.startsWith("/storage/") && !path.startsWith("/storage/emulated/");
        }
    }

    private boolean hasPersistedSdCardAccess() {
        try {
            SharedPreferences prefs = getSharedPreferences(PREFS_NAME, Context.MODE_PRIVATE);
            String saved = prefs.getString(PREFS_KEY_SD_TREE_URI, "");
            if (saved == null || saved.isEmpty()) return false;
            Uri uri = Uri.parse(saved);
            for (android.content.UriPermission perm : getContentResolver().getPersistedUriPermissions()) {
                if (perm.getUri().equals(uri) && perm.isWritePermission()) {
                    DocumentFile doc = DocumentFile.fromTreeUri(this, uri);
                    return doc != null && doc.canWrite();
                }
            }
        } catch (Throwable ignored) {
        }
        return false;
    }

    @Nullable
    private DocumentFile findSafDocument(File file) {
        try {
            SharedPreferences prefs = getSharedPreferences(PREFS_NAME, Context.MODE_PRIVATE);
            String saved = prefs.getString(PREFS_KEY_SD_TREE_URI, "");
            if (saved == null || saved.isEmpty()) return null;
            Uri treeUri = Uri.parse(saved);
            DocumentFile root = DocumentFile.fromTreeUri(this, treeUri);
            if (root == null || !root.canWrite()) return null;

            String canonical = file.getCanonicalPath();
            if (!canonical.startsWith("/storage/")) return null;
            int secondSlash = canonical.indexOf('/', "/storage/".length());
            if (secondSlash < 0 || secondSlash + 1 >= canonical.length()) return null;
            String rel = canonical.substring(secondSlash + 1);

            // Handle grants made to either the SD card root OR a subfolder (e.g. "178C-1E10:DCIM")
            String docId = "";
            try {
                if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.LOLLIPOP) {
                    docId = android.provider.DocumentsContract.getTreeDocumentId(treeUri);
                }
            } catch (Throwable ignored) {
            }
            if (docId != null && docId.contains(":")) {
                String treeSub = docId.substring(docId.indexOf(':') + 1);
                while (treeSub.startsWith("/")) treeSub = treeSub.substring(1);
                while (treeSub.endsWith("/")) treeSub = treeSub.substring(0, treeSub.length() - 1);
                if (!treeSub.isEmpty()) {
                    if (rel.equals(treeSub)) {
                        return root;
                    }
                    if (rel.startsWith(treeSub + "/")) {
                        rel = rel.substring(treeSub.length() + 1);
                    } else if (rel.toLowerCase(Locale.ROOT).startsWith((treeSub + "/").toLowerCase(Locale.ROOT))) {
                        rel = rel.substring(treeSub.length() + 1);
                    }
                }
            }

            String[] parts = rel.split("/");
            DocumentFile current = root;
            for (String part : parts) {
                if (part.isEmpty()) continue;
                DocumentFile next = current.findFile(part);
                if (next == null) {
                    return null;
                }
                current = next;
            }
            return current;
        } catch (Throwable ignored) {
        }
        return null;
    }

    private boolean deleteViaSaf(File file) {
        try {
            DocumentFile target = findSafDocument(file);
            if (target != null && target.isFile() && target.delete()) {
                MediaScannerConnection.scanFile(MainActivity.this, new String[]{file.getAbsolutePath()}, null, null);
                return true;
            }
        } catch (Throwable ignored) {
        }
        return false;
    }

    @Nullable
    private Uri findMediaStoreUri(String path, String ext) {
        try {
            ContentResolver cr = getContentResolver();
            File f = new File(path);
            String canonical = path;
            try {
                canonical = f.getCanonicalPath();
            } catch (Throwable ignored) {
            }
            boolean isVideo = VIDEO_EXTS.contains(ext);
            boolean isImage = IMAGE_EXTS.contains(ext);

            // Build candidate path variants (handles /sdcard <-> /storage/emulated/0 symlinks)
            Set<String> pathVariants = new HashSet<>();
            pathVariants.add(path);
            pathVariants.add(canonical);
            try {
                String primary = Environment.getExternalStorageDirectory().getAbsolutePath();
                if (canonical.startsWith(primary + "/")) {
                    pathVariants.add("/sdcard/" + canonical.substring(primary.length() + 1));
                } else if (path.startsWith("/sdcard/")) {
                    pathVariants.add(primary + "/" + path.substring("/sdcard/".length()));
                }
            } catch (Throwable ignored) {
            }

            // Always search TYPED Images/Video collections FIRST across all volumes.
            // Android 11-15 createDeleteRequest()/createTrashRequest() require typed media URIs
            // (passing a raw MediaStore.Files URI can throw IllegalArgumentException).
            List<Uri> typedCollections = new ArrayList<>();
            List<Uri> filesCollections = new ArrayList<>();
            List<String> volumeNames = new ArrayList<>();
            volumeNames.add("external");
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
                try {
                    Set<String> vols = MediaStore.getExternalVolumeNames(this);
                    for (String vol : vols) {
                        if (vol != null && !volumeNames.contains(vol)) {
                            volumeNames.add(vol);
                        }
                    }
                } catch (Throwable ignored) {
                }
            }
            for (String vol : volumeNames) {
                if (isVideo) {
                    typedCollections.add(MediaStore.Video.Media.getContentUri(vol));
                } else if (isImage) {
                    typedCollections.add(MediaStore.Images.Media.getContentUri(vol));
                }
                filesCollections.add(MediaStore.Files.getContentUri(vol));
            }

            String[] proj = new String[]{MediaStore.MediaColumns._ID, MediaStore.MediaColumns.DATA};
            String sel = MediaStore.MediaColumns.DATA + "=?";
            // Pass 1: exact DATA match in typed Images/Video collections
            for (Uri col : typedCollections) {
                for (String arg : pathVariants) {
                    try (Cursor c = cr.query(col, proj, sel, new String[]{arg}, null)) {
                        if (c != null && c.moveToFirst()) {
                            return ContentUris.withAppendedId(col, c.getLong(0));
                        }
                    } catch (Throwable ignored) {
                    }
                }
            }

            // Pass 2: DISPLAY_NAME + parent folder suffix in typed collections (case-insensitive)
            String fileName = f.getName();
            String parentName = f.getParentFile() != null ? f.getParentFile().getName() : "";
            String expectedSuffixLower = ((parentName.isEmpty() ? "" : "/" + parentName) + "/" + fileName).toLowerCase(Locale.ROOT);
            String canonicalLower = canonical.toLowerCase(Locale.ROOT);
            String pathLower = path.toLowerCase(Locale.ROOT);
            String nameSel = MediaStore.MediaColumns.DISPLAY_NAME + "=?";
            for (Uri col : typedCollections) {
                try (Cursor c = cr.query(col, proj, nameSel, new String[]{fileName}, null)) {
                    if (c != null) {
                        while (c.moveToNext()) {
                            long id = c.getLong(0);
                            String data = c.getString(1);
                            if (data != null) {
                                String lower = data.toLowerCase(Locale.ROOT);
                                if (lower.equals(canonicalLower)
                                        || lower.equals(pathLower)
                                        || lower.endsWith(expectedSuffixLower)) {
                                    return ContentUris.withAppendedId(col, id);
                                }
                            }
                        }
                    }
                } catch (Throwable ignored) {
                }
            }

            // Pass 3: MediaStore.Files fallback, upgrading the matched _ID to a typed media URI when possible
            for (int i = 0; i < filesCollections.size(); i++) {
                Uri col = filesCollections.get(i);
                String vol = volumeNames.get(i);
                Uri typedBase = isVideo
                        ? MediaStore.Video.Media.getContentUri(vol)
                        : (isImage ? MediaStore.Images.Media.getContentUri(vol) : col);
                for (String arg : pathVariants) {
                    try (Cursor c = cr.query(col, proj, sel, new String[]{arg}, null)) {
                        if (c != null && c.moveToFirst()) {
                            long id = c.getLong(0);
                            return ContentUris.withAppendedId(typedBase, id);
                        }
                    } catch (Throwable ignored) {
                    }
                }
            }
            for (int i = 0; i < filesCollections.size(); i++) {
                Uri col = filesCollections.get(i);
                String vol = volumeNames.get(i);
                Uri typedBase = isVideo
                        ? MediaStore.Video.Media.getContentUri(vol)
                        : (isImage ? MediaStore.Images.Media.getContentUri(vol) : col);
                try (Cursor c = cr.query(col, proj, nameSel, new String[]{fileName}, null)) {
                    if (c != null) {
                        while (c.moveToNext()) {
                            long id = c.getLong(0);
                            String data = c.getString(1);
                            if (data != null) {
                                String lower = data.toLowerCase(Locale.ROOT);
                                if (lower.equals(canonicalLower)
                                        || lower.equals(pathLower)
                                        || lower.endsWith(expectedSuffixLower)) {
                                    return ContentUris.withAppendedId(typedBase, id);
                                }
                            }
                        }
                    }
                } catch (Throwable ignored) {
                }
            }
        } catch (Throwable ignored) {
        }
        return null;
    }

    @Nullable
    private Uri scanAndResolveMediaStoreUri(File file, String ext) {
        Uri existing = findMediaStoreUri(file.getAbsolutePath(), ext);
        if (existing != null) return existing;
        final Uri[] scanned = new Uri[1];
        final CountDownLatch latch = new CountDownLatch(1);
        try {
            MediaScannerConnection.scanFile(
                    MainActivity.this,
                    new String[]{file.getAbsolutePath()},
                    new String[]{getMimeTypeForFile(file.getName())},
                    (p, uri) -> {
                        scanned[0] = uri;
                        latch.countDown();
                    }
            );
            latch.await(1500, TimeUnit.MILLISECONDS);
        } catch (Throwable ignored) {
        }
        Uri afterScan = findMediaStoreUri(file.getAbsolutePath(), ext);
        return afterScan != null ? afterScan : scanned[0];
    }

    private void cacheMediaUri(@Nullable String path, @Nullable Uri uri) {
        if (path == null || path.isEmpty() || uri == null) return;
        try {
            if (mediaUriCache.size() > 6000) {
                mediaUriCache.clear();
            }
            mediaUriCache.put(path, uri);
            File f = new File(path);
            File parent = f.getParentFile();
            if (parent != null) {
                String folderName = parent.getName();
                if (folderName != null && !folderName.isEmpty()) {
                    folderPathCache.putIfAbsent(folderName.toLowerCase(Locale.ROOT), parent.getAbsolutePath());
                }
            }
        } catch (Throwable ignored) {
        }
    }

    @Nullable
    private Uri findMediaStoreUriFast(String canonicalPath, String ext) {
        Uri cached = mediaUriCache.get(canonicalPath);
        if (cached != null) return cached;
        try {
            ContentResolver cr = getContentResolver();
            Uri col = VIDEO_EXTS.contains(ext)
                    ? MediaStore.Video.Media.EXTERNAL_CONTENT_URI
                    : (IMAGE_EXTS.contains(ext) ? MediaStore.Images.Media.EXTERNAL_CONTENT_URI : null);
            if (col == null) return null;
            String[] proj = new String[]{MediaStore.MediaColumns._ID};
            String sel = MediaStore.MediaColumns.DATA + "=?";
            try (Cursor c = cr.query(col, proj, sel, new String[]{canonicalPath}, null)) {
                if (c != null && c.moveToFirst()) {
                    Uri resolved = ContentUris.withAppendedId(col, c.getLong(0));
                    cacheMediaUri(canonicalPath, resolved);
                    return resolved;
                }
            }
        } catch (Throwable ignored) {
        }
        return null;
    }

    @Nullable
    private byte[] loadSystemMediaStoreThumbnail(String canonicalPath, String ext, int maxSize) {
        if (SafeMediaDecoder.isRawExtension(ext) || SafeMediaDecoder.isSvgExtension(ext)) {
            return null;
        }
        Bitmap bmp = null;
        try {
            Uri uri = findMediaStoreUriFast(canonicalPath, ext);
            if (uri == null) return null;
            ContentResolver cr = getContentResolver();
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
                bmp = cr.loadThumbnail(uri, new Size(maxSize, maxSize), null);
            } else {
                long id = ContentUris.parseId(uri);
                if (VIDEO_EXTS.contains(ext)) {
                    bmp = MediaStore.Video.Thumbnails.getThumbnail(cr, id, MediaStore.Video.Thumbnails.MINI_KIND, null);
                } else {
                    // Decode crisp full-quality grid thumbnails directly from image files on API < 29
                    return null;
                }
            }
            if (bmp != null && !bmp.isRecycled() && bmp.getWidth() > 0 && bmp.getHeight() > 0) {
                ByteArrayOutputStream out = new ByteArrayOutputStream();
                bmp.compress(Bitmap.CompressFormat.JPEG, 86, out);
                byte[] bytes = out.toByteArray();
                return bytes.length > 0 ? bytes : null;
            }
        } catch (Throwable ignored) {
        } finally {
            try {
                if (bmp != null && !bmp.isRecycled()) bmp.recycle();
            } catch (Throwable ignored) {
            }
        }
        return null;
    }

    private void warmUpFirstThumbnails(JSONArray results) {
        if (results == null || results.length() == 0) return;
        final int limit = Math.min(96, results.length());
        final String[] paths = new String[limit];
        final long[] mods = new long[limit];
        for (int i = 0; i < limit; i++) {
            JSONObject obj = results.optJSONObject(i);
            if (obj != null) {
                paths[i] = obj.optString("path", "");
                mods[i] = obj.optLong("lastModifiedMs", 0L);
            }
        }
        preloadExecutor.execute(() -> {
            try {
                Process.setThreadPriority(Process.THREAD_PRIORITY_BACKGROUND);
            } catch (Throwable ignored) {
            }
            for (int i = 0; i < limit; i++) {
                if (!isAlive()) break;
                String p = paths[i];
                if (p == null || p.isEmpty()) continue;
                try {
                    File f = new File(p);
                    if (f.exists() && f.isFile()) {
                        long mod = mods[i] > 0 ? mods[i] : f.lastModified();
                        getCachedThumbnail(f.getCanonicalPath(), mod, SafeMediaDecoder.GRID_THUMB_SIZE);
                    }
                } catch (Throwable ignored) {
                }
            }
            pruneThumbDiskCacheIfNeeded();
        });
    }

    private void pruneThumbDiskCacheIfNeeded() {
        try {
            File diskDir = getThumbDiskDir();
            if (!diskDir.exists() || !diskDir.isDirectory()) return;
            File[] files = diskDir.listFiles();
            if (files == null || files.length == 0) return;
            long totalBytes = 0L;
            for (File f : files) {
                if (f.isFile()) totalBytes += f.length();
            }
            final long maxBytes = 120L * 1024L * 1024L;
            final long targetBytes = 80L * 1024L * 1024L;
            if (totalBytes <= maxBytes) return;
            Arrays.sort(files, (a, b) -> Long.compare(a.lastModified(), b.lastModified()));
            for (File f : files) {
                if (totalBytes <= targetBytes) break;
                long len = f.length();
                if (f.delete()) totalBytes -= len;
            }
        } catch (Throwable ignored) {
        }
    }

    private void writeBytesAtomically(File target, byte[] data) {
        File tmp = new File(target.getParentFile(), target.getName() + "." + Thread.currentThread().getId() + ".tmp");
        try (FileOutputStream fos = new FileOutputStream(tmp)) {
            fos.write(data);
            fos.flush();
        } catch (Throwable ignored) {
            try { if (tmp.exists()) tmp.delete(); } catch (Throwable ignored2) {}
            return;
        }
        if (!tmp.renameTo(target)) {
            try { if (tmp.exists()) tmp.delete(); } catch (Throwable ignored) {}
        }
    }

    private File getThumbDiskDir() {
        File dir = thumbDiskDir;
        if (dir == null) {
            dir = new File(getCacheDir(), "jaidi_thumbs");
            if (!dir.exists()) {
                dir.mkdirs();
            }
            thumbDiskDir = dir;
        }
        return dir;
    }

    private byte[] getCachedThumbnail(String canonicalPath, long lastModified, int maxSize) {
        String cacheKey = canonicalPath + ":" + lastModified + ":" + maxSize;
        if (thumbMemoryCache != null) {
            byte[] memHit = thumbMemoryCache.get(cacheKey);
            if (memHit != null && memHit.length > 0) {
                return memHit;
            }
        }
        try {
            File diskDir = getThumbDiskDir();
            File diskFile = new File(diskDir, hashCacheKey(cacheKey) + ".jpg");
            if (diskFile.exists() && diskFile.length() > 0 && diskFile.length() < 4 * 1024 * 1024) {
                try (FileInputStream fis = new FileInputStream(diskFile);
                     ByteArrayOutputStream baos = new ByteArrayOutputStream((int) diskFile.length())) {
                    byte[] chunk = new byte[8192];
                    int n;
                    while ((n = fis.read(chunk)) > 0) {
                        baos.write(chunk, 0, n);
                    }
                    byte[] full = baos.toByteArray();
                    if (full.length > 0) {
                        if (thumbMemoryCache != null) thumbMemoryCache.put(cacheKey, full);
                        return full;
                    }
                }
            }

            // Tier-2 fast Android MediaStore thumbnail cache lookup for grid sizes
            if (maxSize <= SafeMediaDecoder.GRID_THUMB_SIZE) {
                String ext = getExtension(canonicalPath);
                byte[] sysThumb = loadSystemMediaStoreThumbnail(canonicalPath, ext, maxSize);
                if (sysThumb != null && sysThumb.length > 0) {
                    if (thumbMemoryCache != null) thumbMemoryCache.put(cacheKey, sysThumb);
                    writeBytesAtomically(diskFile, sysThumb);
                    return sysThumb;
                }
            }

            // Tier-3 capped concurrent decode so fast scrolling never causes OOM or ANR
            boolean acquired = false;
            try {
                thumbDecodePermits.acquire();
                acquired = true;
                byte[] decoded = SafeMediaDecoder.decodeThumbnailBytesBlocking(MainActivity.this, canonicalPath, maxSize);
                if (decoded != null && decoded.length > 0) {
                    if (thumbMemoryCache != null) thumbMemoryCache.put(cacheKey, decoded);
                    writeBytesAtomically(diskFile, decoded);
                    return decoded;
                }
            } finally {
                if (acquired) thumbDecodePermits.release();
            }
        } catch (Throwable ignored) {
        }
        return null;
    }

    private WebResourceResponse serveLocalMediaFile(String rawPath, boolean alreadyDecoded, boolean wantThumb) {
        try {
            String decoded = alreadyDecoded ? rawPath : Uri.decode(rawPath);
            if (decoded == null || decoded.isEmpty()) return null;
            if (!decoded.startsWith("/")) decoded = "/" + decoded;

            File candidate = new File(decoded);
            if (!candidate.exists() && !alreadyDecoded && !rawPath.isEmpty()) {
                File rawFallback = new File(rawPath.startsWith("/") ? rawPath : "/" + rawPath);
                if (rawFallback.exists()) {
                    candidate = rawFallback;
                }
            }

            File target = candidate.getCanonicalFile();
            String canonical = target.getAbsolutePath();
            String primaryRoot = Environment.getExternalStorageDirectory().getCanonicalPath();
            if (!canonical.startsWith(primaryRoot) && !canonical.startsWith("/storage/")) {
                return null;
            }
            if (!target.exists() || !target.isFile() || !target.canRead()) {
                return null;
            }

            String ext = getExtension(target.getName());
            Map<String, String> headers = new HashMap<>();
            headers.put("Access-Control-Allow-Origin", "*");
            headers.put("Cache-Control", "public, max-age=604800, immutable");

            // Crash-proof cached video frame thumbnails (?thumb=1)
            if (wantThumb && VIDEO_EXTS.contains(ext)) {
                byte[] vidThumb = getCachedThumbnail(canonical, target.lastModified(), SafeMediaDecoder.GRID_THUMB_SIZE);
                if (vidThumb != null && vidThumb.length > 0) {
                    return new WebResourceResponse("image/jpeg", null, 200, "OK", headers, new ByteArrayInputStream(vidThumb));
                }
                return null;
            }

            // Crash-proof cached previews for RAW, TIFF, ICO, and crisp 512px grid (?thumb=1) thumbnails
            boolean needsNativeImagePreview = SafeMediaDecoder.needsNativePreviewBridge(ext);
            if (needsNativeImagePreview || (wantThumb && IMAGE_EXTS.contains(ext) && !"gif".equals(ext))) {
                int targetMax = wantThumb ? SafeMediaDecoder.GRID_THUMB_SIZE : SafeMediaDecoder.MAX_GL_TEXTURE_SIZE;
                byte[] thumbBytes = getCachedThumbnail(canonical, target.lastModified(), targetMax);
                if (thumbBytes != null && thumbBytes.length > 0) {
                    return new WebResourceResponse("image/jpeg", null, 200, "OK", headers, new ByteArrayInputStream(thumbBytes));
                }
                if (needsNativeImagePreview) {
                    return null;
                }
            }

            // Full-resolution standard images (JPG, JPEG, PNG, WEBP, GIF, SVG) always stream
            // their exact original bytes directly — zero downsampling or blurry re-compression.
            String mime = getMimeTypeForFile(target.getName());
            return new WebResourceResponse(mime, null, 200, "OK", headers, new FileInputStream(target));
        } catch (Throwable t) {
            return null;
        }
    }

    private String getExtension(String filename) {
        int idx = filename.lastIndexOf('.');
        if (idx < 0 || idx == filename.length() - 1) return "";
        return filename.substring(idx + 1).toLowerCase(Locale.ROOT);
    }

    private String getMimeTypeForFile(String filename) {
        String ext = getExtension(filename);
        if ("svg".equals(ext) || "svgz".equals(ext)) return "image/svg+xml";
        if ("webp".equals(ext)) return "image/webp";
        if ("mkv".equals(ext)) return "video/x-matroska";
        if ("mov".equals(ext)) return "video/quicktime";
        if ("3gp".equals(ext)) return "video/3gpp";
        String mime = MimeTypeMap.getSingleton().getMimeTypeFromExtension(ext);
        if (mime != null) return mime;
        if (VIDEO_EXTS.contains(ext)) return "video/*";
        if (IMAGE_EXTS.contains(ext)) return "image/*";
        return "application/octet-stream";
    }

    private boolean hasStorageAccess() {
        try {
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R && Environment.isExternalStorageManager()) {
                return true;
            }
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.UPSIDE_DOWN_CAKE) {
                boolean fullImages = ContextCompat.checkSelfPermission(this, Manifest.permission.READ_MEDIA_IMAGES)
                        == PackageManager.PERMISSION_GRANTED;
                boolean selected = ContextCompat.checkSelfPermission(this, Manifest.permission.READ_MEDIA_VISUAL_USER_SELECTED)
                        == PackageManager.PERMISSION_GRANTED;
                return fullImages || selected;
            }
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.TIRAMISU) {
                return ContextCompat.checkSelfPermission(this, Manifest.permission.READ_MEDIA_IMAGES)
                        == PackageManager.PERMISSION_GRANTED;
            }
            return ContextCompat.checkSelfPermission(this, Manifest.permission.READ_EXTERNAL_STORAGE)
                    == PackageManager.PERMISSION_GRANTED;
        } catch (Throwable t) {
            return false;
        }
    }

    private void openExternalUri(Uri uri) {
        try {
            Intent intent = new Intent(Intent.ACTION_VIEW, uri);
            intent.addFlags(Intent.FLAG_ACTIVITY_NEW_TASK);
            startActivity(intent);
        } catch (Exception e) {
            runOnUiThread(() -> Toast.makeText(this, "No app available to open link", Toast.LENGTH_SHORT).show());
        }
    }

    private String computeMediaStoreSignature() {
        ContentResolver cr = getContentResolver();
        long imgCount = 0L, imgMaxMod = 0L, imgMaxId = 0L;
        long vidCount = 0L, vidMaxMod = 0L, vidMaxId = 0L;
        String[] cols = new String[]{
                MediaStore.MediaColumns._ID,
                MediaStore.MediaColumns.DATE_MODIFIED
        };
        try (Cursor c = cr.query(MediaStore.Images.Media.EXTERNAL_CONTENT_URI, cols, null, null, null)) {
            if (c != null) {
                imgCount = c.getCount();
                int idIdx = c.getColumnIndex(MediaStore.MediaColumns._ID);
                int modIdx = c.getColumnIndex(MediaStore.MediaColumns.DATE_MODIFIED);
                while (c.moveToNext()) {
                    if (idIdx >= 0) {
                        long id = c.getLong(idIdx);
                        if (id > imgMaxId) imgMaxId = id;
                    }
                    if (modIdx >= 0) {
                        long m = c.getLong(modIdx);
                        if (m > imgMaxMod) imgMaxMod = m;
                    }
                }
            }
        } catch (Throwable ignored) {
        }
        try (Cursor c = cr.query(MediaStore.Video.Media.EXTERNAL_CONTENT_URI, cols, null, null, null)) {
            if (c != null) {
                vidCount = c.getCount();
                int idIdx = c.getColumnIndex(MediaStore.MediaColumns._ID);
                int modIdx = c.getColumnIndex(MediaStore.MediaColumns.DATE_MODIFIED);
                while (c.moveToNext()) {
                    if (idIdx >= 0) {
                        long id = c.getLong(idIdx);
                        if (id > vidMaxId) vidMaxId = id;
                    }
                    if (modIdx >= 0) {
                        long m = c.getLong(modIdx);
                        if (m > vidMaxMod) vidMaxMod = m;
                    }
                }
            }
        } catch (Throwable ignored) {
        }
        return imgCount + ":" + imgMaxId + ":" + imgMaxMod + "|" + vidCount + ":" + vidMaxId + ":" + vidMaxMod;
    }

    private String loadMediaIndexCacheFromDisk() {
        try {
            File f = new File(getFilesDir(), MEDIA_INDEX_CACHE_FILE);
            if (!f.exists() || !f.isFile() || f.length() == 0L) return "";
            try (FileInputStream fis = new FileInputStream(f);
                 ByteArrayOutputStream baos = new ByteArrayOutputStream((int) Math.min(f.length(), 1024 * 1024))) {
                byte[] buf = new byte[16384];
                int n;
                while ((n = fis.read(buf)) > 0) baos.write(buf, 0, n);
                return baos.toString("UTF-8");
            }
        } catch (Throwable ignored) {
            return "";
        }
    }

    private void saveMediaIndexCacheToDisk(String json, String sig) {
        try {
            if (json == null) return;
            File tmp = new File(getFilesDir(), MEDIA_INDEX_CACHE_FILE + ".tmp");
            File target = new File(getFilesDir(), MEDIA_INDEX_CACHE_FILE);
            try (FileOutputStream fos = new FileOutputStream(tmp)) {
                fos.write(json.getBytes("UTF-8"));
                fos.flush();
            }
            if (tmp.exists()) {
                if (target.exists()) target.delete();
                tmp.renameTo(target);
            }
            if (sig != null) {
                getSharedPreferences(PREFS_NAME, Context.MODE_PRIVATE)
                        .edit()
                        .putString(PREFS_KEY_MEDIA_SIG, sig)
                        .apply();
            }
        } catch (Throwable ignored) {
        }
    }

    private void scanDeviceMediaAsync() {
        scanDeviceMediaAsync(false);
    }

    private void scanDeviceMediaAsync(boolean forceFullScan) {
        if (!scanInFlight.compareAndSet(false, true)) {
            scanPending.set(true);
            if (forceFullScan) scanForcePending.set(true);
            return;
        }
        executor.execute(() -> {
            try {
                Process.setThreadPriority(Process.THREAD_PRIORITY_BACKGROUND);
            } catch (Throwable ignored) {
            }
            try {
                SharedPreferences prefs = getSharedPreferences(PREFS_NAME, Context.MODE_PRIVATE);
                String savedSig = prefs.getString(PREFS_KEY_MEDIA_SIG, "");
                String currentSig = computeMediaStoreSignature();
                String cachedPayload = loadMediaIndexCacheFromDisk();
                boolean hasValidCache = cachedPayload != null && cachedPayload.length() > 2;

                // Fast path: if MediaStore signature is unchanged and we already have a cache, skip heavy disk walking
                if (!forceFullScan && hasValidCache && !currentSig.isEmpty() && currentSig.equals(savedSig)) {
                    boolean alreadyDelivered = !lastMediaSignature.isEmpty() && currentSig.equals(lastMediaSignature);
                    lastMediaSignature = currentSig;
                    lastScanFinishedMs = System.currentTimeMillis();
                    if (!alreadyDelivered) {
                        final String deliverCached = cachedPayload;
                        runOnUiThread(() -> {
                            if (!isAlive() || webView == null) return;
                            try {
                                webView.evaluateJavascript(
                                        "window.__jgOnMediaScanned && window.__jgOnMediaScanned(" + deliverCached + ");",
                                        null
                                );
                            } catch (Throwable ignored) {
                            }
                        });
                    }
                    return;
                }

                JSONArray results = new JSONArray();
                Set<String> seenPaths = new HashSet<>();
                Map<String, Uri> freshUriMap = new HashMap<>();
                Map<String, String> freshFolderMap = new HashMap<>();

                try {
                    // 1. Fast MediaStore scan for standard images & videos
                    scanMediaStoreCollection(MediaStore.Images.Media.EXTERNAL_CONTENT_URI, "image", results, seenPaths, freshUriMap, freshFolderMap);
                    scanMediaStoreCollection(MediaStore.Video.Media.EXTERNAL_CONTENT_URI, "video", results, seenPaths, freshUriMap, freshFolderMap);

                    // 2. Targeted SQL-filtered MediaStore.Files scan for DNG/SVG/less-common extensions
                    scanMediaStoreFilesFallback(results, seenPaths, freshFolderMap);

                    // 3. Direct storage deep-scan only on explicit manual rescan or first-time empty cache
                    if ((forceFullScan || !hasValidCache) && (Build.VERSION.SDK_INT < Build.VERSION_CODES.R || Environment.isExternalStorageManager())) {
                        String[] scanDirs = {"DCIM", "Pictures", "Download", "Movies", "Documents", "Shorts", "Video", "Videos", "WhatsApp/Media", "Telegram"};
                        Set<String> storageRoots = new HashSet<>();
                        File primaryRoot = Environment.getExternalStorageDirectory();
                        if (primaryRoot != null) {
                            storageRoots.add(primaryRoot.getAbsolutePath());
                        }
                        File[] extAppDirs = getExternalFilesDirs(null);
                        if (extAppDirs != null) {
                            for (File appDir : extAppDirs) {
                                if (appDir == null) continue;
                                String p = appDir.getAbsolutePath();
                                int marker = p.indexOf("/Android/data/");
                                if (marker > 0) {
                                    storageRoots.add(p.substring(0, marker));
                                }
                            }
                        }
                        for (String rootPath : storageRoots) {
                            File root = new File(rootPath);
                            if (!root.exists() || !root.isDirectory()) continue;
                            for (String dirName : scanDirs) {
                                File d = new File(root, dirName);
                                if (d.exists() && d.isDirectory()) {
                                    walkDirectory(d, 0, results, seenPaths, freshFolderMap);
                                }
                            }
                        }
                    }
                } catch (Throwable ignored) {
                }

                // Atomically swap caches so deleted ghost paths are purged immediately from RAM
                mediaUriCache.clear();
                mediaUriCache.putAll(freshUriMap);
                folderPathCache.clear();
                folderPathCache.putAll(freshFolderMap);
                lastScanFinishedMs = System.currentTimeMillis();
                lastMediaSignature = currentSig;

                final String payload = results.toString();
                saveMediaIndexCacheToDisk(payload, currentSig);
                runOnUiThread(() -> {
                    if (!isAlive() || webView == null) return;
                    try {
                        webView.evaluateJavascript(
                                "window.__jgOnMediaScanned && window.__jgOnMediaScanned(" + payload + ");",
                                null
                        );
                    } catch (Throwable ignored) {
                    }
                });
                // Preload first 36 thumbnails on background threads for smooth grid rendering
                warmUpFirstThumbnails(results);
            } finally {
                scanInFlight.set(false);
                if (scanPending.getAndSet(false) && isAlive()) {
                    boolean nextForce = scanForcePending.getAndSet(false);
                    scanDeviceMediaAsync(nextForce);
                }
            }
        });
    }

    private void scanMediaStoreCollection(Uri uri, String mediaType, JSONArray out, Set<String> seen,
                                          Map<String, Uri> freshUriMap, Map<String, String> freshFolderMap) {
        ContentResolver cr = getContentResolver();
        String[] projection = new String[]{
                MediaStore.MediaColumns._ID,
                MediaStore.MediaColumns.DISPLAY_NAME,
                MediaStore.MediaColumns.DATA,
                MediaStore.MediaColumns.SIZE,
                MediaStore.MediaColumns.WIDTH,
                MediaStore.MediaColumns.HEIGHT,
                MediaStore.MediaColumns.DATE_ADDED,
                MediaStore.MediaColumns.DATE_MODIFIED,
                MediaStore.MediaColumns.DATE_TAKEN,
                "video".equals(mediaType) ? MediaStore.Video.Media.DURATION : MediaStore.MediaColumns.MIME_TYPE
        };
        String sortOrder = MediaStore.MediaColumns.DATE_ADDED + " DESC";
        try (Cursor cursor = cr.query(uri, projection, null, null, sortOrder)) {
            if (cursor == null) return;
            int idCol = cursor.getColumnIndex(MediaStore.MediaColumns._ID);
            int nameCol = cursor.getColumnIndex(MediaStore.MediaColumns.DISPLAY_NAME);
            int dataCol = cursor.getColumnIndex(MediaStore.MediaColumns.DATA);
            int sizeCol = cursor.getColumnIndex(MediaStore.MediaColumns.SIZE);
            int widthCol = cursor.getColumnIndex(MediaStore.MediaColumns.WIDTH);
            int heightCol = cursor.getColumnIndex(MediaStore.MediaColumns.HEIGHT);
            int dateAddedCol = cursor.getColumnIndex(MediaStore.MediaColumns.DATE_ADDED);
            int dateModCol = cursor.getColumnIndex(MediaStore.MediaColumns.DATE_MODIFIED);
            int dateTakenCol = cursor.getColumnIndex(MediaStore.MediaColumns.DATE_TAKEN);
            int durCol = "video".equals(mediaType) ? cursor.getColumnIndex(MediaStore.Video.Media.DURATION) : -1;
            if (dataCol < 0) return;

            while (cursor.moveToNext()) {
                String path = cursor.getString(dataCol);
                if (path == null || path.isEmpty() || seen.contains(path)) continue;
                File file = new File(path);
                if (!file.exists() || !file.isFile() || file.length() <= 0L) continue;

                String name = nameCol >= 0 ? cursor.getString(nameCol) : null;
                if (name == null || name.isEmpty()) name = file.getName();
                String ext = getExtension(name);
                if (!IMAGE_EXTS.contains(ext) && !VIDEO_EXTS.contains(ext)) continue;

                if (idCol >= 0) {
                    long mediaId = cursor.getLong(idCol);
                    if (mediaId > 0L && freshUriMap.size() < 6000) {
                        freshUriMap.put(path, ContentUris.withAppendedId(uri, mediaId));
                    }
                }
                File parentDir = file.getParentFile();
                if (parentDir != null) {
                    String fn = parentDir.getName();
                    if (fn != null && !fn.isEmpty()) {
                        freshFolderMap.putIfAbsent(fn.toLowerCase(Locale.ROOT), parentDir.getAbsolutePath());
                    }
                }

                long size = Math.max(sizeCol >= 0 ? cursor.getLong(sizeCol) : 0L, file.length());
                int width = widthCol >= 0 ? cursor.getInt(widthCol) : 0;
                int height = heightCol >= 0 ? cursor.getInt(heightCol) : 0;
                long dateAddedSec = dateAddedCol >= 0 ? cursor.getLong(dateAddedCol) : 0L;
                long dateModSec = dateModCol >= 0 ? cursor.getLong(dateModCol) : 0L;
                long dateTakenVal = dateTakenCol >= 0 ? cursor.getLong(dateTakenCol) : 0L;
                long fileModMs = file.lastModified();
                long lastModMs = dateModSec > 0 ? dateModSec * 1000L : fileModMs;
                long dateMs = dateTakenVal > 0 ? dateTakenVal : (dateAddedSec > 0 ? dateAddedSec * 1000L : lastModMs);
                long durationSec = (durCol >= 0) ? Math.max(0L, cursor.getLong(durCol) / 1000L) : 0L;

                seen.add(path);
                out.put(buildMediaJson(file, name, ext, mediaType, size, width, height, durationSec, dateMs, lastModMs));
                if (out.length() >= 2500) break;
            }
        } catch (Throwable ignored) {
        }
    }

    private void scanMediaStoreFilesFallback(JSONArray out, Set<String> seen, Map<String, String> freshFolderMap) {
        ContentResolver cr = getContentResolver();
        Uri filesUri = MediaStore.Files.getContentUri("external");
        String[] projection = new String[]{
                MediaStore.Files.FileColumns._ID,
                MediaStore.Files.FileColumns.DISPLAY_NAME,
                MediaStore.Files.FileColumns.DATA,
                MediaStore.Files.FileColumns.SIZE,
                MediaStore.Files.FileColumns.DATE_ADDED
        };
        // Fast SQL filter — avoids iterating tens of thousands of unrelated documents/apks/audio
        String selection =
                MediaStore.Files.FileColumns.DATA + " LIKE '%.dng' OR " +
                MediaStore.Files.FileColumns.DATA + " LIKE '%.svg' OR " +
                MediaStore.Files.FileColumns.DATA + " LIKE '%.webp' OR " +
                MediaStore.Files.FileColumns.DATA + " LIKE '%.gif' OR " +
                MediaStore.Files.FileColumns.DATA + " LIKE '%.mkv' OR " +
                MediaStore.Files.FileColumns.DATA + " LIKE '%.mov' OR " +
                MediaStore.Files.FileColumns.DATA + " LIKE '%.3gp' OR " +
                MediaStore.Files.FileColumns.DATA + " LIKE '%.webm'";
        String sortOrder = MediaStore.Files.FileColumns.DATE_ADDED + " DESC";
        try (Cursor cursor = cr.query(filesUri, projection, selection, null, sortOrder)) {
            if (cursor == null) return;
            int nameCol = cursor.getColumnIndex(MediaStore.Files.FileColumns.DISPLAY_NAME);
            int dataCol = cursor.getColumnIndex(MediaStore.Files.FileColumns.DATA);
            int sizeCol = cursor.getColumnIndex(MediaStore.Files.FileColumns.SIZE);
            int dateCol = cursor.getColumnIndex(MediaStore.Files.FileColumns.DATE_ADDED);
            if (dataCol < 0) return;

            while (cursor.moveToNext()) {
                String path = cursor.getString(dataCol);
                if (path == null || path.isEmpty() || seen.contains(path)) continue;
                File file = new File(path);
                if (!file.exists() || !file.isFile() || file.length() <= 0L) continue;
                String name = nameCol >= 0 ? cursor.getString(nameCol) : null;
                if (name == null || name.isEmpty()) name = file.getName();
                if (name.startsWith(".")) continue;
                String ext = getExtension(name);
                boolean isImg = IMAGE_EXTS.contains(ext);
                boolean isVid = VIDEO_EXTS.contains(ext);
                if (!isImg && !isVid) continue;
                File parentDir = file.getParentFile();
                if (parentDir != null) {
                    String fn = parentDir.getName();
                    if (fn != null && !fn.isEmpty()) {
                        freshFolderMap.putIfAbsent(fn.toLowerCase(Locale.ROOT), parentDir.getAbsolutePath());
                    }
                }
                long size = Math.max(sizeCol >= 0 ? cursor.getLong(sizeCol) : 0L, file.length());
                long dateAddedSec = dateCol >= 0 ? cursor.getLong(dateCol) : 0L;
                long lastModMs = file.lastModified();
                long dateMs = dateAddedSec > 0 ? dateAddedSec * 1000L : lastModMs;
                seen.add(path);
                out.put(buildMediaJson(file, name, ext, isVid ? "video" : "image", size, 0, 0, 0, dateMs, lastModMs));
                if (out.length() >= 3000) break;
            }
        } catch (Throwable ignored) {
        }
    }

    private void walkDirectory(File dir, int depth, JSONArray out, Set<String> seen, Map<String, String> freshFolderMap) {
        if (depth > 3 || out.length() >= 3000) return;
        File[] children = dir.listFiles();
        if (children == null) return;
        for (File f : children) {
            String n = f.getName();
            if (n.startsWith(".")) continue;
            if (f.isDirectory()) {
                walkDirectory(f, depth + 1, out, seen, freshFolderMap);
            } else if (f.isFile() && f.length() > 0L) {
                String path = f.getAbsolutePath();
                if (seen.contains(path)) continue;
                String ext = getExtension(n);
                boolean isImg = IMAGE_EXTS.contains(ext);
                boolean isVid = VIDEO_EXTS.contains(ext);
                if (!isImg && !isVid) continue;
                seen.add(path);
                File parentDir = f.getParentFile();
                if (parentDir != null) {
                    String fn = parentDir.getName();
                    if (fn != null && !fn.isEmpty()) {
                        freshFolderMap.putIfAbsent(fn.toLowerCase(Locale.ROOT), parentDir.getAbsolutePath());
                    }
                }
                long lm = f.lastModified();
                out.put(buildMediaJson(f, n, ext, isVid ? "video" : "image", f.length(), 0, 0, 0, lm, lm));
            }
        }
    }

    private JSONObject buildMediaJson(File file, String name, String ext, String mediaType,
                                      long size, int width, int height, long durationSec, long dateMs, long lastModMs) {
        JSONObject obj = new JSONObject();
        try {
            String absPath = file.getAbsolutePath();
            String folderName = file.getParentFile() != null ? file.getParentFile().getName() : "Storage";
            String encoded = Uri.encode(absPath.startsWith("/") ? absPath.substring(1) : absPath, "/");
            obj.put("id", "native_" + absPath.hashCode());
            obj.put("name", name);
            obj.put("path", absPath);
            obj.put("folder", folderName);
            obj.put("type", mediaType);
            obj.put("ext", ext);
            obj.put("isRawOrPro", RAW_PRO_EXTS.contains(ext));
            obj.put("sizeBytes", size);
            obj.put("width", width);
            obj.put("height", height);
            if ("video".equals(mediaType)) {
                obj.put("durationSec", durationSec);
            }
            obj.put("dateTakenMs", dateMs);
            obj.put("lastModifiedMs", lastModMs);
            obj.put("src", "https://" + ASSET_HOST + LOCAL_PREFIX + encoded);
        } catch (Exception ignored) {
        }
        return obj;
    }

    private void copyStream(File src, File dst) throws IOException {
        try (InputStream in = new FileInputStream(src);
             OutputStream out = new FileOutputStream(dst)) {
            byte[] buf = new byte[65536];
            int len;
            while ((len = in.read(buf)) > 0) {
                out.write(buf, 0, len);
            }
            out.flush();
        }
    }

    private File resolveTargetFolder(String folderName) {
        if (folderName != null && folderName.trim().startsWith("/")) {
            File exact = new File(folderName.trim());
            if (!exact.exists()) {
                try { exact.mkdirs(); } catch (Throwable ignored) {}
            }
            return exact;
        }
        String raw = folderName != null ? folderName.trim() : "";
        String safe = raw.replaceAll("[\\\\/:*?\"<>|]", "_").trim();
        if (safe.isEmpty()) safe = "Jaidi Gallery";

        // 1. Reuse actual scanned folder location (DCIM, Camera, Screenshots, WhatsApp Images, SD card, etc.)
        String cachedDir = folderPathCache.get(safe.toLowerCase(Locale.ROOT));
        if (cachedDir != null && !cachedDir.isEmpty()) {
            File dir = new File(cachedDir);
            if (dir.exists() && dir.isDirectory()) return dir;
        }

        // 2. Check common system roots on primary storage
        File primaryRoot = Environment.getExternalStorageDirectory();
        String[] commonParents = new String[]{
                "",
                Environment.DIRECTORY_DCIM,
                Environment.DIRECTORY_PICTURES,
                Environment.DIRECTORY_DOWNLOADS,
                Environment.DIRECTORY_MOVIES,
                Environment.DIRECTORY_DOCUMENTS,
                "Android/media/com.whatsapp/WhatsApp/Media",
                "WhatsApp/Media",
                "Telegram"
        };
        for (String parent : commonParents) {
            File candidate = parent.isEmpty()
                    ? new File(primaryRoot, safe)
                    : new File(new File(primaryRoot, parent), safe);
            if (candidate.exists() && candidate.isDirectory()) {
                folderPathCache.put(safe.toLowerCase(Locale.ROOT), candidate.getAbsolutePath());
                return candidate;
            }
        }

        // 3. Check removable SD card roots
        try {
            File[] extAppDirs = getExternalFilesDirs(null);
            if (extAppDirs != null) {
                for (File d : extAppDirs) {
                    if (d == null) continue;
                    String p = d.getAbsolutePath();
                    int idx = p.indexOf("/Android/data");
                    if (idx > 0) {
                        File root = new File(p.substring(0, idx));
                        if (isRemovableSdPath(root.getAbsolutePath())) {
                            for (String sub : new String[]{"", "DCIM", "Pictures", "Download", "Movies"}) {
                                File candidate = sub.isEmpty()
                                        ? new File(root, safe)
                                        : new File(new File(root, sub), safe);
                                if (candidate.exists() && candidate.isDirectory()) {
                                    folderPathCache.put(safe.toLowerCase(Locale.ROOT), candidate.getAbsolutePath());
                                    return candidate;
                                }
                            }
                        }
                    }
                }
            }
        } catch (Throwable ignored) {
        }

        // 4. Fallback for genuinely new folders: Pictures/<folderName>
        File dir = new File(Environment.getExternalStoragePublicDirectory(Environment.DIRECTORY_PICTURES), safe);
        if (!dir.exists()) {
            try { dir.mkdirs(); } catch (Throwable ignored) {}
        }
        folderPathCache.put(safe.toLowerCase(Locale.ROOT), dir.getAbsolutePath());
        return dir;
    }

    @Nullable
    private DocumentFile ensureSafDirectory(File targetDir) {
        try {
            SharedPreferences prefs = getSharedPreferences(PREFS_NAME, Context.MODE_PRIVATE);
            String saved = prefs.getString(PREFS_KEY_SD_TREE_URI, "");
            if (saved == null || saved.isEmpty()) return null;
            Uri treeUri = Uri.parse(saved);
            DocumentFile root = DocumentFile.fromTreeUri(this, treeUri);
            if (root == null || !root.canWrite()) return null;

            String canonical = targetDir.getCanonicalPath();
            if (!canonical.startsWith("/storage/")) return null;
            int secondSlash = canonical.indexOf('/', "/storage/".length());
            if (secondSlash < 0 || secondSlash + 1 >= canonical.length()) return null;
            String rel = canonical.substring(secondSlash + 1);

            String docId = "";
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.LOLLIPOP) {
                docId = android.provider.DocumentsContract.getTreeDocumentId(treeUri);
            }
            if (docId != null && docId.contains(":")) {
                String treeSub = docId.substring(docId.indexOf(':') + 1);
                while (treeSub.startsWith("/")) treeSub = treeSub.substring(1);
                while (treeSub.endsWith("/")) treeSub = treeSub.substring(0, treeSub.length() - 1);
                if (!treeSub.isEmpty()) {
                    if (rel.equalsIgnoreCase(treeSub)) return root;
                    if (rel.toLowerCase(Locale.ROOT).startsWith((treeSub + "/").toLowerCase(Locale.ROOT))) {
                        rel = rel.substring(treeSub.length() + 1);
                    }
                }
            }

            DocumentFile current = root;
            for (String part : rel.split("/")) {
                if (part.isEmpty()) continue;
                DocumentFile next = current.findFile(part);
                if (next == null) {
                    next = current.createDirectory(part);
                }
                if (next == null || !next.isDirectory()) return null;
                current = next;
            }
            return current;
        } catch (Throwable ignored) {
            return null;
        }
    }

    private boolean copyViaSaf(File src, File targetDir, String destName) {
        try {
            DocumentFile safDir = ensureSafDirectory(targetDir);
            if (safDir == null) return false;
            String mime = getMimeTypeForFile(destName);
            DocumentFile created = safDir.createFile(mime, destName);
            if (created == null) return false;
            long written = 0L;
            try (InputStream in = new FileInputStream(src);
                 OutputStream out = getContentResolver().openOutputStream(created.getUri())) {
                if (out == null) {
                    created.delete();
                    return false;
                }
                byte[] buf = new byte[65536];
                int n;
                while ((n = in.read(buf)) > 0) {
                    out.write(buf, 0, n);
                    written += n;
                }
                out.flush();
            }
            if (written <= 0L && src.length() > 0L) {
                created.delete();
                return false;
            }
            return true;
        } catch (Throwable ignored) {
            return false;
        }
    }

    @Nullable
    private String resolveRealPathFromUri(Uri uri) {
        try (Cursor c = getContentResolver().query(uri, new String[]{MediaStore.MediaColumns.DATA}, null, null, null)) {
            if (c != null && c.moveToFirst()) {
                String p = c.getString(0);
                if (p != null && !p.trim().isEmpty()) return p.trim();
            }
        } catch (Throwable ignored) {
        }
        return null;
    }

    @Nullable
    private String copyViaMediaStore(File src, File targetDir, String destName) {
        if (Build.VERSION.SDK_INT < Build.VERSION_CODES.Q) return null;
        Uri inserted = null;
        try {
            ContentResolver cr = getContentResolver();
            String ext = getExtension(destName);
            boolean isVideo = VIDEO_EXTS.contains(ext);
            String mime = getMimeTypeForFile(destName);
            String primaryRoot = Environment.getExternalStorageDirectory().getCanonicalPath();
            String dirCanonical = targetDir.getCanonicalPath();
            String relDir;
            if (dirCanonical.startsWith(primaryRoot + "/")) {
                relDir = dirCanonical.substring(primaryRoot.length() + 1);
            } else if (dirCanonical.equals(primaryRoot)) {
                relDir = isVideo ? Environment.DIRECTORY_MOVIES : Environment.DIRECTORY_PICTURES;
            } else {
                relDir = (isVideo ? Environment.DIRECTORY_MOVIES : Environment.DIRECTORY_PICTURES) + "/" + targetDir.getName();
            }
            while (relDir.startsWith("/")) relDir = relDir.substring(1);
            if (!relDir.endsWith("/")) relDir = relDir + "/";

            String lowerRel = relDir.toLowerCase(Locale.ROOT);
            boolean isDownload = lowerRel.equals("download/") || lowerRel.startsWith("download/")
                    || lowerRel.equals("downloads/") || lowerRel.startsWith("downloads/");
            boolean isStandardMediaRoot = lowerRel.startsWith("dcim/")
                    || lowerRel.startsWith("pictures/")
                    || lowerRel.startsWith("movies/");

            ContentValues values = new ContentValues();
            values.put(MediaStore.MediaColumns.DISPLAY_NAME, destName);
            values.put(MediaStore.MediaColumns.MIME_TYPE, mime);
            values.put(MediaStore.MediaColumns.RELATIVE_PATH, relDir);
            values.put(MediaStore.MediaColumns.IS_PENDING, 1);

            Uri collection = null;
            // Android 10-15+: Download/ must use MediaStore.Downloads so Images/Video doesn't throw IllegalArgumentException
            if (isDownload) {
                try {
                    collection = MediaStore.Downloads.EXTERNAL_CONTENT_URI;
                    inserted = cr.insert(collection, values);
                } catch (Throwable ignoredDl) {
                    inserted = null;
                }
            }

            if (inserted == null) {
                try {
                    collection = isVideo
                            ? MediaStore.Video.Media.getContentUri(MediaStore.VOLUME_EXTERNAL_PRIMARY)
                            : MediaStore.Images.Media.getContentUri(MediaStore.VOLUME_EXTERNAL_PRIMARY);
                    inserted = cr.insert(collection, values);
                } catch (Throwable ignoredPrimary) {
                    inserted = null;
                }
            }
            if (inserted == null) {
                try {
                    collection = isVideo
                            ? MediaStore.Video.Media.EXTERNAL_CONTENT_URI
                            : MediaStore.Images.Media.EXTERNAL_CONTENT_URI;
                    inserted = cr.insert(collection, values);
                } catch (Throwable ignoredExt) {
                    inserted = null;
                }
            }
            // Fallback for custom root folders (e.g. /Travel) rejected by Scoped Storage RELATIVE_PATH policy
            if (inserted == null && !isStandardMediaRoot) {
                String fallbackRel = (isVideo ? Environment.DIRECTORY_MOVIES : Environment.DIRECTORY_PICTURES) + "/" + relDir;
                if (!fallbackRel.endsWith("/")) fallbackRel = fallbackRel + "/";
                relDir = fallbackRel;
                values.put(MediaStore.MediaColumns.RELATIVE_PATH, relDir);
                try {
                    collection = isVideo
                            ? MediaStore.Video.Media.EXTERNAL_CONTENT_URI
                            : MediaStore.Images.Media.EXTERNAL_CONTENT_URI;
                    inserted = cr.insert(collection, values);
                } catch (Throwable ignoredFb) {
                    inserted = null;
                }
            }
            if (inserted == null) return null;

            long written = 0L;
            try (InputStream in = new FileInputStream(src);
                 OutputStream out = cr.openOutputStream(inserted)) {
                if (out == null) {
                    cr.delete(inserted, null, null);
                    return null;
                }
                byte[] buf = new byte[65536];
                int n;
                while ((n = in.read(buf)) > 0) {
                    out.write(buf, 0, n);
                    written += n;
                }
                out.flush();
            }
            if (written != src.length() && src.length() > 0L) {
                cr.delete(inserted, null, null);
                return null;
            }

            ContentValues done = new ContentValues();
            done.put(MediaStore.MediaColumns.IS_PENDING, 0);
            cr.update(inserted, done, null, null);

            String realPath = resolveRealPathFromUri(inserted);
            if (realPath == null || realPath.isEmpty()) {
                realPath = new File(new File(primaryRoot, relDir), destName).getAbsolutePath();
            }
            cacheMediaUri(realPath, inserted);
            return realPath;
        } catch (Throwable ignored) {
            if (inserted != null) {
                try { getContentResolver().delete(inserted, null, null); } catch (Throwable ignored2) {}
            }
            return null;
        }
    }

    private boolean deleteSourceAfterMove(File src, @Nullable Uri srcMediaUri) {
        // Use pure Java File.delete() and SAF for SD cards ONLY — NEVER call MediaStore delete (avoids system popup)
        try {
            if (src.delete()) return true;
        } catch (Throwable ignored) {
        }
        try {
            if (isRemovableSdPath(src.getAbsolutePath()) && hasPersistedSdCardAccess() && deleteViaSaf(src)) {
                return true;
            }
        } catch (Throwable ignored) {
        }
        return !src.exists();
    }

    private String performMoveFile(String path, String targetFolder) {
        JSONObject res = new JSONObject();
        try {
            res.put("ok", false);
            if (path == null || path.trim().isEmpty()) return res.toString();
            File src = new File(path);
            if (!src.exists() || !src.isFile()) return res.toString();

            File dir = resolveTargetFolder(targetFolder);
            String destName = src.getName();
            File dst = new File(dir, destName);
            if (src.getCanonicalPath().equals(dst.getCanonicalPath())) {
                res.put("ok", true);
                res.put("path", dst.getAbsolutePath());
                res.put("folder", dir.getName());
                return res.toString();
            }
            if (dst.exists()) {
                int dot = destName.lastIndexOf('.');
                String base = dot > 0 ? destName.substring(0, dot) : destName;
                String ext = dot > 0 ? destName.substring(dot) : "";
                destName = base + "_" + System.currentTimeMillis() + ext;
                dst = new File(dir, destName);
            }

            String srcCanonical = src.getCanonicalPath();
            String srcExt = getExtension(src.getName());
            boolean dstIsSd = isRemovableSdPath(dir.getAbsolutePath());
            boolean hasAllFiles = Build.VERSION.SDK_INT < Build.VERSION_CODES.R || Environment.isExternalStorageManager();

            // 1. Fast atomic Java File.renameTo() directly to the REAL physical folder
            boolean dirReady = dir.exists() || dir.mkdirs();
            if (dirReady && src.renameTo(dst) && dst.exists() && dst.isFile()) {
                mediaUriCache.remove(srcCanonical);
                evictThumbCacheForPath(srcCanonical);
                purgeMediaStoreEntry(srcCanonical, srcExt);
                MediaScannerConnection.scanFile(MainActivity.this,
                        new String[]{src.getAbsolutePath(), dst.getAbsolutePath()}, null, null);
                scanDeviceMediaAsync(true);
                res.put("ok", true);
                res.put("path", dst.getAbsolutePath());
                res.put("folder", dir.getName());
                return res.toString();
            }

            // 2. Real FileInputStream/FileOutputStream copy + verified bytes + File.delete()
            long expectedBytes = src.length();
            String finalDstPath = null;
            boolean directCopied = false;
            if (dirReady) {
                try {
                    copyStream(src, dst);
                    if (dst.exists() && dst.isFile() && dst.length() == expectedBytes) {
                        directCopied = true;
                        finalDstPath = dst.getAbsolutePath();
                    } else if (dst.exists()) {
                        dst.delete();
                    }
                } catch (Throwable ignored) {
                    try { if (dst.exists()) dst.delete(); } catch (Throwable ignored2) {}
                }
            }

            // 3. Removable SD card SAF DocumentFile write (exact physical SD path)
            if (!directCopied && dstIsSd && hasPersistedSdCardAccess()) {
                if (copyViaSaf(src, dir, destName)) {
                    directCopied = true;
                    finalDstPath = dst.getAbsolutePath();
                }
            }

            if (finalDstPath == null) {
                if (dstIsSd && !hasPersistedSdCardAccess()) {
                    res.put("needSdAccess", true);
                    res.put("error", "Select your SD Card root to grant write access");
                } else if (!hasAllFiles && Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
                    res.put("needAllFiles", true);
                    res.put("error", "Enable All Files Access to move files without popups");
                } else {
                    res.put("error", "Could not write to destination folder");
                }
                return res.toString();
            }

            boolean deleted = deleteSourceAfterMove(src, null);
            if (!deleted) {
                // Roll back destination copy so original stays safe with zero duplicates or popups
                try {
                    File created = new File(finalDstPath);
                    if (created.exists()) created.delete();
                } catch (Throwable ignored) {
                }
                if (!hasAllFiles && Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
                    res.put("needAllFiles", true);
                    res.put("error", "Enable All Files Access to move files without popups");
                } else {
                    res.put("error", "Could not remove original file from source folder");
                }
                return res.toString();
            }

            purgeMediaStoreEntry(srcCanonical, srcExt);
            evictThumbCacheForPath(srcCanonical);
            MediaScannerConnection.scanFile(MainActivity.this,
                    new String[]{src.getAbsolutePath(), finalDstPath}, null, null);
            scanDeviceMediaAsync(true);
            File finalFile = new File(finalDstPath);
            String finalFolder = finalFile.getParentFile() != null ? finalFile.getParentFile().getName() : dir.getName();
            res.put("ok", true);
            res.put("path", finalDstPath);
            res.put("folder", finalFolder);
            return res.toString();
        } catch (Throwable t) {
            try { res.put("error", t.getMessage() != null ? t.getMessage() : "Move failed"); } catch (Throwable ignored2) {}
            return res.toString();
        }
    }

    private String performCopyFile(String path, String targetFolder) {
        JSONObject res = new JSONObject();
        try {
            res.put("ok", false);
            if (path == null || path.trim().isEmpty()) return res.toString();
            File src = new File(path);
            if (!src.exists() || !src.isFile()) return res.toString();

            File dir = resolveTargetFolder(targetFolder);
            String destName = src.getName();
            File dst = new File(dir, destName);
            if (dst.exists()) {
                int dot = destName.lastIndexOf('.');
                String base = dot > 0 ? destName.substring(0, dot) : destName;
                String ext = dot > 0 ? destName.substring(dot) : "";
                destName = base + "_copy_" + System.currentTimeMillis() + ext;
                dst = new File(dir, destName);
            }

            long expectedBytes = src.length();
            String finalDstPath = null;
            boolean dstIsSd = isRemovableSdPath(dir.getAbsolutePath());
            boolean hasAllFiles = Build.VERSION.SDK_INT < Build.VERSION_CODES.R || Environment.isExternalStorageManager();
            boolean dirReady = dir.exists() || dir.mkdirs();

            // 1. Direct FileInputStream/FileOutputStream copy to exact real directory
            if (dirReady) {
                try {
                    copyStream(src, dst);
                    if (dst.exists() && dst.isFile() && dst.length() == expectedBytes) {
                        finalDstPath = dst.getAbsolutePath();
                    } else if (dst.exists()) {
                        dst.delete();
                    }
                } catch (Throwable ignored) {
                    try { if (dst.exists()) dst.delete(); } catch (Throwable ignored2) {}
                }
            }

            // 2. Removable SD card SAF fallback (exact physical SD path)
            if (finalDstPath == null && dstIsSd && hasPersistedSdCardAccess()) {
                if (copyViaSaf(src, dir, destName)) {
                    finalDstPath = dst.getAbsolutePath();
                }
            }

            if (finalDstPath == null) {
                if (dstIsSd && !hasPersistedSdCardAccess()) {
                    res.put("needSdAccess", true);
                    res.put("error", "Select your SD Card root to grant write access");
                } else if (!hasAllFiles && Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
                    res.put("needAllFiles", true);
                    res.put("error", "Enable All Files Access to copy into this folder");
                } else {
                    res.put("error", "Could not write to destination folder");
                }
                return res.toString();
            }

            MediaScannerConnection.scanFile(MainActivity.this, new String[]{finalDstPath}, null, null);
            scanDeviceMediaAsync(true);
            File finalFile = new File(finalDstPath);
            String finalFolder = finalFile.getParentFile() != null ? finalFile.getParentFile().getName() : dir.getName();
            res.put("ok", true);
            res.put("path", finalDstPath);
            res.put("folder", finalFolder);
            return res.toString();
        } catch (Throwable t) {
            try { res.put("error", t.getMessage() != null ? t.getMessage() : "Copy failed"); } catch (Throwable ignored2) {}
            return res.toString();
        }
    }

    public class JaidiGalleryBridge {

        @JavascriptInterface
        public boolean isNativeApp() {
            return true;
        }

        @JavascriptInterface
        public boolean hasAllFilesAccess() {
            return hasStorageAccess();
        }

        @JavascriptInterface
        public boolean hasManageAllFilesAccess() {
            return Build.VERSION.SDK_INT < Build.VERSION_CODES.R || Environment.isExternalStorageManager();
        }

        @JavascriptInterface
        public void requestManageAllFilesAccess() {
            runOnUiThread(() -> {
                if (!isAlive() || Build.VERSION.SDK_INT < Build.VERSION_CODES.R) return;
                try {
                    Intent intent = new Intent(Settings.ACTION_MANAGE_APP_ALL_FILES_ACCESS_PERMISSION);
                    intent.setData(Uri.parse("package:" + getPackageName()));
                    startActivity(intent);
                } catch (Throwable t) {
                    try {
                        startActivity(new Intent(Settings.ACTION_MANAGE_ALL_FILES_ACCESS_PERMISSION));
                    } catch (Throwable ignored) {}
                }
            });
        }

        @JavascriptInterface
        public void requestStoragePermissions() {
            runOnUiThread(() -> {
                if (!isAlive()) return;
                try {
                    // Step 1: Request standard Android 8-15 runtime media permissions first if not yet granted
                    boolean hasBaseMedia;
                    if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.UPSIDE_DOWN_CAKE) {
                        hasBaseMedia = ContextCompat.checkSelfPermission(MainActivity.this, Manifest.permission.READ_MEDIA_IMAGES) == PackageManager.PERMISSION_GRANTED
                                || ContextCompat.checkSelfPermission(MainActivity.this, Manifest.permission.READ_MEDIA_VISUAL_USER_SELECTED) == PackageManager.PERMISSION_GRANTED;
                    } else if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.TIRAMISU) {
                        hasBaseMedia = ContextCompat.checkSelfPermission(MainActivity.this, Manifest.permission.READ_MEDIA_IMAGES) == PackageManager.PERMISSION_GRANTED;
                    } else {
                        hasBaseMedia = ContextCompat.checkSelfPermission(MainActivity.this, Manifest.permission.READ_EXTERNAL_STORAGE) == PackageManager.PERMISSION_GRANTED;
                    }

                    if (!hasBaseMedia) {
                        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.UPSIDE_DOWN_CAKE) {
                            permissionLauncher.launch(new String[]{
                                    Manifest.permission.READ_MEDIA_IMAGES,
                                    Manifest.permission.READ_MEDIA_VIDEO,
                                    Manifest.permission.READ_MEDIA_VISUAL_USER_SELECTED
                            });
                            return;
                        } else if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.TIRAMISU) {
                            permissionLauncher.launch(new String[]{
                                    Manifest.permission.READ_MEDIA_IMAGES,
                                    Manifest.permission.READ_MEDIA_VIDEO
                            });
                            return;
                        } else if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
                            permissionLauncher.launch(new String[]{
                                    Manifest.permission.READ_EXTERNAL_STORAGE
                            });
                            return;
                        } else {
                            permissionLauncher.launch(new String[]{
                                    Manifest.permission.READ_EXTERNAL_STORAGE,
                                    Manifest.permission.WRITE_EXTERNAL_STORAGE
                            });
                            return;
                        }
                    }

                    // Step 2: Offer All-Files Access on Android 11+ for deep RAW/SD-card move/delete/scanning
                    if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R && !Environment.isExternalStorageManager()) {
                        try {
                            Intent intent = new Intent(Settings.ACTION_MANAGE_APP_ALL_FILES_ACCESS_PERMISSION);
                            intent.setData(Uri.parse("package:" + getPackageName()));
                            startActivity(intent);
                        } catch (Throwable t) {
                            try {
                                startActivity(new Intent(Settings.ACTION_MANAGE_ALL_FILES_ACCESS_PERMISSION));
                            } catch (Throwable ignored) {
                            }
                        }
                    }
                } catch (Throwable ignored) {
                }
            });
        }

        @JavascriptInterface
        public void openNativeZoom(String path) {
            runOnUiThread(() -> {
                if (!isAlive() || path == null || path.isEmpty()) return;
                try {
                    Intent intent = new Intent(MainActivity.this, NativeZoomActivity.class);
                    intent.putExtra(NativeZoomActivity.EXTRA_FILE_PATH, path);
                    startActivity(intent);
                } catch (Throwable ignored) {
                }
            });
        }

        @JavascriptInterface
        public void extractTextOffline(String path, String requestId) {
            ocrExecutor.execute(() -> {
                JSONObject res = new JSONObject();
                try {
                    File file = new File(path);
                    if (!file.exists() || !file.canRead()) {
                        res.put("ok", false);
                        res.put("fullText", "");
                        res.put("blocks", new JSONArray());
                        res.put("error", "File unreadable");
                        dispatchOcrResult(requestId, res);
                        return;
                    }
                    String ext = getExtension(file.getName());
                    Bitmap fallbackBmp = null;
                    InputImage inputImage;
                    if (SafeMediaDecoder.needsNativePreviewBridge(ext) || SafeMediaDecoder.isSvgExtension(ext)) {
                        fallbackBmp = SafeMediaDecoder.decodeBitmapForFullView(file.getAbsolutePath(), 2048);
                        if (fallbackBmp == null) {
                            res.put("ok", false);
                            res.put("fullText", "");
                            res.put("blocks", new JSONArray());
                            res.put("error", "Could not decode image");
                            dispatchOcrResult(requestId, res);
                            return;
                        }
                        inputImage = InputImage.fromBitmap(fallbackBmp, 0);
                    } else {
                        try {
                            inputImage = InputImage.fromFilePath(MainActivity.this, Uri.fromFile(file));
                        } catch (Throwable t) {
                            fallbackBmp = SafeMediaDecoder.decodeBitmapForFullView(file.getAbsolutePath(), 2048);
                            if (fallbackBmp == null) throw t;
                            inputImage = InputImage.fromBitmap(fallbackBmp, 0);
                        }
                    }

                    final Bitmap bmpToRecycle = fallbackBmp;
                    final int imgW = Math.max(1, inputImage.getWidth());
                    final int imgH = Math.max(1, inputImage.getHeight());
                    TextRecognizer recognizer = TextRecognition.getClient(TextRecognizerOptions.DEFAULT_OPTIONS);
                    recognizer.process(inputImage)
                            .addOnSuccessListener(visionText -> {
                                try {
                                    JSONObject out = new JSONObject();
                                    out.put("ok", true);
                                    out.put("fullText", visionText.getText() != null ? visionText.getText().trim() : "");
                                    JSONArray blocksArr = new JSONArray();
                                    for (Text.TextBlock block : visionText.getTextBlocks()) {
                                        Rect box = block.getBoundingBox();
                                        JSONObject bObj = new JSONObject();
                                        bObj.put("text", block.getText() != null ? block.getText().trim() : "");
                                        if (box != null) {
                                            bObj.put("x", Math.max(0.0, Math.min(1.0, (double) box.left / imgW)));
                                            bObj.put("y", Math.max(0.0, Math.min(1.0, (double) box.top / imgH)));
                                            bObj.put("w", Math.max(0.01, Math.min(1.0, (double) box.width() / imgW)));
                                            bObj.put("h", Math.max(0.01, Math.min(1.0, (double) box.height() / imgH)));
                                        } else {
                                            bObj.put("x", 0.0);
                                            bObj.put("y", 0.0);
                                            bObj.put("w", 0.0);
                                            bObj.put("h", 0.0);
                                        }
                                        JSONArray linesArr = new JSONArray();
                                        for (Text.Line line : block.getLines()) {
                                            linesArr.put(line.getText());
                                        }
                                        bObj.put("lines", linesArr);
                                        blocksArr.put(bObj);
                                    }
                                    out.put("blocks", blocksArr);
                                    dispatchOcrResult(requestId, out);
                                } catch (Throwable e) {
                                    dispatchOcrError(requestId, e.getMessage());
                                } finally {
                                    recognizer.close();
                                    if (bmpToRecycle != null && !bmpToRecycle.isRecycled()) {
                                        bmpToRecycle.recycle();
                                    }
                                }
                            })
                            .addOnFailureListener(e -> {
                                recognizer.close();
                                if (bmpToRecycle != null && !bmpToRecycle.isRecycled()) {
                                    bmpToRecycle.recycle();
                                }
                                dispatchOcrError(requestId, e.getMessage());
                            });
                } catch (Throwable t) {
                    dispatchOcrError(requestId, t.getMessage());
                }
            });
        }

        private void dispatchOcrError(String requestId, @Nullable String msg) {
            try {
                JSONObject err = new JSONObject();
                err.put("ok", false);
                err.put("fullText", "");
                err.put("blocks", new JSONArray());
                err.put("error", msg != null ? msg : "OCR failed");
                dispatchOcrResult(requestId, err);
            } catch (Throwable ignored) {
            }
        }

        private void dispatchOcrResult(String requestId, JSONObject result) {
            final String safeId = JSONObject.quote(requestId != null ? requestId : "");
            final String payload = result.toString();
            runOnUiThread(() -> {
                if (!isAlive() || webView == null) return;
                try {
                    webView.evaluateJavascript(
                            "window.__jgOnOcrResult && window.__jgOnOcrResult(" + safeId + "," + payload + ");",
                            null
                    );
                } catch (Throwable ignored) {
                }
            });
        }

        @JavascriptInterface
        public String saveOcrTextFile(String filename, String content) {
            JSONObject out = new JSONObject();
            try {
                String safeName = (filename != null ? filename : "JAIDI_OCR_" + System.currentTimeMillis())
                        .replaceAll("[\\\\/:*?\"<>|]", "_").trim();
                if (!safeName.toLowerCase(Locale.ROOT).endsWith(".txt")) {
                    safeName += ".txt";
                }
                byte[] bytes = (content != null ? content : "").getBytes("UTF-8");

                if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
                    ContentValues values = new ContentValues();
                    values.put(MediaStore.MediaColumns.DISPLAY_NAME, safeName);
                    values.put(MediaStore.MediaColumns.MIME_TYPE, "text/plain");
                    values.put(MediaStore.MediaColumns.RELATIVE_PATH, Environment.DIRECTORY_DOCUMENTS + "/JAIDI_OCR_Text");
                    Uri uri = getContentResolver().insert(MediaStore.Files.getContentUri("external"), values);
                    if (uri == null) {
                        throw new IOException("MediaStore insert returned null");
                    }
                    try (OutputStream os = getContentResolver().openOutputStream(uri)) {
                        if (os != null) os.write(bytes);
                    }
                    out.put("ok", true);
                    out.put("path", "Documents/JAIDI_OCR_Text/" + safeName);
                    return out.toString();
                } else {
                    File docsDir = new File(Environment.getExternalStoragePublicDirectory(Environment.DIRECTORY_DOCUMENTS), "JAIDI_OCR_Text");
                    if (!docsDir.exists()) docsDir.mkdirs();
                    File target = new File(docsDir, safeName);
                    try (FileOutputStream fos = new FileOutputStream(target)) {
                        fos.write(bytes);
                    }
                    MediaScannerConnection.scanFile(MainActivity.this, new String[]{target.getAbsolutePath()}, new String[]{"text/plain"}, null);
                    out.put("ok", true);
                    out.put("path", target.getAbsolutePath());
                    return out.toString();
                }
            } catch (Throwable t) {
                try {
                    out.put("ok", false);
                    out.put("error", t.getMessage() != null ? t.getMessage() : "Save failed");
                } catch (Throwable ignored) {
                }
                return out.toString();
            }
        }

        @JavascriptInterface
        public String saveDataUrlToStorage(String dataUrl, String targetFolder, String filename, String overwritePath) {
            JSONObject out = new JSONObject();
            try {
                if (dataUrl == null || !dataUrl.contains(",")) {
                    out.put("ok", false);
                    return out.toString();
                }
                int commaIdx = dataUrl.indexOf(',');
                String b64 = dataUrl.substring(commaIdx + 1);
                byte[] bytes = Base64.decode(b64, Base64.DEFAULT);

                File target;
                if (overwritePath != null && !overwritePath.trim().isEmpty()) {
                    try {
                        target = new File(overwritePath.trim());
                        File parent = target.getParentFile();
                        if (parent != null && !parent.exists()) parent.mkdirs();
                        try (FileOutputStream fos = new FileOutputStream(target)) {
                            fos.write(bytes);
                            fos.flush();
                            try { fos.getFD().sync(); } catch (Throwable ignored) {}
                        }
                        if (target.exists() && target.length() > 0 && target.canRead()) {
                            MediaScannerConnection.scanFile(MainActivity.this, new String[]{target.getAbsolutePath()}, null, null);
                            out.put("ok", true);
                            out.put("path", target.getAbsolutePath());
                            String encoded = Uri.encode(target.getAbsolutePath().startsWith("/") ? target.getAbsolutePath().substring(1) : target.getAbsolutePath(), "/");
                            out.put("src", "https://" + ASSET_HOST + LOCAL_PREFIX + encoded);
                            return out.toString();
                        }
                    } catch (Throwable ignored) {
                        // Scoped Storage fallback: save cleanly via MediaStore copy below
                    }
                }

                String safeName = (filename != null ? filename : "JAIDI_" + System.currentTimeMillis() + ".jpg")
                        .replaceAll("[\\\\/:*?\"<>|]", "_").trim();
                String mime = getMimeTypeForFile(safeName);

                // ALWAYS save new copy inside the EXACT SAME parent directory when provided (never create a new folder!)
                if (targetFolder != null && targetFolder.trim().startsWith("/")) {
                    File exactDir = new File(targetFolder.trim());
                    if (exactDir.exists() && exactDir.isDirectory()) {
                        try {
                            File directTarget = new File(exactDir, safeName);
                            try (FileOutputStream fos = new FileOutputStream(directTarget)) {
                                fos.write(bytes);
                                fos.flush();
                                try { fos.getFD().sync(); } catch (Throwable ignored) {}
                            }
                            if (directTarget.exists() && directTarget.length() > 0 && directTarget.canRead()) {
                                MediaScannerConnection.scanFile(MainActivity.this, new String[]{directTarget.getAbsolutePath()}, new String[]{mime}, null);
                                out.put("ok", true);
                                out.put("path", directTarget.getAbsolutePath());
                                String encoded = Uri.encode(directTarget.getAbsolutePath().startsWith("/") ? directTarget.getAbsolutePath().substring(1) : directTarget.getAbsolutePath(), "/");
                                out.put("src", "https://" + ASSET_HOST + LOCAL_PREFIX + encoded);
                                return out.toString();
                            }
                        } catch (Throwable ignored) {
                            // Fall through to MediaStore with exact relative path
                        }
                        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
                            try {
                                String rootPath = Environment.getExternalStorageDirectory().getAbsolutePath();
                                String relDir = exactDir.getAbsolutePath().startsWith(rootPath + "/")
                                        ? exactDir.getAbsolutePath().substring(rootPath.length() + 1)
                                        : Environment.DIRECTORY_PICTURES + "/" + exactDir.getName();
                                ContentValues values = new ContentValues();
                                values.put(MediaStore.MediaColumns.DISPLAY_NAME, safeName);
                                values.put(MediaStore.MediaColumns.MIME_TYPE, mime);
                                values.put(MediaStore.MediaColumns.RELATIVE_PATH, relDir);
                                Uri uri = getContentResolver().insert(MediaStore.Images.Media.EXTERNAL_CONTENT_URI, values);
                                if (uri != null) {
                                    try (OutputStream os = getContentResolver().openOutputStream(uri)) {
                                        if (os != null) {
                                            os.write(bytes);
                                            os.flush();
                                        }
                                    }
                                    String actualPath = resolveRealPathFromUri(uri);
                                    if (actualPath == null || actualPath.isEmpty()) {
                                        actualPath = new File(exactDir, safeName).getAbsolutePath();
                                    }
                                    File checkFile = new File(actualPath);
                                    MediaScannerConnection.scanFile(MainActivity.this, new String[]{actualPath}, new String[]{mime}, null);
                                    out.put("ok", true);
                                    out.put("path", actualPath);
                                    if (checkFile.exists() && checkFile.length() > 0 && checkFile.canRead()) {
                                        String encoded = Uri.encode(actualPath.startsWith("/") ? actualPath.substring(1) : actualPath, "/");
                                        out.put("src", "https://" + ASSET_HOST + LOCAL_PREFIX + encoded);
                                    } else {
                                        out.put("src", "");
                                    }
                                    return out.toString();
                                }
                            } catch (Throwable ignored) {
                            }
                        }
                    }
                }

                String safeFolder = (targetFolder != null ? new File(targetFolder).getName() : "Jaidi Gallery")
                        .replaceAll("[\\\\/:*?\"<>|]", "_").trim();
                if (safeFolder.isEmpty()) safeFolder = "Jaidi Gallery";

                if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
                    ContentValues values = new ContentValues();
                    values.put(MediaStore.MediaColumns.DISPLAY_NAME, safeName);
                    values.put(MediaStore.MediaColumns.MIME_TYPE, mime);
                    values.put(MediaStore.MediaColumns.RELATIVE_PATH, Environment.DIRECTORY_PICTURES + "/" + safeFolder);
                    Uri uri = getContentResolver().insert(MediaStore.Images.Media.EXTERNAL_CONTENT_URI, values);
                    if (uri != null) {
                        try (OutputStream os = getContentResolver().openOutputStream(uri)) {
                            if (os != null) {
                                os.write(bytes);
                                os.flush();
                            }
                        }
                        String actualPath = resolveRealPathFromUri(uri);
                        if (actualPath == null || actualPath.isEmpty()) {
                            actualPath = Environment.getExternalStoragePublicDirectory(Environment.DIRECTORY_PICTURES).getAbsolutePath() + "/" + safeFolder + "/" + safeName;
                        }
                        File checkFile = new File(actualPath);
                        MediaScannerConnection.scanFile(MainActivity.this, new String[]{actualPath}, new String[]{mime}, null);
                        out.put("ok", true);
                        out.put("path", actualPath);
                        if (checkFile.exists() && checkFile.length() > 0 && checkFile.canRead()) {
                            String encoded = Uri.encode(actualPath.startsWith("/") ? actualPath.substring(1) : actualPath, "/");
                            out.put("src", "https://" + ASSET_HOST + LOCAL_PREFIX + encoded);
                        } else {
                            out.put("src", "");
                        }
                        return out.toString();
                    }
                }

                File dir = resolveTargetFolder(safeFolder);
                target = new File(dir, safeName);
                try (FileOutputStream fos = new FileOutputStream(target)) {
                    fos.write(bytes);
                    fos.flush();
                    try { fos.getFD().sync(); } catch (Throwable ignored) {}
                }
                MediaScannerConnection.scanFile(MainActivity.this, new String[]{target.getAbsolutePath()}, new String[]{mime}, null);
                out.put("ok", true);
                out.put("path", target.getAbsolutePath());
                if (target.exists() && target.length() > 0 && target.canRead()) {
                    String encoded = Uri.encode(target.getAbsolutePath().startsWith("/") ? target.getAbsolutePath().substring(1) : target.getAbsolutePath(), "/");
                    out.put("src", "https://" + ASSET_HOST + LOCAL_PREFIX + encoded);
                } else {
                    out.put("src", "");
                }
                return out.toString();
            } catch (Throwable t) {
                try {
                    out.put("ok", false);
                    out.put("error", t.getMessage() != null ? t.getMessage() : "Save failed");
                } catch (Throwable ignored) {
                }
                return out.toString();
            }
        }

        @JavascriptInterface
        public void syncPreferences(String json) {
            try {
                String safeJson = json != null ? json : "{}";
                SharedPreferences prefs = getSharedPreferences(PREFS_NAME, Context.MODE_PRIVATE);
                prefs.edit().putString(PREFS_KEY_JSON, safeJson).apply();
                JSONObject obj = new JSONObject(safeJson);
                if (obj.has("appTheme")) {
                    final boolean isLight = "light".equals(obj.optString("appTheme"));
                    runOnUiThread(() -> applySystemBarsTheme(isLight));
                }
            } catch (Throwable ignored) {
            }
        }

        @JavascriptInterface
        public void setSystemTheme(boolean isLight) {
            runOnUiThread(() -> applySystemBarsTheme(isLight));
        }

        @JavascriptInterface
        public String getSavedPreferences() {
            try {
                SharedPreferences prefs = getSharedPreferences(PREFS_NAME, Context.MODE_PRIVATE);
                return prefs.getString(PREFS_KEY_JSON, "");
            } catch (Throwable ignored) {
                return "";
            }
        }

        @JavascriptInterface
        public String getCachedMedia() {
            return loadMediaIndexCacheFromDisk();
        }

        @JavascriptInterface
        public void scanMedia() {
            scanDeviceMediaAsync(true);
        }

        @JavascriptInterface
        public boolean fileExists(String path) {
            try {
                if (path == null || path.trim().isEmpty()) return false;
                File f = new File(path);
                return f.exists() && f.isFile() && f.length() > 0L;
            } catch (Throwable ignored) {
                return false;
            }
        }

        @JavascriptInterface
        public boolean moveFile(String path, String targetFolder) {
            try {
                return new JSONObject(performMoveFile(path, targetFolder)).optBoolean("ok", false);
            } catch (Throwable e) {
                return false;
            }
        }

        @JavascriptInterface
        public String moveFileEx(String path, String targetFolder) {
            return performMoveFile(path, targetFolder);
        }

        @JavascriptInterface
        public boolean copyFile(String path, String targetFolder) {
            try {
                return new JSONObject(performCopyFile(path, targetFolder)).optBoolean("ok", false);
            } catch (Throwable e) {
                return false;
            }
        }

        @JavascriptInterface
        public String copyFileEx(String path, String targetFolder) {
            return performCopyFile(path, targetFolder);
        }

        @JavascriptInterface
        public void moveFilesBatchAsync(String pathsJson, String targetFolder) {
            fileOpExecutor.execute(() -> {
                JSONObject res = new JSONObject();
                JSONArray completed = new JSONArray();
                List<String> toScan = new ArrayList<>();
                int failedCount = 0;
                boolean needAllFiles = false;
                String lastError = "";
                try {
                    JSONArray input = new JSONArray(pathsJson != null ? pathsJson : "[]");
                    int total = input.length();
                    if (total == 0) {
                        res.put("ok", false);
                        res.put("items", completed);
                        res.put("error", "No files selected");
                        notifyBatchFileOpComplete("move", res.toString());
                        return;
                    }

                    File dir = resolveTargetFolder(targetFolder);
                    String dstFolderName = dir.getName();
                    boolean dstIsSd = isRemovableSdPath(dir.getAbsolutePath());
                    boolean hasAllFiles = Build.VERSION.SDK_INT < Build.VERSION_CODES.R || Environment.isExternalStorageManager();

                    // If moving to/from removable SD card without SAF permission or All-Files access, open picker once cleanly
                    boolean anySrcSd = false;
                    for (int i = 0; i < total; i++) {
                        String p = input.optString(i, "");
                        if (isRemovableSdPath(p)) { anySrcSd = true; break; }
                    }
                    if ((dstIsSd || anySrcSd) && !hasPersistedSdCardAccess() && !hasAllFiles) {
                        requestSdCardAccess();
                        res.put("ok", false);
                        res.put("needSdAccess", true);
                        res.put("items", completed);
                        res.put("error", "Select your SD Card root to allow writing");
                        notifyBatchFileOpComplete("move", res.toString());
                        return;
                    }

                    boolean dirReady = dir.exists() || dir.mkdirs();

                    for (int i = 0; i < total; i++) {
                        String srcPath = input.optString(i, "").trim();
                        if (srcPath.isEmpty()) continue;
                        File src = new File(srcPath);
                        notifyFileOpProgress("move", i + 1, total, src.getName());
                        if (!src.exists() || !src.isFile()) {
                            failedCount++;
                            continue;
                        }

                        String destName = src.getName();
                        File dst = new File(dir, destName);
                        String srcCanonical = src.getCanonicalPath();
                        if (srcCanonical.equals(dst.getCanonicalPath())) {
                            JSONObject item = new JSONObject();
                            item.put("srcPath", srcPath);
                            item.put("dstPath", dst.getAbsolutePath());
                            item.put("dstFolder", dstFolderName);
                            completed.put(item);
                            continue;
                        }
                        if (dst.exists()) {
                            int dot = destName.lastIndexOf('.');
                            String base = dot > 0 ? destName.substring(0, dot) : destName;
                            String ext = dot > 0 ? destName.substring(dot) : "";
                            destName = base + "_" + System.currentTimeMillis() + "_" + i + ext;
                            dst = new File(dir, destName);
                        }

                        String srcExt = getExtension(src.getName());

                        // 1. Fast atomic Java File.renameTo() directly to the EXACT real folder (zero popup)
                        if (dirReady && src.renameTo(dst) && dst.exists() && dst.isFile()) {
                            mediaUriCache.remove(srcCanonical);
                            evictThumbCacheForPath(srcCanonical);
                            purgeMediaStoreEntry(srcCanonical, srcExt);
                            toScan.add(srcPath);
                            toScan.add(dst.getAbsolutePath());
                            JSONObject item = new JSONObject();
                            item.put("srcPath", srcPath);
                            item.put("dstPath", dst.getAbsolutePath());
                            item.put("dstFolder", dstFolderName);
                            completed.put(item);
                            continue;
                        }

                        // 2. Real FileInputStream/FileOutputStream copy + verified byte length
                        long expectedBytes = src.length();
                        String finalDstPath = null;
                        boolean directCopied = false;
                        if (dirReady) {
                            try {
                                copyStream(src, dst);
                                if (dst.exists() && dst.isFile() && dst.length() == expectedBytes) {
                                    directCopied = true;
                                    finalDstPath = dst.getAbsolutePath();
                                } else if (dst.exists()) {
                                    dst.delete();
                                }
                            } catch (Throwable ignored) {
                                try { if (dst.exists()) dst.delete(); } catch (Throwable ignored2) {}
                            }
                        }

                        // 3. Removable SD card SAF DocumentFile write (exact real SD path)
                        if (!directCopied && dstIsSd && hasPersistedSdCardAccess()) {
                            if (copyViaSaf(src, dir, destName)) {
                                directCopied = true;
                                finalDstPath = dst.getAbsolutePath();
                            }
                        }

                        if (finalDstPath == null) {
                            failedCount++;
                            if (dstIsSd && !hasPersistedSdCardAccess()) {
                                lastError = "SD card write access required";
                            } else if (!hasAllFiles && Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
                                needAllFiles = true;
                                lastError = "Enable All Files Access to move files without popups";
                            } else {
                                lastError = "Could not write to destination folder";
                            }
                            continue;
                        }

                        // Delete original using pure Java File.delete() / SAF ONLY — zero MediaStore popup
                        if (deleteSourceAfterMove(src, null)) {
                            purgeMediaStoreEntry(srcCanonical, srcExt);
                            evictThumbCacheForPath(srcCanonical);
                            toScan.add(srcPath);
                            toScan.add(finalDstPath);
                            JSONObject item = new JSONObject();
                            item.put("srcPath", srcPath);
                            item.put("dstPath", finalDstPath);
                            item.put("dstFolder", new File(finalDstPath).getParentFile() != null
                                    ? new File(finalDstPath).getParentFile().getName()
                                    : dstFolderName);
                            completed.put(item);
                        } else {
                            // Roll back copy cleanly so original stays untouched with zero duplicates
                            try {
                                File cf = new File(finalDstPath);
                                if (cf.exists()) cf.delete();
                            } catch (Throwable ignored) {}
                            failedCount++;
                            if (!hasAllFiles && Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
                                needAllFiles = true;
                                lastError = "Enable All Files Access to move files without popups";
                            } else {
                                lastError = "Storage permission required to remove original file";
                            }
                        }
                    }

                    if (!toScan.isEmpty()) {
                        MediaScannerConnection.scanFile(MainActivity.this, toScan.toArray(new String[0]), null, null);
                    }
                    if (completed.length() > 0) {
                        scanDeviceMediaAsync(true);
                    } else if (needAllFiles && Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
                        requestManageAllFilesAccess();
                        res.put("needAllFiles", true);
                    }
                    res.put("ok", completed.length() > 0);
                    res.put("items", completed);
                    res.put("failedCount", failedCount);
                    if (!lastError.isEmpty()) res.put("error", lastError);
                } catch (Throwable t) {
                    try {
                        res.put("ok", completed.length() > 0);
                        res.put("items", completed);
                        res.put("failedCount", failedCount + 1);
                        res.put("error", t.getMessage() != null ? t.getMessage() : "Move failed");
                    } catch (Throwable ignored2) {}
                }
                notifyBatchFileOpComplete("move", res.toString());
            });
        }

        @JavascriptInterface
        public void copyFilesBatchAsync(String pathsJson, String targetFolder) {
            fileOpExecutor.execute(() -> {
                JSONObject res = new JSONObject();
                JSONArray completed = new JSONArray();
                List<String> toScan = new ArrayList<>();
                int failedCount = 0;
                boolean needAllFiles = false;
                String lastError = "";
                try {
                    JSONArray input = new JSONArray(pathsJson != null ? pathsJson : "[]");
                    int total = input.length();
                    if (total == 0) {
                        res.put("ok", false);
                        res.put("items", completed);
                        res.put("error", "No files selected");
                        notifyBatchFileOpComplete("copy", res.toString());
                        return;
                    }

                    File dir = resolveTargetFolder(targetFolder);
                    String dstFolderName = dir.getName();
                    boolean dstIsSd = isRemovableSdPath(dir.getAbsolutePath());
                    boolean hasAllFiles = Build.VERSION.SDK_INT < Build.VERSION_CODES.R || Environment.isExternalStorageManager();

                    if (dstIsSd && !hasPersistedSdCardAccess() && !hasAllFiles) {
                        requestSdCardAccess();
                        res.put("ok", false);
                        res.put("needSdAccess", true);
                        res.put("items", completed);
                        res.put("error", "Select your SD Card root to allow writing");
                        notifyBatchFileOpComplete("copy", res.toString());
                        return;
                    }

                    boolean dirReady = dir.exists() || dir.mkdirs();

                    for (int i = 0; i < total; i++) {
                        String srcPath = input.optString(i, "").trim();
                        if (srcPath.isEmpty()) continue;
                        File src = new File(srcPath);
                        notifyFileOpProgress("copy", i + 1, total, src.getName());
                        if (!src.exists() || !src.isFile()) {
                            failedCount++;
                            continue;
                        }

                        String destName = src.getName();
                        File dst = new File(dir, destName);
                        if (dst.exists()) {
                            int dot = destName.lastIndexOf('.');
                            String base = dot > 0 ? destName.substring(0, dot) : destName;
                            String ext = dot > 0 ? destName.substring(dot) : "";
                            destName = base + "_copy_" + System.currentTimeMillis() + "_" + i + ext;
                            dst = new File(dir, destName);
                        }

                        long expectedBytes = src.length();
                        String finalDstPath = null;
                        if (dirReady) {
                            try {
                                copyStream(src, dst);
                                if (dst.exists() && dst.isFile() && dst.length() == expectedBytes) {
                                    finalDstPath = dst.getAbsolutePath();
                                } else if (dst.exists()) {
                                    dst.delete();
                                }
                            } catch (Throwable ignored) {
                                try { if (dst.exists()) dst.delete(); } catch (Throwable ignored2) {}
                            }
                        }

                        if (finalDstPath == null && dstIsSd && hasPersistedSdCardAccess()) {
                            if (copyViaSaf(src, dir, destName)) {
                                finalDstPath = dst.getAbsolutePath();
                            }
                        }

                        if (finalDstPath == null) {
                            failedCount++;
                            if (dstIsSd && !hasPersistedSdCardAccess()) {
                                lastError = "SD card write access required";
                            } else if (!hasAllFiles && Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
                                needAllFiles = true;
                                lastError = "Enable All Files Access to copy into this folder";
                            } else {
                                lastError = "Could not copy to destination folder";
                            }
                            continue;
                        }

                        toScan.add(finalDstPath);
                        JSONObject item = new JSONObject();
                        item.put("srcPath", srcPath);
                        item.put("dstPath", finalDstPath);
                        item.put("dstFolder", new File(finalDstPath).getParentFile() != null
                                ? new File(finalDstPath).getParentFile().getName()
                                : dstFolderName);
                        completed.put(item);
                    }

                    if (!toScan.isEmpty()) {
                        MediaScannerConnection.scanFile(MainActivity.this, toScan.toArray(new String[0]), null, null);
                        scanDeviceMediaAsync(true);
                    } else if (needAllFiles && Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
                        requestManageAllFilesAccess();
                        res.put("needAllFiles", true);
                    }
                    res.put("ok", completed.length() > 0);
                    res.put("items", completed);
                    res.put("failedCount", failedCount);
                    if (!lastError.isEmpty()) res.put("error", lastError);
                } catch (Throwable t) {
                    try {
                        res.put("ok", completed.length() > 0);
                        res.put("items", completed);
                        res.put("failedCount", failedCount + 1);
                        res.put("error", t.getMessage() != null ? t.getMessage() : "Copy failed");
                    } catch (Throwable ignored2) {}
                }
                notifyBatchFileOpComplete("copy", res.toString());
            });
        }

        @JavascriptInterface
        public void scanDuplicatesAsync() {
            duplicateExecutor.execute(() -> {
                JSONObject out = new JSONObject();
                JSONArray groupsArr = new JSONArray();
                int totalDuplicates = 0;
                long totalReclaimable = 0L;
                try {
                    // Phase 1: Collect all real image/video files grouped by exact byte size
                    Map<Long, List<File>> bySize = new HashMap<>();
                    List<String> volumeNames = new ArrayList<>();
                    volumeNames.add("external");
                    if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
                        try {
                            for (String vol : MediaStore.getExternalVolumeNames(MainActivity.this)) {
                                if (vol != null && !volumeNames.contains(vol)) volumeNames.add(vol);
                            }
                        } catch (Throwable ignored) {}
                    }
                    Set<String> seenPaths = new HashSet<>();
                    ContentResolver cr = getContentResolver();
                    String[] proj = new String[]{
                            MediaStore.MediaColumns.DATA,
                            MediaStore.MediaColumns.SIZE
                    };
                    for (String vol : volumeNames) {
                        Uri[] uris = new Uri[]{
                                MediaStore.Images.Media.getContentUri(vol),
                                MediaStore.Video.Media.getContentUri(vol)
                        };
                        for (Uri u : uris) {
                            Cursor c = null;
                            try {
                                c = cr.query(u, proj, null, null, null);
                                if (c == null) continue;
                                int dataIdx = c.getColumnIndex(MediaStore.MediaColumns.DATA);
                                int sizeIdx = c.getColumnIndex(MediaStore.MediaColumns.SIZE);
                                while (c.moveToNext()) {
                                    if (dataIdx < 0) continue;
                                    String path = c.getString(dataIdx);
                                    if (path == null || path.isEmpty()) continue;
                                    String lower = path.toLowerCase(Locale.ROOT);
                                    if (lower.contains("/.recyclebin/") || lower.contains("/.jaidi_trash/") || lower.contains("/.thumbnails/")) {
                                        continue;
                                    }
                                    if (!seenPaths.add(path)) continue;
                                    File f = new File(path);
                                    if (!f.exists() || !f.isFile()) continue;
                                    long sz = f.length();
                                    if (sz <= 0L && sizeIdx >= 0) sz = c.getLong(sizeIdx);
                                    if (sz <= 0L) continue;
                                    List<File> list = bySize.get(sz);
                                    if (list == null) {
                                        list = new ArrayList<>();
                                        bySize.put(sz, list);
                                    }
                                    list.add(f);
                                }
                            } catch (Throwable ignored) {
                            } finally {
                                if (c != null) try { c.close(); } catch (Throwable ignored) {}
                            }
                        }
                    }

                    // Phase 2: Partial SHA-256 -> Full SHA-256 hash verification for size collisions
                    Map<String, List<File>> verifiedGroups = new HashMap<>();
                    for (Map.Entry<Long, List<File>> entry : bySize.entrySet()) {
                        List<File> candidates = entry.getValue();
                        if (candidates.size() < 2) continue;

                        Map<String, List<File>> byPartial = new HashMap<>();
                        for (File f : candidates) {
                            String ph = computeSha256Partial(f);
                            if (ph == null) continue;
                            String pk = entry.getKey() + ":" + ph;
                            List<File> plist = byPartial.get(pk);
                            if (plist == null) {
                                plist = new ArrayList<>();
                                byPartial.put(pk, plist);
                            }
                            plist.add(f);
                        }

                        for (List<File> pGroup : byPartial.values()) {
                            if (pGroup.size() < 2) continue;
                            for (File f : pGroup) {
                                String fh = computeSha256Full(f);
                                if (fh == null) continue;
                                String fk = entry.getKey() + ":" + fh;
                                List<File> vlist = verifiedGroups.get(fk);
                                if (vlist == null) {
                                    vlist = new ArrayList<>();
                                    verifiedGroups.put(fk, vlist);
                                }
                                vlist.add(f);
                            }
                        }
                    }

                    // Build JSON sorted by reclaimable bytes descending
                    List<JSONObject> groupObjs = new ArrayList<>();
                    for (Map.Entry<String, List<File>> entry : verifiedGroups.entrySet()) {
                        List<File> dupes = entry.getValue();
                        if (dupes.size() < 2) continue;
                        Collections.sort(dupes, new Comparator<File>() {
                            @Override
                            public int compare(File a, File b) {
                                return Long.compare(a.lastModified(), b.lastModified());
                            }
                        });
                        JSONArray itemsArr = new JSONArray();
                        long fileSize = dupes.get(0).length();
                        String hashKey = entry.getKey();
                        for (File f : dupes) {
                            String abs = f.getAbsolutePath();
                            String name = f.getName();
                            String ext = getExtension(name);
                            String type = VIDEO_EXTS.contains(ext) ? "video" : "image";
                            String folder = f.getParentFile() != null ? f.getParentFile().getName() : "Internal";
                            String encoded = Uri.encode(abs.startsWith("/") ? abs.substring(1) : abs, "/");
                            JSONObject item = new JSONObject();
                            item.put("id", "dup_" + abs.hashCode());
                            item.put("name", name);
                            item.put("path", abs);
                            item.put("folder", folder);
                            item.put("type", type);
                            item.put("ext", ext);
                            item.put("isRawOrPro", RAW_PRO_EXTS.contains(ext));
                            item.put("sizeBytes", f.length());
                            item.put("width", 0);
                            item.put("height", 0);
                            item.put("dateTakenMs", f.lastModified());
                            item.put("lastModifiedMs", f.lastModified());
                            item.put("hash", hashKey);
                            item.put("src", "https://" + ASSET_HOST + LOCAL_PREFIX + encoded);
                            itemsArr.put(item);
                        }
                        long reclaimable = fileSize * (dupes.size() - 1);
                        totalDuplicates += (dupes.size() - 1);
                        totalReclaimable += reclaimable;
                        JSONObject g = new JSONObject();
                        g.put("key", "sha256:" + hashKey);
                        g.put("hash", hashKey);
                        g.put("reclaimableBytes", reclaimable);
                        g.put("items", itemsArr);
                        groupObjs.add(g);
                    }
                    Collections.sort(groupObjs, new Comparator<JSONObject>() {
                        @Override
                        public int compare(JSONObject a, JSONObject b) {
                            return Long.compare(b.optLong("reclaimableBytes", 0L), a.optLong("reclaimableBytes", 0L));
                        }
                    });
                    for (JSONObject g : groupObjs) groupsArr.put(g);

                    out.put("groups", groupsArr);
                    out.put("totalDuplicates", totalDuplicates);
                    out.put("reclaimableBytes", totalReclaimable);
                } catch (Throwable t) {
                    try {
                        out.put("groups", groupsArr);
                        out.put("totalDuplicates", totalDuplicates);
                        out.put("reclaimableBytes", totalReclaimable);
                    } catch (Throwable ignored2) {}
                }
                notifyDuplicatesScanned(out.toString());
            });
        }

        @JavascriptInterface
        public boolean renameFile(String path, String newName) {
            try {
                if (path == null || newName == null) return false;
                File src = new File(path);
                if (!src.exists() || src.getParentFile() == null) return false;
                String safe = newName.replaceAll("[\\\\/:*?\"<>|]", "_").trim();
                if (safe.isEmpty()) return false;
                File dst = new File(src.getParentFile(), safe);
                if (dst.exists() && !src.getCanonicalPath().equals(dst.getCanonicalPath())) return false;
                boolean ok = src.renameTo(dst);
                if (!ok && isRemovableSdPath(src.getAbsolutePath()) && hasPersistedSdCardAccess()) {
                    DocumentFile doc = findSafDocument(src);
                    if (doc != null && doc.isFile()) {
                        ok = doc.renameTo(safe);
                    }
                }
                if (ok) {
                    MediaScannerConnection.scanFile(MainActivity.this,
                            new String[]{src.getAbsolutePath(), dst.getAbsolutePath()}, null, null);
                }
                return ok;
            } catch (Throwable e) {
                return false;
            }
        }

        @JavascriptInterface
        public String deleteToTrashSmart(String path) {
            try {
                if (path == null || path.trim().isEmpty()) return "failed";
                File src = new File(path);
                if (!src.exists() || !src.isFile()) {
                    purgeMediaStoreEntry(path, getExtension(path));
                    MediaScannerConnection.scanFile(MainActivity.this, new String[]{path}, null, null);
                    return "ok";
                }

                // 1. Direct safe move/copy into app .RecycleBin folder (never permanently deletes!)
                File trashDir = getRecycleBinDir();
                if (trashDir != null && (trashDir.exists() || trashDir.mkdirs())) {
                    File dst = new File(trashDir, System.currentTimeMillis() + "_" + src.getName());
                    if (src.renameTo(dst)) {
                        recordTrashMapping(src.getAbsolutePath(), dst.getAbsolutePath());
                        purgeMediaStoreEntry(src.getAbsolutePath(), getExtension(src.getName()));
                        evictThumbCacheForPath(src.getAbsolutePath());
                        MediaScannerConnection.scanFile(MainActivity.this, new String[]{src.getAbsolutePath()}, null, null);
                        notifyTrashUpdated();
                        return "ok";
                    }
                    long expectedBytes = src.length();
                    try {
                        copyStream(src, dst);
                        boolean copiedOk = dst.exists() && dst.length() == expectedBytes;
                        boolean removedSrc = copiedOk && (src.delete()
                                || (isRemovableSdPath(src.getAbsolutePath()) && hasPersistedSdCardAccess() && deleteViaSaf(src)));
                        if (removedSrc) {
                            recordTrashMapping(src.getAbsolutePath(), dst.getAbsolutePath());
                            purgeMediaStoreEntry(src.getAbsolutePath(), getExtension(src.getName()));
                            evictThumbCacheForPath(src.getAbsolutePath());
                            MediaScannerConnection.scanFile(MainActivity.this, new String[]{src.getAbsolutePath()}, null, null);
                            notifyTrashUpdated();
                            return "ok";
                        }
                    } catch (Throwable ignored) {
                    }
                    if (dst.exists()) dst.delete();
                }

                // 2. Android 11-15+ Scoped Storage Trash ONLY (NEVER fall back to permanent delete!)
                String ext = getExtension(src.getName());
                if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
                    Uri mediaUri = scanAndResolveMediaStoreUri(src, ext);
                    if (mediaUri != null) {
                        pendingTrashPath = path;
                        pendingBatchSkipTrash = false;
                        final Uri targetUri = mediaUri;
                        runOnUiThread(() -> {
                            if (!isAlive()) {
                                pendingTrashPath = null;
                                return;
                            }
                            try {
                                IntentSenderRequest req = new IntentSenderRequest.Builder(
                                        MediaStore.createTrashRequest(
                                                getContentResolver(),
                                                Collections.singletonList(targetUri),
                                                true
                                        ).getIntentSender()
                                ).build();
                                trashRequestLauncher.launch(req);
                            } catch (Throwable t) {
                                String failedPath = pendingTrashPath;
                                pendingTrashPath = null;
                                notifyTrashResult(failedPath, false);
                            }
                        });
                        return "pending";
                    }
                }

                // Keep original file completely safe if Recycle Bin move could not be completed
                return "failed";
            } catch (Throwable e) {
                return "failed";
            }
        }

        @JavascriptInterface
        public String deleteFileDirect(String path) {
            try {
                if (path == null || path.trim().isEmpty()) return "failed";
                File src = new File(path);
                String ext = getExtension(path);
                if (!src.exists() || !src.isFile()) {
                    purgeMediaStoreEntry(path, ext);
                    evictThumbCacheForPath(path);
                    MediaScannerConnection.scanFile(MainActivity.this, new String[]{path}, null, null);
                    return "ok";
                }

                // 1. Direct filesystem delete when allowed (Android 5-9 or MANAGE_EXTERNAL_STORAGE)
                if (src.delete()) {
                    purgeMediaStoreEntry(src.getAbsolutePath(), ext);
                    evictThumbCacheForPath(src.getAbsolutePath());
                    MediaScannerConnection.scanFile(MainActivity.this, new String[]{src.getAbsolutePath()}, null, null);
                    return "ok";
                }

                // 2. Removable SD card SAF persisted write fallback
                if (isRemovableSdPath(src.getAbsolutePath()) && hasPersistedSdCardAccess() && deleteViaSaf(src)) {
                    purgeMediaStoreEntry(src.getAbsolutePath(), ext);
                    evictThumbCacheForPath(src.getAbsolutePath());
                    return "ok";
                }

                // 3. Scoped Storage MediaStore delete with typed URI & MediaScanner fallback
                Uri mediaUri = scanAndResolveMediaStoreUri(src, ext);
                if (mediaUri != null) {
                    if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
                        try {
                            int rows = getContentResolver().delete(mediaUri, null, null);
                            if (rows > 0 && !src.exists()) {
                                purgeMediaStoreEntry(src.getAbsolutePath(), ext);
                                evictThumbCacheForPath(src.getAbsolutePath());
                                MediaScannerConnection.scanFile(MainActivity.this, new String[]{src.getAbsolutePath()}, null, null);
                                return "ok";
                            }
                        } catch (Throwable ignored) {
                        }
                        if (!src.exists()) {
                            purgeMediaStoreEntry(src.getAbsolutePath(), ext);
                            evictThumbCacheForPath(src.getAbsolutePath());
                            MediaScannerConnection.scanFile(MainActivity.this, new String[]{src.getAbsolutePath()}, null, null);
                            return "ok";
                        }
                        pendingTrashPath = path;
                        pendingBatchSkipTrash = true;
                        final Uri targetUri = mediaUri;
                        runOnUiThread(() -> {
                            if (!isAlive()) {
                                pendingTrashPath = null;
                                pendingBatchSkipTrash = false;
                                return;
                            }
                            try {
                                IntentSenderRequest req = new IntentSenderRequest.Builder(
                                        MediaStore.createDeleteRequest(
                                                getContentResolver(),
                                                Collections.singletonList(targetUri)
                                        ).getIntentSender()
                                ).build();
                                trashRequestLauncher.launch(req);
                            } catch (Throwable t) {
                                String failedPath = pendingTrashPath;
                                pendingTrashPath = null;
                                pendingBatchSkipTrash = false;
                                notifyTrashResult(failedPath, false);
                            }
                        });
                        return "pending";
                    } else {
                        try {
                            int rows = getContentResolver().delete(mediaUri, null, null);
                            if (rows > 0 || !src.exists()) {
                                purgeMediaStoreEntry(src.getAbsolutePath(), ext);
                                evictThumbCacheForPath(src.getAbsolutePath());
                                MediaScannerConnection.scanFile(MainActivity.this, new String[]{src.getAbsolutePath()}, null, null);
                                return "ok";
                            }
                        } catch (SecurityException se) {
                            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q && se instanceof RecoverableSecurityException) {
                                RecoverableSecurityException rse = (RecoverableSecurityException) se;
                                pendingTrashPath = path;
                                pendingBatchSkipTrash = true;
                                runOnUiThread(() -> {
                                    if (!isAlive()) {
                                        pendingTrashPath = null;
                                        pendingBatchSkipTrash = false;
                                        return;
                                    }
                                    try {
                                        IntentSenderRequest req = new IntentSenderRequest.Builder(
                                                rse.getUserAction().getActionIntent().getIntentSender()
                                        ).build();
                                        trashRequestLauncher.launch(req);
                                    } catch (Throwable t) {
                                        String failedPath = pendingTrashPath;
                                        pendingTrashPath = null;
                                        pendingBatchSkipTrash = false;
                                        notifyTrashResult(failedPath, false);
                                    }
                                });
                                return "pending";
                            }
                        }
                    }
                }
                if (!src.exists()) {
                    purgeMediaStoreEntry(src.getAbsolutePath(), ext);
                    evictThumbCacheForPath(src.getAbsolutePath());
                    MediaScannerConnection.scanFile(MainActivity.this, new String[]{src.getAbsolutePath()}, null, null);
                    return "ok";
                }
                return "failed";
            } catch (Throwable e) {
                return "failed";
            }
        }

        @JavascriptInterface
        public String deleteFilesBatch(String pathsJson, boolean skipRecycleBin) {
            JSONObject out = new JSONObject();
            JSONArray okArr = new JSONArray();
            JSONArray pendingArr = new JSONArray();
            JSONArray failedArr = new JSONArray();
            try {
                if (pathsJson == null || pathsJson.trim().isEmpty()) {
                    out.put("ok", okArr);
                    out.put("pending", pendingArr);
                    out.put("failed", failedArr);
                    return out.toString();
                }
                JSONArray input = new JSONArray(pathsJson);
                List<String> scopedPaths = new ArrayList<>();
                List<Uri> scopedUris = new ArrayList<>();

                File trashDir = skipRecycleBin ? null : getRecycleBinDir();

                for (int i = 0; i < input.length(); i++) {
                    String path = input.optString(i, "").trim();
                    if (path.isEmpty()) continue;
                    File src = new File(path);
                    String ext = getExtension(path);

                    // Already deleted externally -> clean up MediaStore ghost entry immediately
                    if (!src.exists() || !src.isFile()) {
                        purgeMediaStoreEntry(path, ext);
                        okArr.put(path);
                        continue;
                    }

                    boolean handled = false;
                    if (!skipRecycleBin && trashDir != null && (trashDir.exists() || trashDir.mkdirs())) {
                        File dst = new File(trashDir, System.currentTimeMillis() + "_" + i + "_" + src.getName());
                        if (src.renameTo(dst)) {
                            recordTrashMapping(src.getAbsolutePath(), dst.getAbsolutePath());
                            purgeMediaStoreEntry(src.getAbsolutePath(), ext);
                            evictThumbCacheForPath(src.getAbsolutePath());
                            okArr.put(path);
                            handled = true;
                        } else {
                            long expected = src.length();
                            try {
                                copyStream(src, dst);
                                boolean copiedOk = dst.exists() && dst.length() == expected;
                                boolean removedSrc = copiedOk && (src.delete()
                                        || (isRemovableSdPath(src.getAbsolutePath()) && hasPersistedSdCardAccess() && deleteViaSaf(src)));
                                if (removedSrc) {
                                    recordTrashMapping(src.getAbsolutePath(), dst.getAbsolutePath());
                                    purgeMediaStoreEntry(src.getAbsolutePath(), ext);
                                    evictThumbCacheForPath(src.getAbsolutePath());
                                    okArr.put(path);
                                    handled = true;
                                }
                            } catch (Throwable ignored) {
                            }
                            if (!handled && dst.exists()) dst.delete();
                        }
                    } else if (skipRecycleBin) {
                        if (src.delete()) {
                            purgeMediaStoreEntry(src.getAbsolutePath(), ext);
                            evictThumbCacheForPath(src.getAbsolutePath());
                            okArr.put(path);
                            handled = true;
                        }
                    }

                    // Bare SAF delete ONLY when permanently deleting (never for Move to Recycle Bin!)
                    if (skipRecycleBin && !handled && isRemovableSdPath(src.getAbsolutePath()) && hasPersistedSdCardAccess() && deleteViaSaf(src)) {
                        purgeMediaStoreEntry(src.getAbsolutePath(), ext);
                        evictThumbCacheForPath(src.getAbsolutePath());
                        okArr.put(path);
                        handled = true;
                    }

                    if (handled) continue;

                    // Resolve MediaStore URI for Scoped Storage (Android 10-15+)
                    Uri mediaUri = scanAndResolveMediaStoreUri(src, ext);
                    if (mediaUri != null) {
                        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
                            if (skipRecycleBin) {
                                // Try silent delete for app-owned / MANAGE_EXTERNAL_STORAGE files first
                                try {
                                    int rows = getContentResolver().delete(mediaUri, null, null);
                                    if (rows > 0 && !src.exists()) {
                                        purgeMediaStoreEntry(src.getAbsolutePath(), ext);
                                        evictThumbCacheForPath(src.getAbsolutePath());
                                        okArr.put(path);
                                        continue;
                                    }
                                } catch (Throwable ignored) {
                                }
                            }
                            scopedPaths.add(path);
                            scopedUris.add(mediaUri);
                        } else if (skipRecycleBin) {
                            // Android 5.0 - 10 (API 21 - 29): permanent delete ONLY when requested
                            try {
                                int rows = getContentResolver().delete(mediaUri, null, null);
                                if (rows > 0 || !src.exists()) {
                                    purgeMediaStoreEntry(src.getAbsolutePath(), ext);
                                    evictThumbCacheForPath(src.getAbsolutePath());
                                    okArr.put(path);
                                } else {
                                    failedArr.put(path);
                                }
                            } catch (SecurityException se) {
                                if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q && se instanceof RecoverableSecurityException) {
                                    RecoverableSecurityException rse = (RecoverableSecurityException) se;
                                    if (scopedPaths.isEmpty()) {
                                        scopedPaths.add(path);
                                        pendingBatchPaths = Collections.singletonList(path);
                                        pendingBatchSkipTrash = true;
                                        runOnUiThread(() -> {
                                            if (!isAlive()) {
                                                pendingBatchPaths = null;
                                                return;
                                            }
                                            try {
                                                IntentSenderRequest req = new IntentSenderRequest.Builder(
                                                        rse.getUserAction().getActionIntent().getIntentSender()
                                                ).build();
                                                trashRequestLauncher.launch(req);
                                            } catch (Throwable t) {
                                                List<String> failed = pendingBatchPaths;
                                                pendingBatchPaths = null;
                                                notifyBatchTrashResult(failed, false, true);
                                            }
                                        });
                                        pendingArr.put(path);
                                    } else {
                                        failedArr.put(path);
                                    }
                                } else {
                                    failedArr.put(path);
                                }
                            }
                        } else {
                            // Never call ContentResolver.delete() during Move to Recycle Bin on API 21-29!
                            failedArr.put(path);
                        }
                    } else {
                        failedArr.put(path);
                    }
                }

                // Rescan & live-update Recycle Bin badge for immediately completed items
                if (okArr.length() > 0) {
                    if (!skipRecycleBin) notifyTrashUpdated();
                    List<String> okPaths = new ArrayList<>();
                    for (int i = 0; i < okArr.length(); i++) okPaths.add(okArr.optString(i));
                    MediaScannerConnection.scanFile(MainActivity.this, okPaths.toArray(new String[0]), null, null);
                }

                // Launch ONE single system dialog on Android 11-15+ for all remaining scoped URIs
                if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R && !scopedUris.isEmpty()) {
                    pendingBatchPaths = new ArrayList<>(scopedPaths);
                    pendingBatchSkipTrash = skipRecycleBin;
                    for (String sp : scopedPaths) pendingArr.put(sp);
                    final List<Uri> uriList = new ArrayList<>(scopedUris);
                    final boolean doDirectDelete = skipRecycleBin;
                    runOnUiThread(() -> {
                        if (!isAlive()) {
                            pendingBatchPaths = null;
                            return;
                        }
                        try {
                            IntentSenderRequest req = new IntentSenderRequest.Builder(
                                    (doDirectDelete
                                            ? MediaStore.createDeleteRequest(getContentResolver(), uriList)
                                            : MediaStore.createTrashRequest(getContentResolver(), uriList, true)
                                    ).getIntentSender()
                            ).build();
                            trashRequestLauncher.launch(req);
                        } catch (Throwable t) {
                            // STRICT: never fall back to permanent createDeleteRequest() during Move to Recycle Bin!
                            List<String> failed = pendingBatchPaths;
                            pendingBatchPaths = null;
                            notifyBatchTrashResult(failed, false, doDirectDelete);
                        }
                    });
                }

                out.put("ok", okArr);
                out.put("pending", pendingArr);
                out.put("failed", failedArr);
                return out.toString();
            } catch (Throwable t) {
                try {
                    out.put("ok", okArr);
                    out.put("pending", pendingArr);
                    out.put("failed", failedArr);
                } catch (Throwable ignored) {}
                return out.toString();
            }
        }

        @JavascriptInterface
        public String restoreFromTrash(String originalPath) {
            try {
                if (originalPath == null || originalPath.trim().isEmpty()) return "failed";
                File orig = new File(originalPath);
                if (orig.exists() && orig.isFile() && orig.length() > 0L) {
                    return "ok";
                }

                // 1. Check our app-managed Recycle Bin manifest
                String trashedPath = popTrashMapping(originalPath);
                if (trashedPath != null && !trashedPath.isEmpty()) {
                    File trashedFile = new File(trashedPath);
                    if (trashedFile.exists()) {
                        File parent = orig.getParentFile();
                        if (parent != null && !parent.exists()) parent.mkdirs();
                        if (trashedFile.renameTo(orig)) {
                            MediaScannerConnection.scanFile(MainActivity.this, new String[]{orig.getAbsolutePath()}, null, null);
                            return "ok";
                        }
                        try {
                            copyStream(trashedFile, orig);
                            if (orig.exists() && orig.length() == trashedFile.length()) {
                                trashedFile.delete();
                                MediaScannerConnection.scanFile(MainActivity.this, new String[]{orig.getAbsolutePath()}, null, null);
                                return "ok";
                            }
                        } catch (Throwable ignored) {
                        }
                        // Put mapping back if restore failed
                        recordTrashMapping(originalPath, trashedPath);
                        return "failed";
                    }
                }

                // 2. Android 11-15+ MediaStore system Trash untrash fallback
                if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
                    Uri trashedUri = findTrashedMediaStoreUri(originalPath, getExtension(originalPath));
                    if (trashedUri != null) {
                        pendingRestorePath = originalPath;
                        final Uri u = trashedUri;
                        runOnUiThread(() -> {
                            if (!isAlive()) {
                                pendingRestorePath = null;
                                return;
                            }
                            try {
                                IntentSenderRequest req = new IntentSenderRequest.Builder(
                                        MediaStore.createTrashRequest(
                                                getContentResolver(),
                                                Collections.singletonList(u),
                                                false
                                        ).getIntentSender()
                                ).build();
                                trashRequestLauncher.launch(req);
                            } catch (Throwable t) {
                                String rp = pendingRestorePath;
                                pendingRestorePath = null;
                                notifyRestoreResult(rp, false);
                            }
                        });
                        return "pending";
                    }
                }
                return "failed";
            } catch (Throwable e) {
                return "failed";
            }
        }

        @JavascriptInterface
        public boolean deleteFromTrashPermanent(String originalPath) {
            try {
                if (originalPath == null || originalPath.trim().isEmpty()) return false;
                boolean removed = false;
                String trashedPath = popTrashMapping(originalPath);
                if (trashedPath != null && !trashedPath.isEmpty()) {
                    File tf = new File(trashedPath);
                    if (tf.exists()) {
                        removed = tf.delete() || !tf.exists();
                    } else {
                        removed = true;
                    }
                }
                File orig = new File(originalPath);
                if (orig.exists()) {
                    removed = orig.delete() || removed;
                }
                if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
                    Uri trashedUri = findTrashedMediaStoreUri(originalPath, getExtension(originalPath));
                    if (trashedUri != null) {
                        try {
                            int rows = getContentResolver().delete(trashedUri, null, null);
                            if (rows > 0) removed = true;
                        } catch (Throwable ignored) {
                        }
                    }
                }
                purgeMediaStoreEntry(originalPath, getExtension(originalPath));
                evictThumbCacheForPath(originalPath);
                MediaScannerConnection.scanFile(MainActivity.this, new String[]{originalPath}, null, null);
                return removed || !orig.exists();
            } catch (Throwable e) {
                return false;
            }
        }

        @JavascriptInterface
        public boolean emptyTrashPermanent() {
            try {
                File trashRoot = getExternalFilesDir(null);
                if (trashRoot != null) {
                    for (String dirName : new String[]{".RecycleBin", ".jaidi_trash"}) {
                        File trashDir = new File(trashRoot, dirName);
                        if (trashDir.exists() && trashDir.isDirectory()) {
                            File[] files = trashDir.listFiles();
                            if (files != null) {
                                for (File f : files) {
                                    try {
                                        if (f.isFile()) f.delete();
                                    } catch (Throwable ignored) {
                                    }
                                }
                            }
                        }
                    }
                }
                writeTrashManifest(new JSONObject());
                evictThumbCacheForPath("trash");
                notifyTrashUpdated();
                return true;
            } catch (Throwable e) {
                return false;
            }
        }

        @JavascriptInterface
        public String getTrashItems() {
            return buildTrashItemsJson();
        }

        @JavascriptInterface
        public String getStorageRoots() {
            JSONArray out = new JSONArray();
            Set<String> seen = new HashSet<>();
            try {
                File primary = Environment.getExternalStorageDirectory();
                if (primary != null) {
                    String pp = primary.getCanonicalPath();
                    seen.add(pp);
                    JSONObject obj = new JSONObject();
                    obj.put("label", "Internal Storage");
                    obj.put("path", pp);
                    obj.put("isSd", false);
                    out.put(obj);
                }
                File[] extAppDirs = getExternalFilesDirs(null);
                if (extAppDirs != null) {
                    int sdIdx = 1;
                    for (File d : extAppDirs) {
                        if (d == null) continue;
                        String p = d.getAbsolutePath();
                        int idx = p.indexOf("/Android/data");
                        if (idx > 0) {
                            File root = new File(p.substring(0, idx));
                            String rp = root.getCanonicalPath();
                            if (!seen.contains(rp) && root.exists()) {
                                seen.add(rp);
                                JSONObject obj = new JSONObject();
                                obj.put("label", sdIdx == 1 ? "SD Card" : "SD Card " + sdIdx);
                                obj.put("path", rp);
                                obj.put("isSd", true);
                                out.put(obj);
                                sdIdx++;
                            }
                        }
                    }
                }
            } catch (Throwable ignored) {
            }
            return out.toString();
        }

        @JavascriptInterface
        public String listDirectory(String dirPath) {
            JSONArray out = new JSONArray();
            try {
                if (dirPath == null || dirPath.trim().isEmpty()) return out.toString();
                File dir = new File(dirPath.trim());
                if (!dir.exists() || !dir.isDirectory()) return out.toString();
                File[] children = dir.listFiles();
                if (children == null) return out.toString();

                List<File> dirs = new ArrayList<>();
                for (File f : children) {
                    if (f == null || !f.isDirectory()) continue;
                    String name = f.getName();
                    if (name == null || name.isEmpty() || name.startsWith(".")) continue;
                    String lower = name.toLowerCase(Locale.ROOT);
                    if (lower.equals("recyclebin") || lower.equals("jaidi_trash")) continue;
                    // Skip restricted Android/data & Android/obb
                    String full = f.getAbsolutePath().toLowerCase(Locale.ROOT);
                    if (full.endsWith("/android/data") || full.endsWith("/android/obb")) continue;
                    dirs.add(f);
                }
                Collections.sort(dirs, new Comparator<File>() {
                    @Override
                    public int compare(File a, File b) {
                        return a.getName().compareToIgnoreCase(b.getName());
                    }
                });
                for (File d : dirs) {
                    JSONObject obj = new JSONObject();
                    obj.put("name", d.getName());
                    obj.put("path", d.getAbsolutePath());
                    out.put(obj);
                }
            } catch (Throwable ignored) {
            }
            return out.toString();
        }

        @JavascriptInterface
        public String createDirectory(String parentPath, String folderName) {
            JSONObject res = new JSONObject();
            try {
                res.put("ok", false);
                if (parentPath == null || parentPath.trim().isEmpty() || folderName == null || folderName.trim().isEmpty()) {
                    res.put("error", "Invalid folder name");
                    return res.toString();
                }
                String safe = folderName.trim().replaceAll("[\\\\/:*?\"<>|]", "_").trim();
                if (safe.isEmpty() || ".".equals(safe) || "..".equals(safe)) {
                    res.put("error", "Invalid folder name");
                    return res.toString();
                }
                File target = new File(new File(parentPath.trim()), safe);
                if (target.exists() && target.isDirectory()) {
                    res.put("ok", true);
                    res.put("path", target.getAbsolutePath());
                    return res.toString();
                }
                if (target.mkdirs() || target.exists()) {
                    res.put("ok", true);
                    res.put("path", target.getAbsolutePath());
                    return res.toString();
                }
                if (isRemovableSdPath(target.getAbsolutePath()) && hasPersistedSdCardAccess()) {
                    DocumentFile saf = ensureSafDirectory(target);
                    if (saf != null) {
                        res.put("ok", true);
                        res.put("path", target.getAbsolutePath());
                        return res.toString();
                    }
                }
                res.put("error", "Permission denied — could not create folder");
            } catch (Throwable t) {
                try { res.put("error", t.getMessage() != null ? t.getMessage() : "Could not create folder"); } catch (Throwable ignored2) {}
            }
            return res.toString();
        }

        @JavascriptInterface
        public boolean hasSdCardAccess() {
            return hasPersistedSdCardAccess();
        }

        @JavascriptInterface
        public void requestSdCardAccess() {
            runOnUiThread(() -> {
                if (!isAlive()) return;
                try {
                    Intent intent = new Intent(Intent.ACTION_OPEN_DOCUMENT_TREE);
                    intent.addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION
                            | Intent.FLAG_GRANT_WRITE_URI_PERMISSION
                            | Intent.FLAG_GRANT_PERSISTABLE_URI_PERMISSION);
                    sdCardTreeLauncher.launch(intent);
                } catch (Throwable t) {
                    Toast.makeText(MainActivity.this, "Could not open SD card picker", Toast.LENGTH_SHORT).show();
                }
            });
        }

        @JavascriptInterface
        public boolean deleteToTrash(String path) {
            String status = deleteToTrashSmart(path);
            return "ok".equals(status);
        }

        @JavascriptInterface
        public boolean createFolder(String folderName) {
            try {
                File dir = resolveTargetFolder(folderName);
                return dir != null && dir.exists() && dir.isDirectory();
            } catch (Throwable e) {
                return false;
            }
        }

        @JavascriptInterface
        public void shareFile(String path, String mimeType) {
            runOnUiThread(() -> {
                if (!isAlive()) return;
                try {
                    if (path == null || path.isEmpty()) {
                        Toast.makeText(MainActivity.this, "File not found", Toast.LENGTH_SHORT).show();
                        return;
                    }
                    File file = new File(path);
                    if (!file.exists()) {
                        Toast.makeText(MainActivity.this, "File not found", Toast.LENGTH_SHORT).show();
                        return;
                    }
                    Uri contentUri = FileProvider.getUriForFile(
                            MainActivity.this,
                            getPackageName() + ".fileprovider",
                            file
                    );
                    Intent share = new Intent(Intent.ACTION_SEND);
                    share.setType(mimeType != null && !mimeType.isEmpty() ? mimeType : getMimeTypeForFile(file.getName()));
                    share.putExtra(Intent.EXTRA_STREAM, contentUri);
                    share.addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION);
                    startActivity(Intent.createChooser(share, "Share via"));
                } catch (Throwable e) {
                    if (isAlive()) {
                        Toast.makeText(MainActivity.this, "Could not share file", Toast.LENGTH_SHORT).show();
                    }
                }
            });
        }

        @JavascriptInterface
        public String getExifJson(String path) {
            JSONObject obj = new JSONObject();
            try {
                ExifInterface exif = new ExifInterface(path);
                putIfNotNull(obj, "cameraMake", exif.getAttribute(ExifInterface.TAG_MAKE));
                putIfNotNull(obj, "cameraModel", exif.getAttribute(ExifInterface.TAG_MODEL));
                putIfNotNull(obj, "lens", exif.getAttribute(ExifInterface.TAG_LENS_MODEL));
                putIfNotNull(obj, "iso", exif.getAttribute(ExifInterface.TAG_PHOTOGRAPHIC_SENSITIVITY));
                putIfNotNull(obj, "aperture", exif.getAttribute(ExifInterface.TAG_F_NUMBER));
                putIfNotNull(obj, "shutterSpeed", exif.getAttribute(ExifInterface.TAG_EXPOSURE_TIME));
                putIfNotNull(obj, "focalLength", exif.getAttribute(ExifInterface.TAG_FOCAL_LENGTH));
                putIfNotNull(obj, "colorSpace", exif.getAttribute(ExifInterface.TAG_COLOR_SPACE));
            } catch (Exception ignored) {
            }
            return obj.toString();
        }

        private void putIfNotNull(JSONObject obj, String key, String val) {
            if (val != null && !val.trim().isEmpty()) {
                try {
                    obj.put(key, val.trim());
                } catch (Exception ignored) {
                }
            }
        }

        @JavascriptInterface
        public void openExternalUrl(String url) {
            if (url == null || url.trim().isEmpty()) return;
            runOnUiThread(() -> {
                if (!isAlive()) return;
                try {
                    openExternalUri(Uri.parse(url.trim()));
                } catch (Throwable ignored) {
                }
            });
        }

        @JavascriptInterface
        public void showToast(String msg) {
            if (msg == null) return;
            runOnUiThread(() -> {
                if (!isAlive()) return;
                try {
                    Toast.makeText(MainActivity.this, msg, Toast.LENGTH_SHORT).show();
                } catch (Throwable ignored) {
                }
            });
        }



        @JavascriptInterface
        public void setOrientationLocked(boolean locked) {
            runOnUiThread(() -> {
                if (!isAlive()) return;
                try {
                    setRequestedOrientation(
                            locked ? ActivityInfo.SCREEN_ORIENTATION_LOCKED : ActivityInfo.SCREEN_ORIENTATION_PORTRAIT
                    );
                } catch (Throwable ignored) {
                }
            });
        }

        @JavascriptInterface
        public void setScreenBrightness(int percent) {
            runOnUiThread(() -> {
                if (!isAlive()) return;
                try {
                    WindowManager.LayoutParams lp = getWindow().getAttributes();
                    if (percent < 0) {
                        lp.screenBrightness = WindowManager.LayoutParams.BRIGHTNESS_OVERRIDE_NONE;
                    } else {
                        lp.screenBrightness = Math.max(0.05f, Math.min(1.0f, percent / 100.0f));
                    }
                    getWindow().setAttributes(lp);
                } catch (Throwable ignored) {
                }
            });
        }

        @JavascriptInterface
        public boolean setWallpaper(String path, String target) {
            Bitmap bmp = null;
            try {
                if (path == null || path.isEmpty()) return false;
                File f = new File(path);
                if (!f.exists() || !f.canRead()) return false;
                // Safe downsampled decode (<= 2560px) prevents OOM on 12MP-200MP photos
                bmp = SafeMediaDecoder.decodeBitmapForFullView(f.getAbsolutePath(), 2560);
                if (bmp == null || bmp.isRecycled()) return false;
                WallpaperManager wm = WallpaperManager.getInstance(MainActivity.this);
                int flags = WallpaperManager.FLAG_SYSTEM | WallpaperManager.FLAG_LOCK;
                if ("home".equalsIgnoreCase(target)) {
                    flags = WallpaperManager.FLAG_SYSTEM;
                } else if ("lock".equalsIgnoreCase(target)) {
                    flags = WallpaperManager.FLAG_LOCK;
                }
                if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.N) {
                    wm.setBitmap(bmp, null, true, flags);
                } else {
                    wm.setBitmap(bmp);
                }
                return true;
            } catch (Throwable t) {
                return false;
            } finally {
                try {
                    if (bmp != null && !bmp.isRecycled()) bmp.recycle();
                } catch (Throwable ignored) {
                }
            }
        }

        @JavascriptInterface
        public void openContactPhoto(String path) {
            runOnUiThread(() -> {
                if (!isAlive()) return;
                try {
                    if (path == null || path.isEmpty()) return;
                    File file = new File(path);
                    if (!file.exists()) return;
                    Uri contentUri = FileProvider.getUriForFile(
                            MainActivity.this,
                            getPackageName() + ".fileprovider",
                            file
                    );
                    Intent intent = new Intent(Intent.ACTION_ATTACH_DATA);
                    intent.setDataAndType(contentUri, getMimeTypeForFile(file.getName()));
                    intent.putExtra("mimeType", getMimeTypeForFile(file.getName()));
                    intent.addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION);
                    startActivity(Intent.createChooser(intent, "Set as"));
                } catch (Throwable e) {
                    if (isAlive()) {
                        Toast.makeText(MainActivity.this, "No app available for contact photo", Toast.LENGTH_SHORT).show();
                    }
                }
            });
        }

        @JavascriptInterface
        public boolean setWallpaperDataUrl(String dataUrl, String target) {
            Bitmap bmp = null;
            try {
                if (dataUrl == null || !dataUrl.contains(",")) return false;
                String b64 = dataUrl.substring(dataUrl.indexOf(',') + 1);
                byte[] bytes = Base64.decode(b64, Base64.DEFAULT);
                bmp = BitmapFactory.decodeByteArray(bytes, 0, bytes.length);
                if (bmp == null || bmp.isRecycled()) return false;
                WallpaperManager wm = WallpaperManager.getInstance(MainActivity.this);
                int flags = WallpaperManager.FLAG_SYSTEM | WallpaperManager.FLAG_LOCK;
                if ("home".equalsIgnoreCase(target)) {
                    flags = WallpaperManager.FLAG_SYSTEM;
                } else if ("lock".equalsIgnoreCase(target)) {
                    flags = WallpaperManager.FLAG_LOCK;
                }
                if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.N) {
                    wm.setBitmap(bmp, null, true, flags);
                } else {
                    wm.setBitmap(bmp);
                }
                return true;
            } catch (Throwable t) {
                return false;
            } finally {
                try {
                    if (bmp != null && !bmp.isRecycled()) bmp.recycle();
                } catch (Throwable ignored) {
                }
            }
        }

        @JavascriptInterface
        public void openContactPhotoDataUrl(String dataUrl) {
            runOnUiThread(() -> {
                if (!isAlive() || dataUrl == null || !dataUrl.contains(",")) return;
                try {
                    String b64 = dataUrl.substring(dataUrl.indexOf(',') + 1);
                    byte[] bytes = Base64.decode(b64, Base64.DEFAULT);
                    File cacheDir = new File(getCacheDir(), "contact_crop");
                    if (!cacheDir.exists()) cacheDir.mkdirs();
                    File outFile = new File(cacheDir, "contact_" + System.currentTimeMillis() + ".jpg");
                    try (FileOutputStream fos = new FileOutputStream(outFile)) {
                        fos.write(bytes);
                        fos.flush();
                        try { fos.getFD().sync(); } catch (Throwable ignored) {}
                    }
                    Uri contentUri = FileProvider.getUriForFile(
                            MainActivity.this,
                            getPackageName() + ".fileprovider",
                            outFile
                    );
                    Intent intent = new Intent(Intent.ACTION_ATTACH_DATA);
                    intent.addCategory(Intent.CATEGORY_DEFAULT);
                    intent.setDataAndType(contentUri, "image/*");
                    intent.putExtra("mimeType", "image/*");
                    intent.setClipData(ClipData.newRawUri("Contact photo", contentUri));
                    intent.addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION | Intent.FLAG_GRANT_WRITE_URI_PERMISSION);
                    try {
                        startActivity(Intent.createChooser(intent, "Set as contact photo"));
                    } catch (Throwable noAttachHandler) {
                        Intent fallback = new Intent(Intent.ACTION_EDIT);
                        fallback.setDataAndType(contentUri, "image/*");
                        fallback.setClipData(ClipData.newRawUri("Contact photo", contentUri));
                        fallback.addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION | Intent.FLAG_GRANT_WRITE_URI_PERMISSION);
                        startActivity(Intent.createChooser(fallback, "Set as contact photo"));
                    }
                } catch (Throwable e) {
                    if (isAlive()) {
                        Toast.makeText(MainActivity.this, "No app available for contact photo", Toast.LENGTH_SHORT).show();
                    }
                }
            });
        }

        @JavascriptInterface
        public String getInstalledVideoPlayers() {
            JSONArray out = new JSONArray();
            Set<String> seen = new HashSet<>();
            try {
                PackageManager pm = getPackageManager();
                Intent probe = new Intent(Intent.ACTION_VIEW);
                probe.setType("video/*");
                List<ResolveInfo> resolved = pm.queryIntentActivities(probe, PackageManager.MATCH_DEFAULT_ONLY);
                String selfPkg = getPackageName();
                if (resolved != null) {
                    for (ResolveInfo info : resolved) {
                        if (info == null || info.activityInfo == null) continue;
                        String pkg = info.activityInfo.packageName;
                        String cls = info.activityInfo.name;
                        if (pkg == null || cls == null || pkg.equals(selfPkg)) continue;
                        String key = pkg + "/" + cls;
                        if (!seen.add(key)) continue;
                        CharSequence labelCs = info.loadLabel(pm);
                        String label = labelCs != null ? labelCs.toString().trim() : pkg;
                        if (label.isEmpty()) label = pkg;
                        JSONObject item = new JSONObject();
                        item.put("packageName", pkg);
                        item.put("className", cls);
                        item.put("label", label);
                        out.put(item);
                    }
                }
            } catch (Throwable ignored) {
            }
            return out.toString();
        }

        @JavascriptInterface
        public boolean openVideoInPlayer(String path, String packageName, String className) {
            try {
                if (path == null || path.isEmpty() || packageName == null || packageName.isEmpty()) {
                    return false;
                }
                File file = new File(path);
                if (!file.exists()) {
                    runOnUiThread(() -> {
                        if (isAlive()) Toast.makeText(MainActivity.this, "File not found", Toast.LENGTH_SHORT).show();
                    });
                    return false;
                }
                Uri contentUri = FileProvider.getUriForFile(
                        MainActivity.this,
                        getPackageName() + ".fileprovider",
                        file
                );
                Intent intent = new Intent(Intent.ACTION_VIEW);
                intent.setDataAndType(contentUri, getMimeTypeForFile(file.getName()));
                if (className != null && !className.isEmpty()) {
                    intent.setComponent(new ComponentName(packageName, className));
                } else {
                    intent.setPackage(packageName);
                }
                intent.addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION | Intent.FLAG_ACTIVITY_NEW_TASK);
                startActivity(intent);
                return true;
            } catch (Throwable t) {
                return false;
            }
        }

        private boolean openVideoInMxPlayerOrChooser(File file) {
            try {
                Uri contentUri = FileProvider.getUriForFile(
                        MainActivity.this,
                        getPackageName() + ".fileprovider",
                        file
                );
                PackageManager pm = getPackageManager();
                String[] mxPackages = new String[]{
                        "com.mxtech.videoplayer.ad",
                        "com.mxtech.videoplayer.pro"
                };
                for (String pkg : mxPackages) {
                    try {
                        Intent mxIntent = new Intent(Intent.ACTION_VIEW);
                        mxIntent.setDataAndType(contentUri, "video/*");
                        mxIntent.setPackage(pkg);
                        mxIntent.addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION | Intent.FLAG_ACTIVITY_NEW_TASK);
                        if (mxIntent.resolveActivity(pm) != null) {
                            startActivity(mxIntent);
                            return true;
                        }
                    } catch (Throwable ignored) {
                    }
                }
                Intent fallback = new Intent(Intent.ACTION_VIEW);
                fallback.setDataAndType(contentUri, "video/*");
                fallback.addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION);
                startActivity(Intent.createChooser(fallback, "Open video with"));
                return true;
            } catch (Throwable t) {
                return false;
            }
        }

        @JavascriptInterface
        public void openWithExternalApp(String path, String mimeType) {
            runOnUiThread(() -> {
                if (!isAlive()) return;
                try {
                    if (path == null || path.isEmpty()) return;
                    File file = new File(path);
                    if (!file.exists()) {
                        Toast.makeText(MainActivity.this, "File not found", Toast.LENGTH_SHORT).show();
                        return;
                    }
                    String resolvedMime = (mimeType != null && !mimeType.isEmpty()) ? mimeType : getMimeTypeForFile(file.getName());
                    boolean isVideo = resolvedMime.startsWith("video/") || VIDEO_EXTS.contains(getExtension(file.getName()));
                    if (isVideo) {
                        if (!openVideoInMxPlayerOrChooser(file) && isAlive()) {
                            Toast.makeText(MainActivity.this, "No video player available", Toast.LENGTH_SHORT).show();
                        }
                        return;
                    }
                    Uri contentUri = FileProvider.getUriForFile(
                            MainActivity.this,
                            getPackageName() + ".fileprovider",
                            file
                    );
                    Intent intent = new Intent(Intent.ACTION_VIEW);
                    intent.setDataAndType(contentUri, resolvedMime);
                    intent.addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION);
                    startActivity(Intent.createChooser(intent, "Open with"));
                } catch (Throwable e) {
                    if (isAlive()) {
                        Toast.makeText(MainActivity.this, "No app available to open file", Toast.LENGTH_SHORT).show();
                    }
                }
            });
        }

        @JavascriptInterface
        public void exitApp() {
            runOnUiThread(() -> {
                if (isAlive()) finish();
            });
        }

        @JavascriptInterface
        public void setSystemVolume(int percent) {
            runOnUiThread(() -> {
                if (!isAlive()) return;
                try {
                    AudioManager am = (AudioManager) getSystemService(Context.AUDIO_SERVICE);
                    if (am != null) {
                        int max = am.getStreamMaxVolume(AudioManager.STREAM_MUSIC);
                        int target = Math.max(0, Math.min(max, Math.round((percent / 100.0f) * max)));
                        am.setStreamVolume(AudioManager.STREAM_MUSIC, target, 0);
                    }
                } catch (Throwable ignored) {
                }
            });
        }
    }
}
