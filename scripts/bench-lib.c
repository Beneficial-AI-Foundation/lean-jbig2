/* Optional jbig2dec worker for scripts/bench.sh --in-process (Plan §§6, 8.6).
 * This is a standalone test executable. It never links to the Lean decoder.
 * Use the public jbig2dec 0.20 ABI, including its runtime version check, so
 * the same runtime package as the CLI suffices without development headers.
 * https://github.com/ArtifexSoftware/jbig2dec/blob/0.20/jbig2.h */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct _Jbig2Ctx Context;
typedef struct _Jbig2GlobalCtx Globals;
typedef struct _Jbig2Allocator Allocator;
typedef struct _Jbig2Image {
    uint32_t width, height, stride;
    uint8_t *data;
    int refcount;
} Image;
typedef enum { EMBEDDED = 1 } Options;
typedef enum { DEBUG, INFO, WARNING, FATAL } Severity;
typedef void (*ErrorHandler)(void *, const char *, Severity, uint32_t);
extern Context *jbig2_ctx_new_imp(Allocator *, Options, Globals *, ErrorHandler, void *, int, int);
extern Allocator *jbig2_ctx_free(Context *);
extern Globals *jbig2_make_global_ctx(Context *);
extern Allocator *jbig2_global_ctx_free(Globals *);
extern int jbig2_data_in(Context *, const unsigned char *, size_t);
extern int jbig2_complete_page(Context *);
extern Image *jbig2_page_out(Context *);
extern void jbig2_release_page(Context *, Image *);

typedef struct { unsigned char *bytes; size_t size; } Input;

static Input load(const char *path)
{
    FILE *f = fopen(path, "rb");
    if (!f || fseek(f, 0, SEEK_END)) exit(1);
    long n = ftell(f);
    if (n < 0 || fseek(f, 0, SEEK_SET)) exit(1);
    Input data = {malloc(n ? (size_t)n : 1), (size_t)n};
    if (!data.bytes || fread(data.bytes, 1, data.size, f) != data.size || fclose(f))
        exit(1);
    return data;
}

static uint64_t now(void)
{
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) exit(1);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static void capture(void *flag, const char *message, Severity level, uint32_t segment)
{
    (void)message;
    (void)segment;
    if (level == FATAL) *(int *)flag = 1;
}

static void write_image(FILE *f, Image *image)
{
    size_t bytes = ((size_t)image->width + 7) / 8;
    if (!bytes || bytes > image->stride || !image->height || !image->data ||
        fprintf(f, "P4\n%" PRIu32 " %" PRIu32 "\n", image->width, image->height) < 0)
        exit(1);
    for (size_t r = 0; r < image->height; r++)
        if (fwrite(image->data + r * image->stride, 1, bytes, f) != bytes)
            exit(1);
}

/* The driver supplies the number of pages from an independent CLI run.
 * Any failure ends this worker and invalidates the entire input. */
static void sample(Input data, Input globals, Options opt, size_t count, const char *out)
{
    int fatal = 0;
    Globals *g = NULL;
    uint64_t start = now();
    if (globals.bytes) {
        Context *gc = jbig2_ctx_new_imp(NULL, EMBEDDED, NULL, capture, &fatal, 0, 20);
        if (!gc || jbig2_data_in(gc, globals.bytes, globals.size) < 0) exit(1);
        g = jbig2_make_global_ctx(gc);
        if (!g || fatal) exit(1);
    }
    Context *ctx = jbig2_ctx_new_imp(NULL, opt, g, capture, &fatal, 0, 20);
    if (!ctx || jbig2_data_in(ctx, data.bytes, data.size) < 0) exit(1);
    if (g) jbig2_global_ctx_free(g);
    if (jbig2_complete_page(ctx) < 0 || fatal) exit(1);
    Image **pages = calloc(count, sizeof(*pages));
    if (!pages) exit(1);
    for (size_t i = 0; i < count; i++) {
        pages[i] = jbig2_page_out(ctx);
        if (!pages[i]) exit(1);
    }
    if (jbig2_page_out(ctx) || fatal) exit(1);
    uint64_t elapsed = now() - start;

    FILE *f = fopen(out, "wb");
    if (!f) exit(1);
    for (size_t i = 0; i < count; i++) {
        write_image(f, pages[i]);
        jbig2_release_page(ctx, pages[i]);
    }
    free(pages);
    jbig2_ctx_free(ctx);
    if (fclose(f) || fatal) exit(1);
    printf("%" PRIu64 "\n", elapsed);
    if (fflush(stdout)) exit(1);
}

/* bench-lib PAGE_COUNT (--file|--embedded) INPUT OUTPUT [GLOBALS] */
int main(int argc, char **argv)
{
    if (argc != 5 && argc != 6) return 2;
    size_t count = strtoul(argv[1], NULL, 10);
    Options opt = strcmp(argv[2], "--embedded") == 0 ? EMBEDDED : 0;
    if (!count || (!opt && (argc == 6 || strcmp(argv[2], "--file")))) return 2;
    Input data = load(argv[3]);
    Input globals = argc == 6 ? load(argv[5]) : (Input){0};
    while (getchar() == '\n') sample(data, globals, opt, count, argv[4]);
    free(data.bytes);
    free(globals.bytes);
    return feof(stdin) ? 0 : 1;
}
