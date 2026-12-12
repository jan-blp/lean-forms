# lean-forms

Requires Linux or macOS, [elan](https://lean-lang.org/install/), Node.js 22+,
npm, CMake, Make, a C++ compiler, Python 3, curl, Git, and patch.

```sh
npm ci
make -f wasm/makefile setup
make -f wasm/makefile
lake -q exe forms-web person --open
```

Rebuild Wasm after changing a form. The first build downloads toolchains and takes time.
Keep the Batteries fork pinned for Wasm. Its revision differs from Mathlib's,
so skip `lake exe cache get` and use `MATHLIB_NO_CACHE_ON_UPDATE=1 lake update`
when updating dependencies.
The app opens at
`http://127.0.0.1:8080`; run `lake -q exe forms-web --help` for options.
Enter or leaving a field saves its edit; Submit applies pending edits, then sends the values.
