# Prebuilt image for CI-first `klean verify`
# Lean 4.35.0 + precompiled manylibs (proofcert, bpflean, LNSym, x86lean)
# + compiled `csyntax2sexp` (via proofcert verifier) and the `klean` binary.
FROM ubuntu:24.04

ENV DEBIAN_FRONTEND=noninteractive
RUN apt-get update && apt-get install -y --no-install-recommends \
      ca-certificates curl git build-essential clang llvm lld python3 \
    && rm -rf /var/lib/apt/lists/*

ENV ELAN_HOME=/opt/elan
RUN curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf \
    | sh -s -- -y --default-toolchain none
ENV PATH=/opt/elan/bin:$PATH

WORKDIR /opt/klean
COPY lean-toolchain lakefile.toml lake-manifest.json ./
RUN lean --version | head -1 && lake exe cache get 2>/dev/null || true
COPY . .
RUN lake build && lake build klean

# `csyntax2sexp` build lives inside the proofcert verifier package.
RUN bash .lake/packages/compcertlean-verifier/verifier/tools/csem-extract.sh --help >/dev/null 2>&1 || true

ENV KLEAN_ROOT=/opt/klean
ENTRYPOINT ["/opt/klean/.lake/build/bin/klean"]
CMD ["verify", "--config", ".klean.toml"]
