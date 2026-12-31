# syntax=docker/dockerfile:1
FROM debian:trixie-slim

RUN apt-get update && apt-get install -y --no-install-recommends \
      ca-certificates curl git build-essential rustc cargo clang llvm lld python3 zstd \
    && rm -rf /var/lib/apt/lists/*

ENV ELAN_HOME=/opt/elan KLEAN_ROOT=/opt/klean LAKE_JOBS=2
WORKDIR /opt/klean
COPY lean-toolchain ./
RUN curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh \
    && sh /tmp/elan-init.sh -y --no-modify-path --default-toolchain none \
    && /opt/elan/bin/elan toolchain install "$(cat lean-toolchain)" \
    && ln -s "$(/opt/elan/bin/lean --print-prefix)/bin" /opt/lean-bin
# Select the packaged toolchain even in a project with its own lean-toolchain.
ENV PATH=/opt/lean-bin:$PATH

# Resolve the pinned packages and build the exporter before copying local sources.
COPY lakefile.toml lake-manifest.json ./
RUN lake build CompCert.Driver.Load \
    && cd .lake/packages/compcertlean-verifier/compcert-port/tools/csyntax2sexp-rs \
    && cargo build --release --locked --offline \
    && test -x target/release/csyntax2sexp-rs

COPY Klean.lean EnvSpec.lean DECISIONS.md LICENSE NOTICE THIRD_PARTY_NOTICES.md ./
COPY extractor/ extractor/
COPY solver/ solver/
COPY Klean/ Klean/
COPY EnvSpec/ EnvSpec/
RUN lake build && lake build klean-extract klean-solve klean

# Exercise extraction, proof compilation and the audit without network access.
# The writable mount discards generated files when this step finishes.
RUN --network=none --mount=type=bind,source=examples/ring,target=/work,rw \
    cd /work && lake --dir=/opt/klean env /opt/klean/.lake/build/bin/klean verify --config .klean.toml \
    && test -s klean-summary.md
RUN --network=none --mount=type=bind,source=examples/flow,target=/work,rw \
    cd /work && lake --dir=/opt/klean env /opt/klean/.lake/build/bin/klean verify --config .klean.toml \
    && test -s .klean/work/verify/flow.jsonl && test -s .klean/work/verify/asm.jsonl \
    && cd queue && lake --dir=/opt/klean env /opt/klean/.lake/build/bin/klean verify --config .klean.toml \
    && grep -q 'contract-satisfied' .klean/work/verify/flow.jsonl

WORKDIR /work
ENTRYPOINT ["lake", "--dir=/opt/klean", "env", "/opt/klean/.lake/build/bin/klean"]
CMD ["verify", "--config", ".klean.toml"]
