# Clean Linux environment for reproducing the build and the checks.
# Build:  docker build -t lean-comparison-geometry-check scripts/docker
FROM ubuntu:24.04
RUN apt-get update -qq && apt-get install -y -qq --no-install-recommends \
      ca-certificates curl git bubblewrap zstd xz-utils python3 && rm -rf /var/lib/apt/lists/*
ENV ELAN_HOME=/opt/elan PATH=/opt/elan/bin:$PATH
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh \
 && sh /tmp/elan-init.sh -y --default-toolchain none --no-modify-path \
 && elan toolchain install leanprover/lean4:v4.36.0-rc2 && elan default leanprover/lean4:v4.36.0-rc2 \
 && git config --system --add safe.directory '*'
WORKDIR /work
