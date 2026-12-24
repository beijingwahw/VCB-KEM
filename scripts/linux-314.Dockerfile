ARG BASE_IMAGE
FROM ${BASE_IMAGE}

RUN apt-get update \
    && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
        binutils \
        clang \
        git \
    && rm -rf /var/lib/apt/lists/* \
    && gcc --version \
    && clang --version

ENV PYTHONDONTWRITEBYTECODE=1
