# The toolchain of kraken/pinned/toolchain.lock. The release tag fixes the
# package versions, so the same C gives the same binary.
#
#   docker build --platform linux/amd64 -t lean-s3-pin -f kraken/pin.Dockerfile kraken
#   docker run --rm --platform linux/amd64 -v "$PWD:/w" -w /w lean-s3-pin kraken/pin.sh
FROM amazonlinux:2023.12.20261217.0
RUN dnf -y install gcc binutils libcurl-devel java-17-amazon-corretto-devel \
        python3 diffutils gawk findutils && dnf clean all
ENV CC=gcc JAVA_HOME=/usr/lib/jvm/java-17-amazon-corretto.x86_64
