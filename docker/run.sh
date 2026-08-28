#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
PROJECT_ROOT="$(cd -- "${SCRIPT_DIR}/.." && pwd)"

IMAGE_NAME="${IMAGE_NAME:-nbe-system-t-dev}"
CONTAINER_NAME="${CONTAINER_NAME:-nbe-system-t-dev}"

DEFAULT_DOCKER_RUN_USER=""
if command -v id >/dev/null 2>&1; then
  DEFAULT_DOCKER_RUN_USER="$(id -u):$(id -g)"
fi
DOCKER_RUN_USER="${DOCKER_RUN_USER:-${DEFAULT_DOCKER_RUN_USER}}"

docker build \
  --file "${SCRIPT_DIR}/Dockerfile" \
  --tag "${IMAGE_NAME}" \
  "${PROJECT_ROOT}"

DOCKER_RUN_ARGS=(
  --rm
  --name "${CONTAINER_NAME}"
  --volume "${PROJECT_ROOT}:/workspace"
  --workdir /workspace
)

if [ -t 0 ] && [ -t 1 ]; then
  DOCKER_RUN_ARGS+=(--interactive --tty)
fi

if [ -n "${DOCKER_RUN_USER}" ]; then
  DOCKER_RUN_ARGS+=(--user "${DOCKER_RUN_USER}")
fi

if [ "$#" -eq 0 ]; then
  set -- bash
fi

docker run "${DOCKER_RUN_ARGS[@]}" "${IMAGE_NAME}" "$@"
