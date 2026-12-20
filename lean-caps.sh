#!/usr/bin/env bash
set -e
exe=$1
shift
exec "$exe" --threads=1 --memory=1800 "$@"
