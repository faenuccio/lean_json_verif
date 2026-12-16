#!/bin/bash
# Restore the settings that `final-on.sh` changed. Run as root:
#
#     sudo bench/scripts/final-off.sh
set -euo pipefail

state=/run/json-bench-settings

if [ "$(id -u)" -ne 0 ]; then echo "run this as root, with sudo" >&2; exit 1; fi
if [ ! -e "$state" ]; then echo "nothing to restore: $state does not exist" >&2; exit 1; fi

while read -r file value; do echo "$value" > "$file"; done < "$state"
rm "$state"
echo "the former settings are restored"
