#!/usr/bin/env bash
set -eu
modules=(Sharing)
for file in Sharing/*.lean Sharing/*/*.lean Kapre/*.lean; do
  name=${file%.lean}
  name=${name#Kapre/}
  modules+=("${name//\//.}")
done
lake env lean --run Replay.lean "${modules[@]}"
