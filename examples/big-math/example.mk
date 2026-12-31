.PHONY: all measure

all:
	../run.sh "$$(basename "$$(pwd)")"

measure: all
	../run.sh "$$(basename "$$(pwd)")" measure

outputs = original.50 pruned.50 for-compact.50 short.50 short.5c short.json short-claims.50
partials = original.50.zst.part results.md.part
