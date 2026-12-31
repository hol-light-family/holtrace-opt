.PHONY: all

all:
	./run.sh

outputs = for-compact.50 short.50 short.5c
partials = prime.50.gz.part prime.50.part

.PHONY: clean

clean:
	rm -f $(outputs) $(partials) $(addsuffix .part,$(outputs))
	@for file in $(addsuffix .part[0-9]*,$(outputs)); do \
		case "$${file##*.part}" in *[!0-9]*) ;; *) rm -f "$$file" ;; esac; \
	done
