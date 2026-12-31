include ../example.mk

.PHONY: clean

clean:
	rm -f $(outputs) $(partials) $(addsuffix .part,$(outputs))
	@for file in $(addsuffix .part[0-9]*,$(outputs)); do \
		case "$${file##*.part}" in *[!0-9]*) ;; *) rm -f "$$file" ;; esac; \
	done
