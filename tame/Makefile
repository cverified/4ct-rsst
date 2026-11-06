# The code equations of the Flyspeck-Tame computation (code_thms.txt) and
# Isabelle's SML code for it (../build/tame/code/tame.ML), from Isabelle
# and the AFP as installed.  The build runs in its own process group
# (setsid: $! is then also the group id), which watch.sh kills if memory
# gets short.

ISABELLE = /usr/local/src/Isabelle2025-2/bin/isabelle
AFP = /usr/local/src/afp-2026-05-13/thys
B = ../build/tame

export:
	mkdir -p $(B)
	: > $(B)/mem.log
	setsid $(ISABELLE) build -d $(AFP) -D . -e > $(B)/build.log 2>&1 & \
	  pid=$$!; (cd $(B) && ../../tame/watch.sh $$pid); wait $$pid
	tail -3 $(B)/build.log

.PHONY: export
