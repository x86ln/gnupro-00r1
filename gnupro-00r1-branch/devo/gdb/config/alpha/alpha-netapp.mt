# Target: Alpha-based NetApp box
#
# This is a somewhat unusual cross-debugger, in that it can examine core
# dumps; therefore, we stick "corelow.o" and "core-netapp.o" into
# "TDEPFILES", even though all the other ".mt" files don't include core
# dump stuff (I guess nobody does mainstream-OS-to-mainstream-OS core
# dump analysis or supports core dumping on cross-only systems - but
# what about Cisco?).
#
TDEPFILES= alpha-netapp.o alpha-tdep.o corelow.o core-netapp.o ntap-thread.o
TM_FILE= tm-alpha-netapp.h
