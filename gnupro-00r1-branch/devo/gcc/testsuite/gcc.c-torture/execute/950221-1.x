# This doesn't work on m68k's with -mpcrel.

if { [istarget "m68k-*-*"] && [string match "*mpcrel*" $CFLAGS] } {
	set torture_execute_xfail "m68k-*-*"
}
return 0
