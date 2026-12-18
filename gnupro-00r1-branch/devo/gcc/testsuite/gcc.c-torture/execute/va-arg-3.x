# CYGNUS LOCAL nickc/d30v

if {[istarget "d30v-*-*"]} {

   # On the d30v there is a conflict between the function name 'f0'
   # and the register name 'f0'.  Specifying -C to the assembler
   # disables any warnings about this coflict

    set torture_eval_before_compile {
      set additional_flags "-Wa,-C"
    }
}
# END CYGNUS LOCAL
# This doesn't work on mn10200
  
if { [istarget "mn10200*-*-*"] } {
	set torture_execute_xfail "mn10200*-*-*"
}

if { [istarget "h8300*-*-*"] } {
	set torture_execute_xfail "h8300*-*-*"
}

return 0
