# CYGNUS LOCAL entire file

if {[istarget "d30v-*-*"]} {

   # On the d30v there is a conflict between the variable name 'sp'
   # and the register name 'sp'.  Specifying -C to the assembler
   # disables any warnings about this coflict

    set torture_eval_before_compile {
      set additional_flags "-Wa,-C"
    }
}

return 0
