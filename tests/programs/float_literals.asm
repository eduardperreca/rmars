# Signed exponents and value:count repetition in .float and .double.
        .data
exps:   .double 1.5e-3, 2.5E+2, -4e-1, 1e3
fill:   .float 0.5:3, -1.5:2
last:   .float 9.0
hex:    .word 0x1e-3                 # an expression, not an exponent: 27
        .text
        la    $s0, exps
        li    $s1, 4
dbl:    l.d   $f12, 0($s0)
        li    $v0, 3
        syscall
        jal   nl
        addi  $s0, $s0, 8
        addi  $s1, $s1, -1
        bnez  $s1, dbl

        la    $s0, fill
        li    $s1, 6                 # 3 + 2 repeated values, then last
sgl:    l.s   $f12, 0($s0)
        li    $v0, 2
        syscall
        jal   nl
        addi  $s0, $s0, 4
        addi  $s1, $s1, -1
        bnez  $s1, sgl

        lw    $a0, hex
        li    $v0, 1
        syscall
        jal   nl
        li    $v0, 10
        syscall

nl:     li    $a0, '\n'
        li    $v0, 11
        syscall
        jr    $ra
