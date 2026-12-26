# Data values can go on over several lines, with or without a trailing comma, as in MARS.
        .data
matrix: .word 1, 2, 3,
              4, 5, 6
        7:2                          # no comma before; repeat counts work too
row:    -8                           # a label on a continuation line
bytes:  .byte 'a', 'b'
        'c', 0
        .text
        la    $s0, matrix
        li    $s1, 9
loop:   lw    $a0, 0($s0)
        li    $v0, 1
        syscall
        li    $a0, ' '
        li    $v0, 11
        syscall
        addi  $s0, $s0, 4
        addi  $s1, $s1, -1
        bnez  $s1, loop
        la    $a0, bytes
        li    $v0, 4
        syscall
        li    $v0, 10
        syscall
