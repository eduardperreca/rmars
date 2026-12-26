# .eqv values can use other .eqv names, whichever of the two is defined first.
        .eqv  ROWS 3
        .eqv  LAST ROWS-1
        .eqv  ARG REG
        .eqv  REG $a0
        .text
        li    ARG, LAST              # 2
        li    $v0, 1
        syscall
        li    $v0, 10
        syscall
