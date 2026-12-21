// bigadd.bf: big decimal addition  "A B\n" -> "A+B\n"
//
// Tape: records of 9 cells. Record i (i >= -1) starts at cell 9 + 9i.
//   off 0 f   in-use marker (record -1 f = cell 0 = sentinel 0)
//   off 1 v   digit sum (+ carry in)
//   off 2 c   divmod scratch (copy of v)
//   off 3 d   divisor 10 / scratch
//   off 4 r   result digit
//   off 5 q   carry out / scratch
//   off 6 z   must stay 0 (divmod)
//   off 7 a   digit of A plus 1 (0 = absent)
//   off 8 b   digit of B plus 1 (0 = absent)
// Record 0 = ones digit. Record -1 (cells 0..8) is the work area:
//   cell 1 = loop flag   cell 2 = input char
// Digits are inserted at record 0 and older digits shift one record right.

// ===== read A (until space) =====
>+                                  // cell 1 = 1
[                                   // read A loop
  -                                 // flag = 0
  >,                                // cell 2 = char
  [                                 // not EOF
    --------------------------------  // minus 32: zero if space
    [                                 // not a space: digit
      ----------------                // minus 16: digit 0..9
      <+>                             // flag = 1
      >>>>>>>>>>>>>>                  // to a0 (cell 16)
      {p=16}
      [>>>>>>>>>]                     // scan to first empty a slot
      <<<<<<<<<                       // last digit of A
      [[->>>>>>>>>+<<<<<<<<<]<<<<<<<<<] // shift every digit one record right
      {p=7}
      <<<<<                           // back to char (cell 2)
      [->>>>>>>>>>>>>>+<<<<<<<<<<<<<<] // move digit to a0
      >>>>>>>>>>>>>>+<<<<<<<<<<<<<<   // a0 = digit plus 1
    ]
    ]                                 // end not EOF
  <                                 // cell 1
]
{p=1}

// ===== read B (until newline or EOF) =====
+
[
  -
  >,                                // cell 2 = char
  [                                 // not EOF
    ----------                      // minus 10: zero if newline
    [                               // digit
      --------------------------------------  // minus 38: digit 0..9
      <+>
      >>>>>>>>>>>>>>>               // to b0 (cell 17)
      {p=17}
      [>>>>>>>>>]
      <<<<<<<<<
      [[->>>>>>>>>+<<<<<<<<<]<<<<<<<<<]
      {p=8}
      <<<<<<                        // char (cell 2)
      [->>>>>>>>>>>>>>>+<<<<<<<<<<<<<<<] // move digit to b0
      >>>>>>>>>>>>>>>+<<<<<<<<<<<<<<<    // b0 = digit plus 1
    ]
  ]
  <
]
{p=1}

// ===== add =====
>>>>>>>>>>>>>>>                     // a0 (cell 16)
{p=16}
[-[-<<<<<<+>>>>>>]<<<<<<<+>>>>>>>]  // a into v (minus 1) and f plus 1
>[-[-<<<<<<<+>>>>>>>]<<<<<<<<+>>>>>>>>] // b into v and f
<<<<<<<<                            // f0 (cell 9)
{p=9}
[                                   // add loop: record in use
  [-]+                              // f = 1
  >>>++++++++++<<                   // d = 10; at v
  [->+>-[>+>>]>[+[-<+>]>+>>]<<<<<<] // divmod: c=v d=10 minus r  r  q
  >[-]>[-]                          // clear c d
  >>                                // q
  [->>>>+>+<<<<<]                   // carry into next f and next v
  >>>>>>>>>>>                       // next a
  [-[-<<<<<<+>>>>>>]<<<<<<<+>>>>>>>]
  >[-[-<<<<<<<+>>>>>>>]<<<<<<<<+>>>>>>>>]
  <<<<<<<<                          // next f
]

// ===== skip leading zeros =====
// skip flag s (off 6) = 1 when r is 0 and a lower record exists (previous f nonzero)
<<<<<<<<<<<<<<<<<<                  // f of the record below the top one (next-free f minus 18)
[->>>>>>>>>>>>>>+>+<<<<<<<<<<<<<<<] // copy into off 5 and off 6
>>>>>>>>>>>>>>                      // off 5
[-<<<<<<<<<<<<<<+>>>>>>>>>>>>>>]    // restore previous f
<                                   // off 4 r
[-<+<+>>]<<[->>+<<]>                // r copied into off 3; at off 3
[[-]>>>[-]<<<]                      // r nonzero: s = 0
>>>                                 // off 6
[{mark Rec}                                   // skip this record
  [-]
  <<<<<<<<<                         // off 6 of previous record
  <<<<<<<<<<<<<<<
  [->>>>>>>>>>>>>>+>+<<<<<<<<<<<<<<<]
  >>>>>>>>>>>>>>
  [-<<<<<<<<<<<<<<+>>>>>>>>>>>>>>]
  <
  [-<+<+>>]<<[->>+<<]>
  [[-]>>>[-]<<<]
  >>>
]
<<<<<<                              // f of first record to print

// ===== print =====
[{mark Out}                                   // print loop
  >>>>>++++++[<++++++++>-]<.        // r plus 48 and print
  <<<<<<<<<<<<<                     // previous f
]
{p=0}
>++++++++++.                        // newline
