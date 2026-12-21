// bfi.bf : a Brainf*ck interpreter written in Brainf*ck
// Input: inner program, then a bang char (33), then the inner program's input.
// Outer semantics: 8-bit wrapping cells, EOF reads 0 (the defaults).
{config cells=8 overflow=wrap eof=zero}
//
// Codes: plus=1 minus=2 right=3 left=4 out=5 in=6 open=7 close=8
//
// PARSE phase frame (moves right as codes are stored), x = next code slot:
//   x  f  C  cont        x=char read, f=switch flag, C=code, cont=keep parsing
// Code is stored from cell 6 on.
//
// RUN phase: a 5-cell gap frame travels through the code:
//   [executed codes] x f d r s [pending codes] Z1 Z2 Z3 (m v t)(m v t)...
//   frame 0=x opcode copy, 1=f switch flag/temp, 2=d bracket depth,
//   3=r test result, 4=s sentinel (always 0 while navigating), 5=current instruction
//   Data: triples; m=1 left of inner pointer, m=0 at it; v value; t temp.
//   Z1 is the cell right after the code; first triple starts at Z1+3.

// ================= PARSE =================
>>>>>> >>>+                     // cont=1 at cell 9
{p=9}
[                               // parse loop, at cont
  <<< ,                         // read char into x
  >+<                           // f=1
  [                             // x not 0 (not EOF)
    ----- ----- ----- ----- ----- ----- ---       // x minus 33
    [                           // not bang
      ----- -----               // x minus 43
      [
        -                       // x minus 44
        [
          -                     // x minus 45
          [
            -                   // x minus 46
            [
              ----- ----- ----  // x minus 60
              [
                --              // x minus 62
                [
                  ----- ----- ----- ----- ----- ----  // x minus 91 (29 more)
                  [
                    --          // x minus 93
                    [ [-] >-< ] // anything else: ignore
                    >[- >++++++++< ]<    // close: 8
                  ]
                  >[- >+++++++< ]<       // open: 7
                ]
                >[- >+++< ]<             // right: 3
              ]
              >[- >++++< ]<              // left: 4
            ]
            >[- >+++++< ]<               // out: 5
          ]
          >[- >++< ]<                    // minus: 2
        ]
        >[- >++++++< ]<                  // in: 6
      ]
      >[- >+< ]<                         // plus: 1
    ]
    >[- >>-<< ]<                         // bang: stop parsing
  ]
  >[- >>-<< ]<                           // EOF: stop parsing
  >>                                     // at C
  [ [-<<+>>] >[->+<] ]                   // if C: store code at x and shift frame right by one
  >                                      // at cont
]
// at cont (0) of last parse frame; x = Z1 = cell right after the code
<<<< [<] <<<<                            // to gap frame 0 (cell 1)
{p=1}

// ================= RUN =================
// FETCH: copy current instruction (frame 5) into x (frame 0) using f as temp
>>>>>[-<<<<<+>+>>>>]<<<<[->>>>+<<<<]<
[                                        // main loop, at x = opcode
  >+<                                    // f=1
  -[                                     // not plus
    -[                                   // not minus
      -[                                 // not right
        -[                               // not left
          -[                             // not out
            -[                           // not in
              -[                         // not open
                -                        // must be close
                >[-                      // ===== CLOSE: retreat to matching open
                  >+                     // d=1
                  [{mark Skip}                      // at d
                    <                    // f
                    <<[->>>>>+<<<<<]>>>[-<+>]<<      // RETD: retreat one; ends at new f
                    <                    // x
                    >>>>>[-<<<<<+>+>>>>]<<<<[->>>>+<<<<]<    // FETCH
                    >+<                  // f=1
                    -------
                    [ - [ [-]>-< ] >[- >+< ]< ]   // close: d plus 1
                    >[- >-< ]<           // open: d minus 1
                    >>                   // d
                  ]
                  <                      // f
                ]<
              ]
              >[-                        // ===== OPEN
                >>>>[>]>>>[>>>]          // TODATA: to m of inner pointer
                >[-<+>>+<]<[->+<]        // copy v to t
                >>[                      // at t: if v nonzero
                  [-]
                  <<<<<[<<<]<[<]<<<      // TOGAP: to f
                  >>+                    // r=1
                  >>[>]>>>[>>>]>>        // back to t (now 0)
                ]
                <<<<<[<<<]<[<]<<<        // TOGAP: to f
                >+>[-<->]<<              // d = 1 minus r
                >>>>[-<<<<<+>>>>>]<<<[->+<]   // ADVD: ends at new f
                >                        // d
                [{mark Fwd}                        // skip forward while d
                  <<                     // x
                  >>>>>[-<<<<<+>+>>>>]<<<<[->>>>+<<<<]<    // FETCH
                  >+<
                  -------
                  [ - [ [-]>-< ] >[- >-< ]< ]   // close: d minus 1
                  >[- >+< ]<             // open: d plus 1
                  >                      // f
                  >>>>[-<<<<<+>>>>>]<<<[->+<]   // ADVD
                  >                      // d
                ]
                <                        // f
              ]<
            ]
            >[- >>>>[>]>>>[>>>] >,< <<<[<<<]<[<]<<< >>>>[-<<<<<+>>>>>]<<<[->+<] ]<   // IN
          ]
          >[- >>>>[>]>>>[>>>] >.< <<<[<<<]<[<]<<< >>>>[-<<<<<+>>>>>]<<<[->+<] ]<     // OUT
        ]
        >[- >>>>[>]>>>[>>>] <<<- <<<[<<<]<[<]<<< >>>>[-<<<<<+>>>>>]<<<[->+<] ]<      // LEFT
      ]
      >[- >>>>[>]>>>[>>>] +>>> <<<[<<<]<[<]<<< >>>>[-<<<<<+>>>>>]<<<[->+<] ]<        // RIGHT
    ]
    >[- >>>>[>]>>>[>>>] >-< <<<[<<<]<[<]<<< >>>>[-<<<<<+>>>>>]<<<[->+<] ]<           // MINUS
  ]
  >[- >>>>[>]>>>[>>>] >+< <<<[<<<]<[<]<<< >>>>[-<<<<<+>>>>>]<<<[->+<] ]<             // PLUS
  >>>>>[-<<<<<+>+>>>>]<<<<[->>>>+<<<<]<  // FETCH next
]
