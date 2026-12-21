// sortnums: read decimal integers 0..255 separated by spaces, ending in
// newline or EOF; print them sorted ascending, space separated, plus newline.
// Approach: counting sort with 256 bins.
//
// INPUT PHASE layout
//   0 run   1 n   2 hd(has digit)   3 c   4 x   5 f1   6 f2   7 term   8 stop
//   9 m(multiply temp)   10 sentinel(always 0)   11 unused(0)
//   slot i: h_i = 12+2i (travel/breadcrumb cell)  c_i = 13+2i (count of value i)
//
// Record value n: move n to h_0 then travel right leaving breadcrumbs 1
// until the carried index hits 0; bump the count; scan back to cell 10.

+                                   // run = 1
[ {p=0}                                   // main input loop
  >>>,                              // c = getchar
  >>+<<                             // f1 = 1 (else: EOF)
  [                                 // c != 0
    >>-<<                           // f1 = 0
    ----------                      // c minus 10
    >>>+<<<                         // f2 = 1 (else: newline)
    [                               // not newline
      >>>-<<<                       // f2 = 0
      ----------------------        // c minus 32 total
      >+<                           // x = 1 (else: space)
      [                             // not space: a digit
        >-<                         // x = 0
        ----------------            // c = digit value
        << {p=1}                          // at n
        [->>>>>>>>++++++++++<<<<<<<<]   // m = n*10
        >>>>>>>>[-<<<<<<<<+>>>>>>>>]    // n = m
        <<<<<< {p=3}                          // at c
        [-<<+>>]                    // n add c
        <[-]+>                      // hd = 1
      ]
      >[- >>>+<<< ]<                // space: term plus 1
    ]
    >>>[- >+>+<< ]<<<               // newline: term and stop
  ]
  >>[- >>+>+<<< ] {p=5}                   // EOF: term and stop
  >>[- {p=7}                              // term
    <<<<<[- {p=2}                         // hd
      <[->>>>>>>>>>>+<<<<<<<<<<<]   // move n to h_0
      >>>>>>>>>>>                   {p=12}
      [-[->>+<<]+>>]                // travel to slot n
      >+<                           // count plus 1
      <<[-<<]                       // scan back to the sentinel
      {p=10}
      <<<<<<<< {p=2}                      // back to hd
    ]
    >>>>>                           {p=7}
  ]
  >[- <<<<<<<<->>>>>>>> ] {p=8}           // stop: run = 0
  <<<<<<<<                          {p=0}
]

// MARKER SETUP: put a 1 in h_0 to h_255 so the output loop runs 256 rounds
>>>>>>>>>>>>                        {p=12}
-[-[->>+<<]+>>]+                    // travel 255 slots then mark h_255
<<[<<]                              // back to the sentinel
{p=10}

// OUTPUT PHASE layout (first round; the whole frame moves 2 right each round)
//   2 pz   3 ta   4 tb   5 tc   6 pf(printed any)   7 d2   8 d1   9 d0
//   10 t   11 e   12 h_0(marker)   13 c_0(count)
// v is kept as decimal digits d2 d1 d0

>>                                  {p=12}
[{mark Val}                                   // one round per value v
  -                                 // clear marker
  >                                 // at c_0
  [                                 // each occurrence of v
    -
    <<<<<<<                         // at pf
    [-<<++++[->++++++++<]>.[-]>]+   // space unless first; pf = 1
    >                               // at d2
    [-<<+<+>>>]<<<[->>>+<<<]        // tc = d2 (via tb) ; at tb
    >                               // at tc
    [                               // d2 != 0
      <<++++++[->>>>++++++++<<<<]>>>>.<<<<++++++[->>>>--------<<<<]
      <+                            // pz = 1
      >>>[-]                        // at tc
    ]
    >>>                             // at d1
    [-<<<+<+>>>>]<<<<[->>>>+<<<<]   // tc = d1 (via tb) ; at tb
    <<[->>>+<<<]                    // tc add pz ; at pz
    >>>                             // at tc
    [                               // d1 != 0 or pz
      <<++++++[->>>>>++++++++<<<<<]>>>>>.<<<<<++++++[->>>>>--------<<<<<]
      >>[-]                         // at tc
    ]
    <<                              // at ta
    ++++++[->>>>>>++++++++<<<<<<]>>>>>>.<<<<<<++++++[->>>>>>--------<<<<<<]
    >>>>>>>>>>                      // at c_0
  ]
  // increment v
  <<<<                              // at d0
  ---------[->+<]                   // t = d0 plus 1 minus 10
  >>+<                              // e = 1 ; at t
  [[-<+>]<++++++++++>>-<]           // t != 0: restore d0 ; e = 0
  >                                 // at e
  [-                                // d0 wrapped to 0: carry into d1
    <<<---------[->>+<<]            // t = d1 plus 1 minus 10
    >>>+<                           // e = 1 ; at t
    [[-<<+>>]<<++++++++++>>>-<]     // t != 0: restore d1 ; e = 0
    >[-<<<<+>>>>]                   // d1 wrapped: d2 plus 1
  ]
  // shift the frame 2 cells right
  <<                                // at d0
  [->>+<<]<[->>+<<]<[->>+<<]<[->>+<<]   // d0 d1 d2 pf ; at pf
  >>>>>>>>                          // next marker
]
++++++++++.                         // newline
