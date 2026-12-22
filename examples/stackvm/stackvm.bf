// stackvm: an interpreter for a tiny stack language with 16-bit values
//
// Input: the program, then a bang character (33), then the program's own input.
// The language (one character per instruction; anything else is ignored and ends a number):
//   0 to 9      decimal literal; consecutive digits form one number (mod 65536)
//   + - *       add, subtract, multiply (mod 65536)
//   / %         unsigned divide and modulo; dividing by 0 gives 0 for both
//   d s x o     dup, swap, drop, over
//   .           pop and print in decimal (digits only)
//   e           pop and print the low 8 bits as a byte
//   ,           push one input byte (0 at EOF)
//   = <         pop b, pop a, push (a = b) or (a < b) as 1 or 0
//   [ ... ]     at [ pop; if zero jump past the matching ]; ] jumps back to the matching [
//   a to z      push variable; but d e o s x are the commands above, so only
//               the other 21 letters can be read back
//   >a to >z    pop into variable a to z (the letter must follow the > directly)
// Popping an empty stack and unmatched brackets are undefined.
//
// ==== Tape layout ====
// Cells 0..26 start as the gap frame G; the code is stored from cell 27 on, then come
// Z (the first cell after the code, always 0), and from Z+7 on 7-cell records:
// 26 variable records (a to z) and then the stack, one record per value, growing right.
//
// Gap frame (zipper as in examples/bfi): executed code is left of G, pending code right
// of it. G+27 (cur) is the current instruction. Advancing moves cur to G+0 and the
// frame one cell right; retreating does the opposite. Frame cells:
//   0 hole (receives code on advance)  1 opd  2 ops (previous instruction was a digit
//   or a >, copied from pd ps at the start)  3 dg (digit)  4 lt (letter)
//   5..16 action flags: mulf addf subf divf swapf dropf zf dupf overf pdf pbf rdf
//   17 nadv (do not advance: after ])  18 pd  19 ps (kept across instructions)
//   20 d (bracket depth)  21 t (temp; result of the [ test)  22 dv (digit value)
//   23 lv (letter index)  24 x (opcode copy)  25 f (switch else flag)  26 s (always 0)
//
// Record (stride 7): M marker (1 = in use)  H high byte  a b (scratch)  L low byte
// c e (scratch). The scratch cells and every cell right of the stack top are 0
// between instructions. A record's H and L each have two zero cells after them, which
// the O(1) zero test  >+<[>-]>[- body >]<<  needs.
//
// Travel: GO (from s) scans >[>] over the pending code to Z, steps to the first
// variable record and scans [>>>>>>>] over the markers to the first free record, then
// steps back to the top T. BACK (from any in-use marker) scans [<<<<<<<] back to Z and
// <[<] over the pending code to s. Nothing is carried along; a value goes from the code
// side to the data side only as a count of round trips (the digit value: INC d times;
// the variable index: posted to the mailbox V0.a k times).
//
// Data actions (all start at T, the top's marker):
//   PUSH0 PUSH10 INC MUL(a*b) ADD SUBB(a b -> a-b borrow) DIVMOD(a b -> a/b a%b)
//   SWAP DROP ISZERO DUP OVER PDEC PBYTE READ POPTEST LOADVAR STOREVAR
// Instructions are sequences of them: - is SUBB DROP; < is SUBB SWAP DROP;
// = is SUBB DROP ISZERO; / is DIVMOD DROP; % is DIVMOD SWAP DROP;
// a digit is PUSH0 (new number) or PUSH10 MUL (continued number), then INC d times.

{config cells=8 eof=zero}
{layout G: hole=0 opd=1 ops=2 dg=3 lt=4 mulf=5 addf=6 subf=7 divf=8 swapf=9 dropf=10 zf=11 dupf=12 overf=13 pdf=14 pbf=15 rdf=16 nadv=17 pd=18 ps=19 d=20 t=21 dv=22 lv=23 x=24 f=25 s=26 cur=27}
{layout T: sM=-7 sH=-6 sa=-5 sb=-4 sL=-3 sc=-2 se=-1 tM=0 tH=1 ta=2 tb=3 tL=4 tc=5 te=6 fM=7 fH=8 fa=9 fb=10 fL=11 fc=12 fe=13 gH=15 gL=18 hH=22 hL=25}
{layout K: kM=0 kH=1 ka=2 kb=3 kL=4 kc=5 ke=6}

// ==== read the program into cells 27 and up ====
>>>>>>>>>>>>>>>>>>>>>>>>>>>>+               // cont flag at cell 28; the slot left of it is 27
{p=28}
[                                           // one program char per iteration
  {mark Q}
  -<,[->>+<<]>>                             // cont = 0; read c into the slot; move it to Q+1
  [                                         // c is not 0 (not EOF)
    ---------------------------------       // minus 33
    [+++++++++++++++++++++++++++++++++[-<<+>>]<+>]     // not a bang: c back in the slot; cont = 1
  ]
  <[->+<]>                                  // cont moves one cell right
  {p=Q+1}
]
{mark Z=p-2}{@Z=0 @Z+1=0}                   // Z: first cell after the code

// ==== mark the 26 variable records ====
>>>>>>>++++++++++++++++++++++++++           // counter 26 in V0.a (Z+9)
[                                           // one record per iteration
  {mark W}
  -<<+>>[->>>>>>>+<<<<<<<]>>>>>>>           // M = 1; the counter moves to the next record
  {p=W+7}
]
{p=Z+191}
<<<<<<<<<[<<<<<<<]                          // back over the markers to Z
{p=Z}
<[<]                                        // over the code to the frame's s
{p=26}

// ==== main loop: one instruction per iteration ====
>[-<<<+>>+>]<[->+<]<<                   // FETCH: x = cur (s as temp)
[
  {mark G=p-24}
  {f=0 d=0 t=0 dv=0 lv=0 opd=0 ops=0 nadv=0 @G+3:G+16=0 s=0}
  <<<<<<[-<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>]>[-<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>]>>>>>  // opd = pd; ops = ps
  >+<                                       // f = 1
  {p=G+24 f=1}

  // ---- the switch: subtract the opcode down level by level ----
  -------------------------------------[    // not %
  -----[                                    // not *
  -[                                        // not plus
  -[                                        // not comma
  -[                                        // not minus
  -[                                        // not dot
  -[                                        // not /
  -[                                        // not 0
  <<+>>-[                                   // not 1 (dv counts the digit levels)
  <<+>>-[                                   // not 2
  <<+>>-[                                   // not 3
  <<+>>-[                                   // not 4
  <<+>>-[                                   // not 5
  <<+>>-[                                   // not 6
  <<+>>-[                                   // not 7
  <<+>>-[                                   // not 8
  <<+>>-[                                   // not 9
  <<--------->>---[                         // dv = 0 again; not less
  -[                                        // not equals
  -[                                        // not greater
  -----------------------------[            // not open
  --[                                       // not close
  ----[                                     // not a
  <+>-[ <+>-[ <+>-[ <+>-[ <+>-[             // not b c d e f (lv counts the letter levels)
  <+>-[ <+>-[ <+>-[ <+>-[ <+>-[             // not g h i j k
  <+>-[ <+>-[ <+>-[ <+>-[ <+>-[             // not l m n o p
  <+>-[ <+>-[ <+>-[ <+>-[ <+>-[             // not q r s t u
  <+>-[ <+>-[ <+>-[ <+>-[ <+>-[             // not v w x y z
  {lv=25}
  <------------------------->[-]>-<         // anything else: lv = 0; x = 0; f = 0
  ]>[-<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // z: letter
  ]>[-<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // y
  ]>[-<<<<<<<<<<<<<<<+<<<<<<<<[->>>>>>>>-<<<<<<+>>>>>>>>>>>>>>>>>+<<<<<<<<<<<<<<<<<<<]>>>>>>>>>>>>>>>>>>>[-<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>]>>>>{p=G+25}]<   // x: drop or store
  ]>[-<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // w
  ]>[-<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // v
  ]>[-<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // u
  ]>[-<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // t
  ]>[-<<<<<<<<<<<<<<<<+<<<<<<<[->>>>>>>-<<<<<+>>>>>>>>>>>>>>>>>+<<<<<<<<<<<<<<<<<<<]>>>>>>>>>>>>>>>>>>>[-<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>]>>>>{p=G+25}]<   // s: swap or store
  ]>[-<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // r
  ]>[-<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // q
  ]>[-<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // p
  ]>[-<<<<<<<<<<<<+<<<<<<<<<<<[->>>>>>>>>>>-<<<<<<<<<+>>>>>>>>>>>>>>>>>+<<<<<<<<<<<<<<<<<<<]>>>>>>>>>>>>>>>>>>>[-<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>]>>>>{p=G+25}]<   // o: over or store
  ]>[-<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // n
  ]>[-<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // m
  ]>[-<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // l
  ]>[-<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // k
  ]>[-<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // j
  ]>[-<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // i
  ]>[-<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // h
  ]>[-<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // g
  ]>[-<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // f
  ]>[-<<<<<<<<<<+<<<<<<<<<<<<<[->>>>>>>>>>>>>-<<<<<<<<<<<+>>>>>>>>>>>>>>>>>+<<<<<<<<<<<<<<<<<<<]>>>>>>>>>>>>>>>>>>>[-<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>]>>>>{p=G+25}]<   // e: print byte or store
  ]>[-<<<<<<<<<<<<<+<<<<<<<<<<[->>>>>>>>>>-<<<<<<<<+>>>>>>>>>>>>>>>>>+<<<<<<<<<<<<<<<<<<<]>>>>>>>>>>>>>>>>>>>[-<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>]>>>>{p=G+25}]<   // d: dup or store
  ]>[-<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // c
  ]>[-<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // b
  ]>[-<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // a
  ]>[-                                      // CLOSE: retreat to the matching open
    <<<<<<<<<<<<<<<<<<<<<<<<[-]>[-]         // clear opd and ops
    >>>>>>>>>>>>>>>>>>+                     // d = 1
    [                                       // one cell back per iteration
      {mark J=p-20}
      <<<<<<<<<<<<<<<<<<<<<[->>>>>>>>>>>>>>>>>>>>>>>>>>>+<<<<<<<<<<<<<<<<<<<<<<<<<<<]   // RETREAT: code at J-1 to J+26
      >>>>>>>>>>>>>>>>>>>>>[-<+>]<          // d one cell left; at the new d
      >>>>>>>[-<<<+>>+>]<[->+<]<<           // FETCH
      >+<-------------------------------------------------------------------------------------------  // f = 1; x minus 91
      [--[[-]>-<]>[-<<<<<+>>>>>]<]>[-<<<<<->>>>>]<    // close: d plus 1; open: d minus 1
      <<<<
      {p=J+19}
    ]
    <<<+>>>                                 // nadv = 1
    >>>>>
    {mark G=p-25}
  ]<
  ]>[-                                      // OPEN: pop; if zero skip past the matching close
    <<<<<<<<<<<<<<<<<<<<<<<<[-]>[-]         // clear opd and ops
    >>>>>>>>>>>>>>>>>>>>>>>>                // at s
    >[>]>>>>>>>[>>>>>>>]<<<<<<<{mark T}     // GO
    // POPTEST: ta = number of nonzero bytes; pop; if ta then set t on the code side
    >[[-]>+<]>>>[[-]<<+>>]<<<<-
    >>
    [[-]<<<<<<<<<
      [<<<<<<<]<[<]{p=G+26}                 // BACK after POPTEST-set-t
      <<<<<+>>>>>                           // t = 1
      >[>]>>>>>>>[>>>>>>>]<<<<<<<{p=T-7}    // GO
      >>>>>>>>>
    ]
    <<<<<<<<<
    [<<<<<<<]<[<]{p=G+26}                   // BACK after POPTEST
    <<<<<<+>[-<->]<                         // d = 1 minus t
    [                                       // one cell forward per iteration
      {mark J=p-20}
      >>>>>>>[-<<<<<<<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>>>>>>>]   // ADVANCE: code at J+27 to J+0
      <<<<<<<[->+<]>                        // d one cell right; at the new d
      >>>>>>>[-<<<+>>+>]<[->+<]<<           // FETCH
      >+<-------------------------------------------------------------------------------------------  // f = 1; x minus 91
      [--[[-]>-<]>[-<<<<<->>>>>]<]>[-<<<<<+>>>>>]<    // close: d minus 1; open: d plus 1
      <<<<
      {p=J+21}
    ]
    >>>>>
    {mark G=p-25}
  ]<
  ]>[-<<<<<<+>>>>>>{p=G+25}]<               // greater: ps = 1
  ]>[-<<<<<<<<<<<<<<<<<<+>>>+>+>>>>>>>>>>>>>>{p=G+25}]<      // equals: SUBB DROP ISZERO
  ]>[-<<<<<<<<<<<<<<<<<<+>>+>+>>>>>>>>>>>>>>>{p=G+25}]<      // less: SUBB SWAP DROP
  ]>[-<<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // 9: digit
  ]>[-<<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // 8
  ]>[-<<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // 7
  ]>[-<<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // 6
  ]>[-<<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // 5
  ]>[-<<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // 4
  ]>[-<<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // 3
  ]>[-<<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // 2
  ]>[-<<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // 1
  ]>[-<<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // 0
  ]>[-<<<<<<<<<<<<<<<<<+>>+>>>>>>>>>>>>>>>{p=G+25}]<         // slash: DIVMOD DROP
  ]>[-<<<<<<<<<<<+>>>>>>>>>>>{p=G+25}]<                      // dot: PDEC
  ]>[-<<<<<<<<<<<<<<<<<<+>>>+>>>>>>>>>>>>>>>{p=G+25}]<       // minus: SUBB DROP
  ]>[-<<<<<<<<<+>>>>>>>>>{p=G+25}]<                          // comma: READ
  ]>[-<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>{p=G+25}]<      // plus: ADD
  ]>[-<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>{p=G+25}]<     // star: MUL
  ]>[-<<<<<<<<<<<<<<<<<+>+>+>>>>>>>>>>>>>>>{p=G+25}]<        // percent: DIVMOD SWAP DROP

  {mark G=p-24}{x=0 f=0 d=0 t=0}

  // ---- D1: a digit starts a number (PUSH0) or continues one (PUSH10 then MUL) ----
  <<<<<<<<<<<<<<<<<<<<<                     // at dg
  [-
    >>>>>>>>>>>>>>>+<<<<<<<<<<<<<<<         // pd = 1
    >>>>>>>>>>>>>>>>>>+                     // t = 1
    <<<<<<<<<<<<<<<<<<<<                    // at opd
    [-
      >>>>>>>>>>>>>>>>>>>>-                 // t = 0
      <<<<<<<<<<<<<<<<+                     // mulf = 1
      >>>>>>>>>>>>>>>>>>>>>                 // at s
      >[>]>>>>>>>[>>>>>>>]<<<<<<<{mark T}   // GO
      >>>>>>>+>>>>++++++++++<<<<            // PUSH10
      [<<<<<<<]<[<]{p=G+26}                 // BACK after PUSH10
      <<<<<<<<<<<<<<<<<<<<<<<<<             // at opd
    ]
    >>>>>>>>>>>>>>>>>>>>                    // at t
    [->>>>>
      >[>]>>>>>>>[>>>>>>>]<<<<<<<{mark T}   // GO
      >>>>>>>+                              // PUSH0
      [<<<<<<<]<[<]{p=G+26}                 // BACK after PUSH0
    <<<<<]
    <<<<<<<<<<<<<<<<<<                      // at dg
  ]
  {p=G+3}

  // ---- MUL: second = second times top; pop ----
  >>[->>>>>>>>>>>>>>>>>>>>>
    >[>]>>>>>>>[>>>>>>>]<<<<<<<{mark T}     // GO
    <<<<<<[->>>>>>>>>>>>>>+<<<<<<<<<<<<<<]  // sH to fH
    >>>[->>>>>>>>>>>>>>+<<<<<<<<<<<<<<]     // sL to fL
    >>>>>>>>>>>                             // at fH
    [-<<<<[-<<<<<<<<<<+>>>>>>>>>>>+<]>[-<+>]>>>]               // sH += aH times bL
    <<<<<<<                                 // at tH
    [->>>>>>>>>>[-<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>+<]>[-<+>]<<<<<<<<<<<]   // sH += bH times aL
    >>>>>>>>>>                              // at fL
    [-<<<<<<<                               // aL times; at tL
      [->+<<<<<<<<+>+<[>-]>[{p=T-2}-<<<<+>>>>>]<<{p=T-3}>>>>>>>]   // bL times: sL += 1 with carry; tc counts
      >[-<+>]>>>>>>                         // bL back from tc; at fL
    ]
    <<<<<<<[-]<<<<-<<<<<<<                  // clear bL; pop; at the new top
    [<<<<<<<]<[<]{p=G+26}                   // BACK after MUL
  <<<<<<<<<<<<<<<<<<<<<]

  // ---- D2: INC the top dv times ----
  >>>>>>>>>>>>>>>>>[->>>>
    >[>]>>>>>>>[>>>>>>>]<<<<<<<{mark T}     // GO
    >>>>+>+<[>-]>[{p=T+5}-<<<<+>>>>>]<<{p=T+4}<<<<     // INC
    [<<<<<<<]<[<]{p=G+26}                   // BACK after INC
  <<<<]

  // ---- ADD: second += top; pop ----
  <<<<<<<<<<<<<<<<[->>>>>>>>>>>>>>>>>>>>
    >[>]>>>>>>>[>>>>>>>]<<<<<<<{mark T}     // GO
    >[-<<<<<<<+>>>>>>>]                     // sH += tH
    >>>[-<<<<<<<+>+<[>-]>[{p=T-2}-<<<<+>>>>>]<<{p=T-3}>>>>>>>]    // tL times: sL += 1 with carry
    <<<<-<<<<<<<                            // pop; at the new top
    [<<<<<<<]<[<]{p=G+26}                   // BACK after ADD
  <<<<<<<<<<<<<<<<<<<<]

  // ---- SUBB: (a b) to (a minus b, borrow) ----
  >[->>>>>>>>>>>>>>>>>>>
    >[>]>>>>>>>[>>>>>>>]<<<<<<<{mark T}     // GO
    >>>>                                    // SUBB starts at tL
    [-<<<<<<<                               // each unit of tL; at sL
      >+<[>-]>[{p=T-2}-                     // sL = 0: borrow from sH
        <<<<>+<[>-]>[{p=T-5}->>>>>>>>+<<<<<<<<>]<<{p=T-6}      // sH = 0: tb += 1
        ->>>>                               // sH minus 1
      >]<<{p=T-3}
      ->>>>>>>                              // sL minus 1; at tL
    ]
    <<<                                     // at tH
    [-<<<<<<<                               // each unit of tH; at sH
      >+<[>-]>[{p=T-5}->>>>>>>>+<<<<<<<<>]<<{p=T-6}            // sH = 0: tb += 1
      ->>>>>>>                              // sH minus 1; at tH
    ]
    >>[->+<]<<<                             // tL = borrow; at tM
    {tH=0 tL<=1 @T+2:T+3=0}
    [<<<<<<<]<[<]{p=G+26}                   // BACK after SUBB
  <<<<<<<<<<<<<<<<<<<]

  // ---- DIVMOD: (a b) to (a/b, a%b); b = 0 gives (0, 0) ----
  // d (in record F) counts down from b, e (in F2) counts up; when d reaches 0 the
  // count moves back from e to d and q (in F3) goes up. a counts down to 0.
  >[->>>>>>>>>>>>>>>>>>
    >[>]>>>>>>>[>>>>>>>]<<<<<<<{mark T}     // GO
    >[->>>>>>>+<<<<<<+<]                    // tH to fH and ta
    >[[-]>[-]+<]                            // tb = 1 if it was nonzero
    >>[->>>>>>>+<<<<<<+<]                   // tL to fL and tc
    >[[-]<<[-]+>>]                          // tb = 1 if it was nonzero
    <<>+<[->-<]>                            // tL = 1 minus tb; at tL
    [-<<<<<<<[-]<<<[-]>>>>>>>>>>]           // b = 0: a = 0
    <<<                                     // at tH: the loop flag w = (a != 0)
    {@T+2:T+6=0}
    +<<<<>+<[>-]>[{p=T-2}-<<<<>+<[>-]>[{p=T-5}->>>>>>-<<<<<<>]<<{p=T-6}>>>>>]<<{p=T-3}>>>>
    [                                       // one unit of a per iteration
      -<<<<                                 // at sL
      >+<[>-]>[{p=T-2}-<<<<->>>>>]<<{p=T-3}-                  // a minus 1
      >>>>>>>>>>>>>>                        // at fL
      >+<[>-]>[{p=T+12}-<<<<->>>>>]<<{p=T+11}-                // d minus 1
      >>>>>>>                               // at gL
      +>+<[>-]>[{p=T+19}-<<<<+>>>>>]<<{p=T+18}                // e plus 1
      <<<<<<<                               // at fL: is d zero
      >+<[>-]>[{p=T+12}-<<<<
        >+<[>-]>[{p=T+9}-
          >>>>>>[-<<<<<<<+>>>>>>>]          // d = e (high)
          >>>[-<<<<<<<+>>>>>>>]             // d = e (low)
          >>>>>>>+>+<[>-]>[{p=T+26}-<<<<+>>>>>]<<{p=T+25}     // q plus 1
          <<<<<<<<<<<<<<<<
        >]<<{p=T+8}
      >>>>>]<<{p=T+11}
      <<<<<<<<<<                            // at tH
      +<<<<>+<[>-]>[{p=T-2}-<<<<>+<[>-]>[{p=T-5}->>>>>>-<<<<<<>]<<{p=T-6}>>>>>]<<{p=T-3}>>>>
    ]
    >>>>>>>>>>>>>>>>>>>>>[-<<<<<<<<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>>>>>>>>]   // q to second (high)
    >>>[-<<<<<<<<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>>>>>>>>]                    // q to second (low)
    <<<<<<<<<<[-<<<<<<<<<<<<<<+>>>>>>>>>>>>>>]                                         // e to top (high)
    >>>[-<<<<<<<<<<<<<<+>>>>>>>>>>>>>>]                                                // e to top (low)
    <<<<<<<<<<[-]>>>[-]                     // clear d
    <<<<<<<<<<<                             // at tM
    {@T+7:T+27=0}
    [<<<<<<<]<[<]{p=G+26}                   // BACK after DIVMOD
  <<<<<<<<<<<<<<<<<<]

  // ---- SWAP ----
  >[->>>>>>>>>>>>>>>>>
    >[>]>>>>>>>[>>>>>>>]<<<<<<<{mark T}     // GO
    >[->+<]<<<<<<<[->>>>>>>+<<<<<<<]>>>>>>>>[-<<<<<<<<+>>>>>>>>]
    >>[->+<]<<<<<<<[->>>>>>>+<<<<<<<]>>>>>>>>[-<<<<<<<<+>>>>>>>>]
    <<<<<
    [<<<<<<<]<[<]{p=G+26}                   // BACK after SWAP
  <<<<<<<<<<<<<<<<<]

  // ---- DROP ----
  >[->>>>>>>>>>>>>>>>
    >[>]>>>>>>>[>>>>>>>]<<<<<<<{mark T}     // GO
    >[-]>>>[-]<<<<-<<<<<<<
    [<<<<<<<]<[<]{p=G+26}                   // BACK after DROP
  <<<<<<<<<<<<<<<<]

  // ---- ISZERO: top = 1 if top is 0 else 0 ----
  >[->>>>>>>>>>>>>>>
    >[>]>>>>>>>[>>>>>>>]<<<<<<<{mark T}     // GO
    >>+<[[-]>[-]<]>>>[[-]<<[-]>>]<<[->>+<<]<<
    [<<<<<<<]<[<]{p=G+26}                   // BACK after ISZERO
  <<<<<<<<<<<<<<<]

  // ---- DUP ----
  >[->>>>>>>>>>>>>>
    >[>]>>>>>>>[>>>>>>>]<<<<<<<{mark T}     // GO
    >[->>>>>>>+<<<<<<+<]>[-<+>]>>[->>>>>>>+<<<<<<+<]>[-<+>]>>+
    [<<<<<<<]<[<]{p=G+26}                   // BACK after DUP
  <<<<<<<<<<<<<<]

  // ---- OVER ----
  >[->>>>>>>>>>>>>
    >[>]>>>>>>>[>>>>>>>]<<<<<<<{mark T}     // GO
    <<<<<<[->>>>>>>>>>>>>>+<<<<<<+<<<<<<<<]>>>>>>>>[-<<<<<<<<+>>>>>>>>]
    <<<<<[->>>>>>>>>>>>>>+<<<<<<+<<<<<<<<]>>>>>>>>[-<<<<<<<<+>>>>>>>>]>>+
    [<<<<<<<]<[<]{p=G+26}                   // BACK after OVER
  <<<<<<<<<<<<<]

  // ---- PDEC: pop and print in decimal ----
  // A 5-digit decimal counter D0..D4 (at T+8 T+11 T+15 T+18 T+22) gets L plus 256 H.
  // fl (tM) runs H+1 rounds; each round flushes c0 c1 c2 (tL tc te) into digits 0 1 2
  // and then adds 256 = 6 + 5*10 + 2*100 to them (the last round's addition is thrown
  // away). n (tH) counts the rounds down.
  >[->>>>>>>>>>>>
    >[>]>>>>>>>[>>>>>>>]<<<<<<<{mark T}     // GO
    [-                                      // one round; tM is the round flag fl
      >>>>[->>>>                            // c0 times: D0 plus 1 with carries
        --------->+<[>-]>[{p=T+9}-<---------->>>
          --------->+<[>-]>[{p=T+12}-<---------->>>>
            --------->+<[>-]>[{p=T+16}-<---------->>>
              --------->+<[>-]>[{p=T+19}-<---------->>>>+<<<>]<<{p=T+18}++++++++++
            <<>]<<{p=T+15}++++++++++
          <<<>]<<{p=T+11}++++++++++
        <<>]<<{p=T+8}++++++++++
      <<<<]
      >[->>>>>>                             // c1 times: D1 plus 1
          --------->+<[>-]>[{p=T+12}-<---------->>>>
            --------->+<[>-]>[{p=T+16}-<---------->>>
              --------->+<[>-]>[{p=T+19}-<---------->>>>+<<<>]<<{p=T+18}++++++++++
            <<>]<<{p=T+15}++++++++++
          <<<>]<<{p=T+11}++++++++++
      <<<<<<]
      >[->>>>>>>>>                          // c2 times: D2 plus 1
            --------->+<[>-]>[{p=T+16}-<---------->>>
              --------->+<[>-]>[{p=T+19}-<---------->>>>+<<<>]<<{p=T+18}++++++++++
            <<>]<<{p=T+15}++++++++++
      <<<<<<<<<]
      <<++++++>+++++>++                     // c0 += 6; c1 += 5; c2 += 2; at te
      <<<<<<+>                              // fl = 1; at n
      >+<[>-]>[{p=T+2}-<<->+>>]<<{p=T+1}-   // n = 0: fl = 0 (n stays 0); else n minus 1
      <
    ]
    >>>>[-]>[-]>[-]<<<<<                    // clear c0 c1 c2; at st (tH)
    {@T+1:T+6=0 @T+8<10 @T+11<10 @T+15<10 @T+18<10 @T+22<7}
    // print D4 D3 D2 D1 once a nonzero digit was seen (st), then always D0
    >>>>>>>>>>>>>>>>>>>>>[-<<<<<<<<<<<<<<<<<<<<+>+>>>>>>>>>>>>>>>>>>>]<<<<<<<<<<<<<<<<<<<[->>>>>>>>>>>>>>>>>>>+<<<<<<<<<<<<<<<<<<<]
    <<[->+>+<<]>>[-<<+>>]<
    [[-]>++++++[->>>>>>>>>>>>>>>>>>>++++++++<<<<<<<<<<<<<<<<<<<]>>>>>>>>>>>>>>>>>>>.[-]<<<<<<<<<<<<<<<<<<<<<[-]+>]<
    {p=T+1}
    >>>>>>>>>>>>>>>>>[-<<<<<<<<<<<<<<<<+>+>>>>>>>>>>>>>>>]<<<<<<<<<<<<<<<[->>>>>>>>>>>>>>>+<<<<<<<<<<<<<<<]
    <<[->+>+<<]>>[-<<+>>]<
    [[-]>++++++[->>>>>>>>>>>>>>>++++++++<<<<<<<<<<<<<<<]>>>>>>>>>>>>>>>.[-]<<<<<<<<<<<<<<<<<[-]+>]<
    {p=T+1}
    >>>>>>>>>>>>>>[-<<<<<<<<<<<<<+>+>>>>>>>>>>>>]<<<<<<<<<<<<[->>>>>>>>>>>>+<<<<<<<<<<<<]
    <<[->+>+<<]>>[-<<+>>]<
    [[-]>++++++[->>>>>>>>>>>>++++++++<<<<<<<<<<<<]>>>>>>>>>>>>.[-]<<<<<<<<<<<<<<[-]+>]<
    {p=T+1}
    >>>>>>>>>>[-<<<<<<<<<+>+>>>>>>>>]<<<<<<<<[->>>>>>>>+<<<<<<<<]
    <<[->+>+<<]>>[-<<+>>]<
    [[-]>++++++[->>>>>>>>++++++++<<<<<<<<]>>>>>>>>.[-]<<<<<<<<<<[-]+>]<
    {p=T+1}
    >>++++++[->>>>>++++++++<<<<<]>>>>>.[-]  // D0 always
    <<<<<<<[-]<<<<<<<<                      // clear st (the round flag already cleared tM); at the new top
    [<<<<<<<]<[<]{p=G+26}                   // BACK after PDEC
  <<<<<<<<<<<<]

  // ---- PBYTE: pop and print the low byte ----
  >[->>>>>>>>>>>
    >[>]>>>>>>>[>>>>>>>]<<<<<<<{mark T}     // GO
    >[-]>>>.[-]<<<<-<<<<<<<
    [<<<<<<<]<[<]{p=G+26}                   // BACK after PBYTE
  <<<<<<<<<<<]

  // ---- READ: push one input byte ----
  >[->>>>>>>>>>
    >[>]>>>>>>>[>>>>>>>]<<<<<<<{mark T}     // GO
    >>>>>>>+>>>>,<<<<
    [<<<<<<<]<[<]{p=G+26}                   // BACK after READ
  <<<<<<<<<<]

  // ---- LETTER: post lv to the mailbox V0.a, then STOREVAR (after >) or LOADVAR ----
  <<<<<<<<<<<<[-
    >>>>>>>>>>>>>>>>>>>                     // at lv
    [->>>
      >[>]>>>>>>>>>+<<<<<<<<<<[<]{p=G+26}   // MBPOST
    <<<]
    <<+                                     // t = 1
    <<<<<<<<<<<<<<<<<<<                     // at ops
    [->>>>>>>>>>>>>>>>>>>->>>>>
      >[>]>>>>>>>>>                         // to V0.a
      [{mark W}-[->>>>>>>+<<<<<<<]>>>>>>>{p=W+7}]    // walk to the variable for STOREVAR
      {mark K=p-2}
      // STOREVAR
      <[-]>>>[-]<<<<-                       // clear the variable; M = 0 for now
      >>>>>>>[>>>>>>>]<<<<<<<{mark T}       // to the top
      >[-<<<<<<+>>>>>>]>>>[-<<<<<<+>>>>>>]<<<<-<<<<<<<      // pick up the value; pop; at sM
      [{mark W}>>[-<<<<<<<+>>>>>>>]>>>[-<<<<<<<+>>>>>>>]<<<<<<<<<<<<{p=W-7}]   // carry it left
      {p=K}
      >>[-<+>]>>>[-<+>]<<<<<+               // drop it into the variable; M = 1
      [<<<<<<<]<[<]{p=G+26}                 // BACK after STOREVAR
    <<<<<<<<<<<<<<<<<<<<<<<<]
    >>>>>>>>>>>>>>>>>>>                     // at t
    [->>>>>
      >[>]>>>>>>>>>                         // to V0.a
      [{mark W}-[->>>>>>>+<<<<<<<]>>>>>>>{p=W+7}]    // walk to the variable for LOADVAR
      {mark K=p-2}
      // LOADVAR
      <[->+>+<<]>>[-<<+>>]>[->+>+<<]>>[-<<+>>]<<<<<<    // copy H to a and L to c
      [{mark W}>>[->>>>>>>+<<<<<<<]>>>[->>>>>>>+<<<<<<<]>>{p=W+7}]   // carry them right
      >>[-<+>]>>>[-<+>]<<<<<+               // drop them into the free record; M = 1
      [<<<<<<<]<[<]{p=G+26}                 // BACK after LOADVAR
    <<<<<]
    <<<<<<<<<<<<<<<<<                       // at lt
  ]

  // ---- next instruction ----
  <<<[-]>[-]                                // clear opd and ops
  >>>>>>>>>>>>>>>>>>>>>[-]                  // clear lv (a command letter like d leaves it set)
  <<+                                       // t = 1 (advance)
  <<<<[->>>>-<<<<]>>>>                      // nadv: t = 0
  [-                                        // ADVANCE: code G+27 to G+0; pd ps one right
    >>>>>>[-<<<<<<<<<<<<<<<<<<<<<<<<<<<+>>>>>>>>>>>>>>>>>>>>>>>>>>>]
    <<<<<<<<[->+<]<[->+<]>>>>
    {p=G+22}
  ]
  >>>                                       // at x
  >>>[-<<<+>>+>]<[->+<]<<                   // FETCH
]
