// pi: read a decimal N (1 to 300; tested up to 770) ended by a newline or EOF and print the
// first N decimal digits of pi without the point (N=5 prints 31415) and a newline
//
// Source note: pi.bf is made from pi.src.bf by tools/expand.py, which only expands runs
// such as >~91 into 91 copies of the command. Everything else is written by hand.
//
// Algorithm (Rabinowitz and Wagon spigot)
//   The array A[1..L] starts with every entry 2. One iteration makes one digit:
//     q = 0
//     for i = L down to 1:  x = 10*A[i] + q*m_i ;  q = x / d_i ;  A[i] = x % d_i
//   with m_i = i and d_i = 2i-1, except record 1 where d = 10, so the q that record 1 hands
//   down to record 0 is the new digit Q (0 to 10).
//   Predigit handling: a digit 9 is held back (NN counts them); any other digit releases the
//   held predigit P and the NN nines; a 10 releases P+1 and NN zeros instead (the carry).
//   L = 1 + 3.5 (N+1) records (3 or 4 per digit in turn), and after each iteration the top 3
//   records are dropped (the precision they gave is used up). tools/model.py checks that this
//   gives the right digits for every N up to 300 (and 760 to 999).
//
// Numbers
//   Every number is kept as 6 decimal digits, one column per digit, least significant first.
//   The only arithmetic is  T -= S + borrow  done column by column (the column walk): the
//   amount n = S digit + borrow is taken off T one unit at a time, and when T is 0 it becomes
//   10 first and the next column's borrow goes up by 1.
//   So that adding also is a subtraction the carry c = q*m is kept as C' = 999999 - c (nines
//   complement), and d is also stored as D' = 999999 - d:
//     c = q*m         is  C' = 999999, then q times C' -= m
//     x = 10A + c     is  x -= C' + 1   (the borrow out of the top column is dropped)
//     q times x -= d  until a borrow out; then x -= D' + 1 undoes the last one
//   Only q (one cell) moves from a record to the one below.
//
// Tape layout
//   @1..@6  parsing: ch go pe dh dt du (hundreds tens units of N)
//   @8..@15 record counter for the allocation: al f z ah f z ago ae   (count = 100 ah + al)
//   @16 tog  @17 n3  @18 tmp
//   @20..@27 digit counter for the output: ol f z oh f z more oe     (count = 100 oh + ol)
//   @28 Q f z  @31 e9  @32 P  @33 H  @34 NN  @35 cy  @36 V  @37 E  @38 fill  @39 t1  @40 t2
//   record r (r = 0, 1, ...) starts at 50 + 91r; record 0 only receives the digit (its qi)
//   One record = 7 columns of 13 cells; column k starts at F+13k (F is the record mark):
//     +0 g (1 for columns 0..5; 0 for column 6)  +1 m  +2 D'  +3 d  +4 t (copy temp)
//     +5 n (amount)  +6 x  +7 f  +8 z  +9 C'  +10 f  +11 z  +12 b (borrow in)
//     (x and C' are followed by the two zero cells of the zero test; while the records are
//     made, C' holds 999999 - m)
//   Column 6 holds no digits: F+79 lp (division loop flag)  F+80 el (else flag)
//   F+81 qc (quotient)  F+82 qi (quotient from the record above)  F+84 R (1 while the record
//   is in use)  F+90 bo (borrow out of the top column)
//   The g cells of every record are at p%13 = 11; the R cells are at p%91 = 43.

{config cells=8 eof=zero timeout=120}
{layout ch=1 go=2 pe=3 dh=4 dt=5 du=6 al=8 ah=11 ago=14 ae=15 tog=16 n3=17 at=18}
{layout ol=20 oh=23 more=26 oe=27 Q=28 e9=31 P=32 H=33 NN=34 cy=35 V=36 E=37 fill=38 t1=39 t2=40}
{layout F: g=0 m=1 dp=2 d=3 t=4 n=5 x=6 cp=9 b=12 lp=79 el=80 qc=81 qi=82 R=84 bo=90}
{layout F: x1=19 x2=32 x3=45 x4=58 x5=71 cp1=22 cp5=74 m1=14 d1=16 dp1=15}

// ---- parse N into three digits --------------------------------------------------
>>+                                 // go = 1
[                                   // one input byte per iteration
  {p=2 go=1 ch=0 pe=0}
  <,                                // ch = next byte (0 at EOF)
  >>+<<                             // pe = 1: no case taken yet
  [                                 // not EOF
    -*10                            // ch minus 10
    [                               // not a newline: a digit
      -*38                          // ch = digit value
      {ch<10}
      >>>[-]>[-<+>]>[-<+>]          // dh = dt and dt = du
      <*5[->*5+<*5]                 // du = digit
      >>-<<                         // pe = 0
    {p=1 c=0}]
    >>[-<->]<<                      // newline: go = 0
  {p=1 c=0}]
  >>[-<->]<<                        // EOF: go = 0
  {p=1 pe=0}
  >
]
{p=2 ch=0 pe=0 dh<10 dt<10 du<10}

// ---- counters ------------------------------------------------------------------
>>>[->*3+*10>*12+*10<*15]           // al and ol get 10 dt
>[->>+>*12+<*14]                    // al and ol get du
<<[->*7+>*12+<*19]                  // ah and oh get dh
>*4+                                // al = N%100 + 1: allocate for N+1 digits
>*12                                // at ol
>+<[>-]>[-<+*100>>>-<<{p=21}>]<<{p=20}          // ol = 0 means 100 more: ol = 100 and oh minus 1
{p=20 ol>=1 ol<=100 al>=1 al<=100}
>*6+                                // more = 1
<*12+                               // ago = 1

// ---- record 1 (made by hand; d = 1 for now) ----------------------------------------
>*127                               // p = 141
{mark F}{p=141}
+>*13+>*13+>*13+>*13+>*13+<*65      // g = 1 in columns 0 to 5
[{p%13=11}>>+*9>*7+*9<*9>*13]       // D' = 999999 and C' = 999999 in every column
{p=F+78}
<*78
>+                                  // m = 1
>-                                  // D' = 999998 (d = 1)
>+                                  // d = 1
>>>++                               // x = 2
>>>-                                // C' = 999998 (m = 1; record 2 starts from it)
>*75+                               // R = 1
{p=225 @142=1 @143=8 @144=1 @147=2 @150=8 @225=1}
<*211                               // at ago

// ---- make the records: 3 or 4 per digit in turn ---------------------------------
{p=14 ago=1}
[                                   // one digit per iteration
  {p=14 ago=1 n3=0 at=0}
  >>>+++                            // n3 = 3
  <[->+>+<<]+>>[-<<->>]             // n3 += tog; tog = 1 - tog
  <                                 // at n3
  [                                 // one record per iteration
    -
    >*208                           // R of record 1
    {p=225 c=1}
    [>*91]                          // to the first record not in use
    {mark F=p-84}{c=0 p%91=43}
    <*84                            // at the new record
    +>*13+>*13+>*13+>*13+>*13+<*65  // g = 1 in columns 0 to 5
    >*6++<*6                        // x = 2
    [                               // column walk: take C' (moved) and D' (copied) from below
      {mark K}{p%13=11 c=1}
      <*82[->*91+<*91]              // C' of the record below moves up
      <*7[->*91+>>+<*93]            // D' of the record below is copied to D' and t
      >*93[-<*93+>*93]              // t goes back
      >*9                           // next column
    ]
    {p=F+78}
    <*66+<*12                       // b0 = 1
    [                               // column walk: C' -= 1 so m = m below + 1
      {mark K}{p%13=11 c=1}
      >*12[-<*7+>*7]<*7             // n = b
      [->*5+<[>-]>[-<+*10>>*15+<*15{p=K+10}>]<<{p=K+9}-<*4]     // C' minus n units with borrow
      >*8
    ]
    {p=F+78 bo=0}
    <*66++<*12                      // b0 = 2
    [                               // column walk: D' -= 2 so d = d below + 2
      {mark K}{p%13=11 c=1}
      >*12[-<*7+>*7]<*7             // n = b
      [-<*3>+<[>-]>[-<+*10>>*22+<*22{p=K+3}>]<<{p=K+2}->*3]     // D' minus n units with borrow
      >*8
    ]
    {p=F+78 bo=0}
    <*78
    [                               // column walk: m = 9 - C' and d = 9 - D'
      {mark K}{p%13=11 c=1 @K+1=0 @K+3=0}
      >+*9>>+*9                     // m = 9 and d = 9
      >*6[-<*8->*3+>*5]             // m -= C' (copied to t)
      <*5[->*5+<*5]                 // t back to C'
      <<[->->+<<]                   // d -= D' (copied to t)
      >>[-<<+>>]                    // t back to D'
      >*9                           // next column
    ]
    {p=F+78}
    >*6+                            // R = 1
    {p=F+84 @F-7=1 dp+d=9}
    {m+10*m1+100*(@F+27)+1000*(@F+40) = (@F-90)+10*(@F-77)+100*(@F-64)+1000*(@F-51)+1}
    {d+10*d1+100*(@F+29)+1000*(@F+42) = (@F-88)+10*(@F-75)+100*(@F-62)+1000*(@F-49)+2}
    [<*91]                          // back to record 0
    {p=134}
    <*117                           // at n3
  ]
  {p=17 n3=0}
  <*9                               // at al: count one digit
  -
  >+<[>-]>[-                        // al = 0
    {p=9}>*6+                       // ae = 1
    <*4                             // at ah
    >+<[>-]>[->>-<<>>>-<<<{p=12}>]<<{p=11}  // ah = 0: ago = 0 and ae = 0 (no more digits)
    >*4                             // at ae
    [-<*4-<<<+*100>*7]              // else: ah minus 1 and al = 100
    <*6{p=9}
  >]<<
  {p=8 ae=0}
  >*6
]
{p=14 al=0 ah=0}

// ---- record 1 gets d = 10 -------------------------------------------------------
>*129+                              // D'0 = 9
>-                                  // d0 = 0
>*12-                               // D'1 = 8
>+                                  // d1 = 1
{p=157 @142=1 @143=9 @144=0 @156=8 @157=1}
<*131                               // at more

// ---- one digit per iteration ------------------------------------------------------
{p=26 more=1}
[
  {p=26 more=1 Q=0 P<10 H<=1 V=0 E=0 fill=0 cy=0 @134=0 @132=0}
  >*199                             // R of record 1
  [>*91]<*91                        // R of the top record
  {mark F=p-84}{c=1 @F+175=0 qi=0}
  [                                 // the walk: one record per iteration from the top down
    {mark F=p-84}
    <*84
    {p%91=50 x<10 x1<10 x2<10 x3<10 x4=0 x5=0 b=0 lp=0 bo=0 el=0 qc=0 qi<=20}
    // x = 10 x: the digits move up one column
    >*45[->*13+<*13]<*13[->*13+<*13]<*13[->*13+<*13]<*13[->*13+<*13]<*6
    {p=F x=0}
    >*9[-]+*9>*13[-]+*9>*13[-]+*9>*13[-]+*9>*13[-]+*9>*13[-]+*9   // C' = 999999 (c = 0)
    {p=F+74}
    >*8                             // at qi
    [                               // qi times: C' -= m so c = qi m
      -<*82
      [                             // column walk: C' -= m (m copied)
        >*12[-<*7+>*7]<*11[->*4+<+<<<]>>>[-<<<+>>>]>         // n = b + m
        [->*5+<[>-]>[-<+*10>>*15+<*15{p%13=8}>]<<-<*4]   // C' minus n units with borrow
        >*8
      ]
      {p=F+78 bo=0}
      >*4
    ]
    <*70+<*12                       // b0 = 1
    [                               // column walk: x -= C' + 1 (C' moved) so x = 10A + c
      >*12[-<*7+>*7]<<<[-<*4+>*4]<*4                        // n = b + C'
      [->>+<[>-]>[-<+*10>>*18+<*18{p%13=5}>]<<-<]       // x minus n units with borrow
      >*8
    ]
    {p=F+78 bo=1 cp=0 cp1=0 cp5=0}
    >*12-<*12                       // drop the borrow out of the top
    <*78
    >*79+                           // lp = 1
    [                               // division: subtract d until it goes below 0
      {p=F+79 lp=1 bo=0 el=0}
      <*79
      [                             // column walk: x -= d (d copied)
        >*12[-<*7+>*7]<*9[->>+<+<]>[-<+>]>                    // n = b + d
        [->>+<[>-]>[-<+*10>>*18+<*18{p%13=5}>]<<-<]       // x minus n units with borrow
        >*8
      ]
      {p=F+78}
      >>+                           // el = 1
      >*10                          // at bo
      [                             // borrow out: x went below 0
        -<*78+<*12                  // b0 = 1
        [                           // column walk: x -= D' + 1 (D' copied) puts d back
          >*12[-<*7+>*7]<*10[->>>+<+<<]>>[-<<+>>]>            // n = b + D'
          [->>+<[>-]>[-<+*10>>*18+<*18{p%13=5}>]<<-<]     // x minus n units with borrow
          >*8
        ]
        {p=F+78 bo=0}
        >-                          // lp = 0
        >-                          // el = 0
        >*10
      ]
      <*10
      [->+<]                        // no borrow: qc += 1
      <
    ]
    {p=F+79 x4=0 x5=0}
    >>[-<*90+>*90]                  // qc goes to qi of the record below
    <*88                            // R of the record below
  ]
  {p=134}
  <<[-<*104+>*104]                  // Q = qi of record 0
  <*104
  {p=28 Q<=10}

  // ---- predigit handling ----
  >>>+<<<                           // e9 = 1
  -*9                               // Q minus 9
  >+<[>-]>[->*5+<*5>>-<<{p=29}>]<<{p=28}        // Q = 9: NN += 1 and e9 = 0
  >>>
  [                                 // Q is not 9: release the predigit and the held nines
    -<<<+*9                         // Q back
    -*10>+<[>-]>[->*6+<*6{p=29}>]<<{p=28}+*10   // cy = 1 if Q = 10
    >*7[->*4+>+<*5]>*5[-<*5+>*5]    // t1 = cy
    <[-<*11-*10>*11]                // Q -= 10 cy
    {p=39 Q<10 cy<=1}
    <*7[->>>>+<<<<]                 // V = P
    >*6+*9<*3                       // fill = 9
    [->+>>-*9<<<]                   // V += cy and fill -= 9 cy
    <<[->*4+<*4]+                   // E = H and H = 1
    >[->>>+<<<]                     // E += NN
    >>>
    [                               // emit V then fill and fill again E times
      {p=37 E>=1 V<=10 fill<=9}
      -
      <*11[->*13+>+<*14]>*14[-<*14+>*14]   // t1 = more
      <
      [                             // still digits to print
        -<<<+*48.-*48>>>            // print V
        <*19                        // at ol: count one digit
        -
        >+<[>-]>[-                  // ol = 0
          {p=21}>*6+                // oe = 1
          <*4                       // at oh
          >+<[>-]>[->>-<<>>>-<<<{p=24}>]<<{p=23}  // oh = 0: more = 0 and oe = 0 (all digits printed)
          >*4                       // at oe
          [-<*4-<<<+*100>*7]        // else: oh minus 1 and ol = 100
          <*6{p=21}
        >]<<
        {p=20 oe=0}
        >*19
      ]
      <<<[-]>>[-<<+>>>+<]>[-<+>]    // V = fill
      <<
    ]
    <[-]>>[-]                       // clear V and fill
    <*10[->>>>+<<<<]                // P = Q
    >>>
  ]
  {p=31 Q=0 NN<10}


  // ---- drop the top three records ----
  >*194                             // R of record 1
  [>*91]<*91                        // R of the top record
  -<*91-<*91-<*91                   // three records fewer
  {c=1}
  [<*91]
  {p=134}
  <*108
]                                   // end of the digit loop
{p=26}
+*10.                               // newline
