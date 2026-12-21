// primes: read a decimal N (2 <= N <= 2000) ended by a newline or EOF and print
// every prime <= N in ascending order, separated by single spaces, then a newline.
// Method: Sieve of Eratosthenes on the tape, crossing out only for primes p <= isqrt(N).
{config cells=16}
//
// TAPE
//   @0          always 0: the left end for the scan that returns from the array
//   @1..@9      fixed work area for reading N and computing L = isqrt(N)
//   @16 on      the sieve: one 16-cell record per number k = 2..N; record k starts
//               at cell 16*(k-1), and the first record after N has f = 0 (the end)
//
// RECORD (offsets from the start of a record)
//   +0  f     0 = past the end, 1 = still a prime candidate, 2+ = crossed out
//               (every crossing adds 1, so crossing never has to test anything)
//   +1  k     \
//   +2  sp     | the main walker O: number k, "something printed" (0/1),
//   +3  s      | and the sieve countdown s = L - k + 1 (cross out while s != 0)
//   +4  e     /  if-flag "k is prime"
//   +5  cnt   \
//   +6  pp     | the crossing walker W (only between landings): steps left, step p,
//   +7  go     | loop flag, trail cell (1 on every record W walked through, so it
//   +8  rail   | can scan back home), temp
//   +9  wt    /
//   +5..+15   the decimal printer (only while O prints, when W's cells are all 0)
//
// APPROACH
//   1. Read N.  2. L = isqrt(N) by subtracting 1, 3, 5, ... from a copy of N.
//   3. Lay out f = 1 for k = 2..N, carrying a countdown from record to record.
//   4. Main walker O visits records left to right carrying k, sp and s.
//      If f = 1, k is prime: print it, and if s != 0 (k <= L) start walker W at
//      home: W jumps p records at a time, adds 1 to f at each landing, and stops at
//      the first landing with f = 0 (past the end).  It then scans back on the
//      trail cells, clearing them, until it meets home's trail cell (0).

// ======================================================== 1. read N
{layout n=1 ch=2 pgo=3 pt=4}
>>>+                                    // pgo = 1
[                                       // one character per iteration
  -                                     // pgo = 0
  <,                                    // ch
  [                                     // ch != EOF
    ----------
    [                                   // ch != newline
      --------------------------------------                // ch - 48 = digit
      {p=2 ch<10 pt=0}
      <[->>>++++++++++<<<]              // pt = 10*n
      >>>[-<<<+>>>]                     // n = 10*n
      <<[-<+>]                          // n += digit
      >+<                               // pgo = 1
    {p=2 ch=0}]
  {p=2 ch=0}]
  >
{p=3}]
{p=3 n>=2 n<=2000 @0=0 @2:9=0}

// ======================================================== 2. L = isqrt(N)
// r = N; o = 1; repeat { subtract o from r one unit at a time; if r ran out, stop;
// otherwise L += 1 and o += 2 }.  After k successful rounds r = N - k*k.
{layout r=2 o=3 L=4 sgo=5 st=6 tmp=7 se=8 fail=9}
<<[->+>>>>>+<<<<<<]                     // r = N; tmp = N
>>>>>>[-<<<<<<+>>>>>>]                  // N restored from tmp
<<<<+                                   // o = 1
>>+                                     // sgo = 1
[                                       // round: try to subtract o from r
  {r+L*L=n o=2*L+1}
  -                                     // sgo = 0
  <<[->>>+>+<<<<]                       // st = o; tmp = o
  >>>>[-<<<<+>>>>]                      // o restored from tmp
  <                                     // at st
  [                                     // o times
    -
    <<<<[->>>>>+<<<<<]                  // tmp = r; r = 0
    >>>>>>+<                            // se = 1; at tmp
    [-[-<<<<<+>>>>>]>-<]                // r != 0: r = r - 1; se = 0
    >[->[-]+<]                          // r was 0: fail = 1
    <<
  {p=6 tmp=0 se=0}]
  >>+                                   // se = 1
  >[-<->]                               // fail: se = 0
  <[-<<<<+<++>>+>>>]                    // success: L += 1; o += 2; sgo = 1
  <<<
{p=5 st=0 tmp=0 se=0 fail=0}]
<<[-]<[-]                               // clear o and r
{p=2 L*L<=n (L+1)*(L+1)>n @2:3=0 @5:9=0}

// ======================================================== 3. lay out the sieve
// record 2 starts at @16: k = 2, s = L - 1, and a countdown N - 1 in its cnt cell
>>[->>>>>>>>>>>>>>>+<<<<<<<<<<<<<<<]    // @19 = L
<<<[->>>>>>>>>>>>>>>>>>>>+<<<<<<<<<<<<<<<<<<<<]   // @21 = N
{p=1 @1:15=0}
>>>>>>>>>>>>>>>>++                      // @17 = k = 2
>>-                                     // @19 = s = L - 1
>>-                                     // @21 = countdown N - 1
{p=21}
[                                       // for k = 2..N
  {mark I}
  -
  <<<<<+>>>>>                           // f = 1
  [->>>>>>>>>>>>>>>>+<<<<<<<<<<<<<<<<]  // countdown to the next record
  >>>>>>>>>>>>>>>>
{p=I+16}]
<<<<<                                   // f of the first record past N (0)
<<<<<<<<<<<<<<<<                        // f of record N (1)
[<<<<<<<<<<<<<<<<]                      // scan left to @0
{p=0}
>>>>>>>>>>>>>>>>                        // record 2
{p=16}

// ======================================================== 4. the main walker
{layout O: f=0 k=+1 sp=+2 s=+3 e=+4 t=+9}
{layout O: pn=+5 pc=+6 pd=+7 r0=+8 q0=+9 d0=+12 d1=+13 m=+14 a=+15}
{layout W: wf=-5 cnt=0 pp=+1 go=+2 rail=+3 wt=+4}
[                                       // one record per iteration; k = its number
  {mark O}
  {f>=1 k>=2 sp<=1 @O+4:O+15=0}
  >>>>+<<<<                             // e = 1
  -                                     // f - 1 is 0 iff k is prime
  [->>>>>>>>>+<<<<<<<<<]                // t = f - 1
  >>>>>>>>>[[-<<<<<<<<<+>>>>>>>>>]<<<<<->>>>>]   // t != 0: restore f; e = 0
  <<<<<<<<<+                            // f restored
  >>>>
  [-                                    // PRIME: print it and cross out its multiples
    // ---------------------------------------------------- separator
    <<[->>>>>>>>>>>>>                   // sp != 0: print a space from a
      ++++++++++++++++++++++++++++++++.[-]
      <<<<<<<<<<<<<
    ]+                                  // sp = 1
    // ---------------------------------------------------- print k in decimal
    <[->>>>+>+<<<<<]                    // pn = k; pc = k
    >>>>>[-<<<<<+>>>>>]                 // k restored from pc
    >++++++++++<<                       // pd = 10; at pn
    [->+>-[>+>>]>[+[-<+>]>+>>]<<<<<<]   // divmod: pc = k  r0 = k%10  q0 = k/10
    {p=O+5 r0<10 pc=q0*10+r0 pd+r0=10}
    >[-]>[-]                            // clear pc and pd
    >[->>>>+<<<<]                       // d0 = ones
    >[-<<<<+>>>>]                       // pn = k/10
    <<++++++++++<<                      // pd = 10; at pn
    [->+>-[>+>>]>[+[-<+>]>+>>]<<<<<<]   // divmod
    {p=O+5 r0<10 pc=q0*10+r0}
    >[-]>[-]
    >[->>>>>+<<<<<]                     // d1 = tens
    >[-<<<<+>>>>]                       // pn = k/100
    <<++++++++++<<
    [->+>-[>+>>]>[+[-<+>]>+>>]<<<<<<]   // divmod: r0 = hundreds; q0 = thousands
    {p=O+5 r0<10 q0<=2 k=q0*1000+r0*100+d1*10+d0}
    >[-]>[-]                            // clear pc and pd; at pd
    // each digit is moved to pn and printed if it or an earlier digit is nonzero
    // (a = digit + m; m counts printed digits)
    >>[-<<<<+>>>>]<<<<                  // thousands
    [->>>>>>>>>>+<<<<<<<<<+<]>[-<+>]    // a = pc = pn; pn restored from pc
    >>>>>>>>[->+<<<<<<<<<+>>>>>>>>]     // a += m (via pc)
    <<<<<<<<[->>>>>>>>+<<<<<<<<]        // m restored from pc
    >>>>>>>>>[[-]<<<<<<<<<<++++++++++++++++++++++++++++++++++++++++++++++++.>>>>>>>>>+>]
    <<<<<<<<<<[-]                       // at pn
    {p=O+5 @O+5:O+7=0 a=0}
    >>>[-<<<+>>>]<<<                    // hundreds
    [->>>>>>>>>>+<<<<<<<<<+<]>[-<+>]
    >>>>>>>>[->+<<<<<<<<<+>>>>>>>>]
    <<<<<<<<[->>>>>>>>+<<<<<<<<]
    >>>>>>>>>[[-]<<<<<<<<<<++++++++++++++++++++++++++++++++++++++++++++++++.>>>>>>>>>+>]
    <<<<<<<<<<[-]
    {p=O+5 @O+5:O+11=0 a=0}
    >>>>>>>>[-<<<<<<<<+>>>>>>>>]<<<<<<<<    // tens
    [->>>>>>>>>>+<<<<<<<<<+<]>[-<+>]
    >>>>>>>>[->+<<<<<<<<<+>>>>>>>>]
    <<<<<<<<[->>>>>>>>+<<<<<<<<]
    >>>>>>>>>[[-]<<<<<<<<<<++++++++++++++++++++++++++++++++++++++++++++++++.>>>>>>>>>+>]
    <<<<<<<<<<[-]
    >>>>>>>[-<<<<<<<+>>>>>>>]<<<<<<<    // ones: always printed
    ++++++++++++++++++++++++++++++++++++++++++++++++.[-]
    >>>>>>>>>[-]<<<<<<<<<               // m = 0
    {p=O+5 @O+4:O+15=0}
    // ---------------------------------------------------- cross out (if s != 0)
    <<[->>>>>>+>>>>>>+<<<<<<<<<<<<]     // t = s; a = s
    >>>>>>>>>>>>[-<<<<<<<<<<<<+>>>>>>>>>>>>]  // s restored from a
    <<<<<<
    [[-]                                // k <= L: walk with p = k
      <<<<<<<<[->>>>>+>>>+<<<<<<<<]     // pp = k; t = k
      >>>>>>>>[-<<<<<<<<+>>>>>>>>]      // k restored from t
      <<+                               // go = 1
      [                                 // one landing per iteration
        {c=1 @-2=0 @-1>=2 @+2=0}               // go = 1, cnt = 0, pp = p, wt = 0
        -
        <[-<+>>>>+<<<]>>>[-<<<+>>>]     // cnt = pp (via wt)
        <<<<
        [{mark Hop}                               // pp times: carry cnt and pp one record right
          -
          [->>>>>>>>>>>>>>>>+<<<<<<<<<<<<<<<<]
          >[->>>>>>>>>>>>>>>>+<<<<<<<<<<<<<<<<]
          >>>>>>>>>>>>>>>>>>+           // rail of the next record = 1
          <<<
        ]
        {mark W}                        // W = cnt of the landing record
        {cnt=0 pp>=2 rail=1 wt=0}
        <<<<<[->>>>>>>>>+<<<<<<<<<]     // wt = f
        >>>>>>>>>[[-<<<<<<<<<+>>>>>>>>>]<<<<<<<<<+>>>>>>>+>>]  // f != 0: f += 1; go = 1
        <<
      {p=W+2}]
      {p=W+2 wf=0 rail=1}               // W only stops on a landing past the end
      // past the end: go back home along the trail
      <[-]>>                            // clear pp; at rail
      [[-]<<<<<<<<<<<<<<<<]             // clear the trail up to home's rail (0)
      {p=O+8}
      >
    ]                                   // end of the walk
    <<<<<
  {p=O+4 @O+4:O+15=0}]
  // ------------------------------------------------------ go to the next record
  <[->>>>>>+<<<<<<]                     // t = s
  >>>>>>[-[-<<<<<<+>>>>>>]]             // s = max(s - 1, 0)
  <<<<<<[->>>>>>>>>>>>>>>>+<<<<<<<<<<<<<<<<]    // carry s
  <[->>>>>>>>>>>>>>>>+<<<<<<<<<<<<<<<<]         // carry sp
  <[->>>>>>>>>>>>>>>>+<<<<<<<<<<<<<<<<]         // carry k
  >>>>>>>>>>>>>>>>+                     // k + 1
  <
{p=O+16}]
// past N: clear what O carried and print the newline
>[-]>[-]>[-]<<<
++++++++++.[-]
