// factorial: read a decimal n (0 to 60) ended by a newline or EOF; print n! in decimal and a newline
//
// Approach
//   The big number is a little-endian list of decimal digits, one 10-cell record per digit.
//   Starting from 1 it is multiplied by n then n-1 and so on down to 1.
//   One multiplication walks the records from the least significant digit up and carries
//   the multiplier m and the running carry cy along in the record being worked on:
//     acc = cy; d times: (acc += m; then cy += acc/10 and acc = acc%10); normalize once more
//     d = acc; move m and cy one record to the right
//   Because acc is normalized after every addition it never exceeds 59 + 60 = 119 (carry in
//   plus m on the first addition; later 9 + m) and fits an 8-bit cell. The carry never
//   exceeds 59: (9*60 + 59)/10 = 59.
//   Normalizing uses the classic divmod  n 0 d 0 0 0 0  to  0 n d-n%d n%d n/d 0 0 .
//   The walk goes on while the record has a digit (g=1) or there is a carry; a carry that
//   runs past the last digit turns the empty record into a new digit (g=1).
//
// Tape layout
//   @0 n (counts down: the next multiplier)   @1 ch   @2 go   @3 e   @4 t   (parsing)
//   @10..@19 sentinel record (g at @12 is always 0; d at @13 is used for the final newline)
//   @20..@29 record 1 (least significant digit)   @30..@39 record 2   and so on
//
//   One record; the frame mark F is its g cell, so records sit at F-2 .. F+7 and p%10 is 2:
//     F-2 m    multiplier (only in the record being worked on)
//     F-1 cy   carry in; reused as carry out
//     F+0 g    1 if this record holds a digit
//     F+1 d    the digit 0..9
//     F+2 a    accumulator           F+3 z   scratch / divmod copy of a
//     F+4 dv   divisor 10            F+5 r   acc%10      F+6 q   acc/10
//     F+7      divmod landing cell (0)        F+8 = m of the next record (0 while F is worked on)
//   Outside the record being worked on only g and d are nonzero.

{config cells=8 eof=zero tape-limit=2000}   // 60! needs about 860 cells; a runaway walk stops early
{layout n=0 ch=1 go=2 e=3 t=4}
{layout F: m=-2 cy=-1 g=0 d=+1 a=+2 z=+3 dv=+4 r=+5 q=+6}

// ---- parse n ------------------------------------------------------------
>>+                                 // go = 1
[                                   // one input char per iteration
  {p=2 go=1 ch=0 e=0 t=0}
  <,                                // ch = next byte (0 at EOF)
  >>+<<                             // e = 1: no case taken yet
  [                                 // ch != 0 (not EOF)
    ----------                      // ch minus 10
    [                               // ch != newline: a digit
      --------------------------------------    // minus 38 more: ch = digit value
      {ch<10 n<7}
      <[->>>>++++++++++<<<<]        // t = 10n
      >>>>[-<<<<+>>>>]              // n = 10n
      <<<[-<+>]                     // n += digit
      >>-<<                         // e = 0
    {p=1 c=0}]
    >>[-<->]<<                      // newline: e = 0 and go = 0
  {p=1 c=0}]
  >>[-<->]<<                        // EOF: e = 0 and go = 0
  {p=1 e=0 t=0}
  >
]
{p=2 n<=60 @1:4=0}

// ---- the number starts as 1 ------------------------------------------------
>>>>>>>>>>>>>>>>>>>>+>+             // @22 g = 1 and @23 d = 1
<<<<<<<<<<<<<<<<<<<<<<<             // back to n
{p=0 @22=1 @23=1}

// ---- multiply by n then n-1 and so on --------------------------------------
[                                   // outer loop: multiply the number by m = n
  {p=0 @1:11=0 @20:21=0}
  [->>>>>>>>>>>>>>>>>>>>+<<<<<<<<<<<<<<<<<<<+<]    // @20 (m of record 1) and @1 get n
  >[-<+>]                           // restore n from @1
  >>>>>>>>>>>>>>>>>>>>>             // p=22: g of record 1
  {p=22 @20=n}
  [                                 // multiply walk: one record per iteration
    {mark F}
    {g=1 d<10 cy<60 m>0 m<=60 @F+2:F+8=0}
    <[->>>+<<<]>                    // a = carry in; cy = 0 and now collects the carry out
    >                               // at d
    [-                              // d times: a += m and normalize
      <<<[->>>>+>+<<<<<]            // copy m to a and z
      >>>>>[-<<<<<+>>>>>]           // restore m from z
      <                             // at a
      {p=F+2 a<=m+59 @F+3:F+8=0}
      >>++++++++++<<                // dv = 10
      [->+>-[>+>>]>[+[-<+>]>+>>]{p=F+8}<<<<<<]       // divmod a by 10
      {z=r+q*10 dv+r=10}
      >[-]>[-]                      // clear z and dv
      >[-<<<+>>>]                   // a = r
      >[-<<<<<<<+>>>>>>>]           // cy += q
      <<<<                          // at a
      {p=F+2 a<10 @F+3:F+8=0}
      <                             // at d
    {p=F+1}]
    >                               // at a: normalize once more (the d = 0 case and the first carry)
    >>++++++++++<<                  // dv = 10
    [->+>-[>+>>]>[+[-<+>]>+>>]{p=F+8}<<<<<<]           // divmod a by 10
    {z=r+q*10 dv+r=10}
    >[-]>[-]                        // clear z and dv
    >[-<<<+>>>]                     // a = r
    >[-<<<<<<<+>>>>>>>]             // cy += q
    <<<<                            // at a
    [-<+>]                          // d = a
    {p=F+2 a=0 d<10 cy<60}
    <<<<[->>>>>>>>>>+<<<<<<<<<<]    // move m to the next record
    >[->>>>>>>>>>+<<<<<<<<<<]       // move cy to the next record
    >>>>>>>>>>>                     // at the next record's g
    {p=F+10 m=0 cy=0 @F+8>0 @F+2:F+7=0}
    <[->>>+>+<<<<]>>>>[-<<<<+>>>>]< // copy the carry into the next record's a
    {p=F+12 @F+9=@F+12 @F+11<10}
    [[-]<<[-]+>>]<<                 // a carry makes the next record a digit: g = 1
  {p=F+10 @F-2:F-1=0 @F+2:F+7=0}]
  // the walk stopped at the first empty record G with no carry; only its m is left
  {mark G}{@G=0 @G-1=0 @G-2>0 @G+1:G+8=0}   // cells by number: g, cy, m would read the last F
  <<[-]>>
  <<<<<<<<<<[<<<<<<<<<<]            // back to the sentinel's g
  {p=12}
  <<<<<<<<<<<<                      // at n
  -                                 // next multiplier
]

// ---- print the digits, most significant first ---------------------------
{p=0 n=0}
>>>>>>>>>>>>>>>>>>>>>>              // p=22: g of record 1
[>>>>>>>>>>]                        // to the first empty record
{p%10=2 c=0 @-1=0}
<<<<<<<<<<                          // the last digit
[                                   // one digit per iteration
  {mark P}{p%10=2 @P+1<10 @P+2=0}
  >>++++++[-<++++++++>]<.           // print d + 48
  <<<<<<<<<<<                       // the next lower record
{p=P-10}]
{p=12}
>++++++++++.                        // newline
