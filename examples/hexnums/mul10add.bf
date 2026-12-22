// Multiply a byte by 10 and add a digit, with a sticky overflow flag.
//
//   before: a d f 0 0 0 0      (d a digit 0..9, f a 0/1 flag)
//   after:  a' 0 f' 0 0 0 0    a' = (10a+d) mod 256, f' = f or (10a+d > 255)
//
// r is built up one unit at a time; every time an increment wraps r to 0 the
// flag cell goes up by one. At the end the flag is folded back to 0/1.
{layout W: a=0 d=1 f=2 r=3 t=4 z=5 k=6}
{requires mark W d<=9 f<=1 @W+3:W+6=0 modifies @W:W+6}
[ -                                  // a = a - 1
  >>>>>>++++++++++                   // k = 10
  [-<<<+>+<[>-]>[-<<+>>>]>]             // 10 times: r + 1; if r wrapped to 0 then f + 1
  <<<<<<
]
>[->>+>+<[>-]>[-<<+>>>]<<<<]<        // d times: r + 1 with the same carry
>>[[-]>>+<<]>>[-<<+>>]<<             // f = (f != 0)
>[-<<<+>>>]<<<                       // a = r
{ensures p=W a=(old(a)*10+old(d))%256 d=0 f=((old(f)+(old(a)*10+old(d)>255))>0) @W+3:W+6=0}
