// gcd.bf: read two decimal numbers 0..65535 (separated by a space or a newline)
// and print their greatest common divisor in decimal, then a newline.
// gcd(n, 0) = gcd(0, n) = n, and gcd(0, 0) prints 0.
//
// Numbers are 16 bits: two cells, low byte then high byte. The arithmetic is
// copied from lib16.bf (same frame W, same contracts). Euclid by repeated
// subtraction: while b != 0: if a < b swap a and b, else a = a - b.
//
// Tape (W = cell 0):
//   W+0 al  W+1 ah   a                W+8 x0  W+9 x1  saved number / swap space
//   W+2 t   W+3 u    scratch          W+10 e          else flag
//   W+4 bl  W+5 bh   b                W+11 g          b != 0 (loop flag)
//   W+6 s            scratch          W+12 chr        input char, then digit
//   W+7 f            borrow / a<b     W+13 k  W+14 sep  W+15 t2  W+16 u2  W+17 e2
//   W+18 cont        loop flag        W+19 n          counter for *10
//   W+36 rd          numbers left to read
//   W+20.. decimal counter for printing: digit i at W+20+3i (i = 0..4, ones
//          first), with two scratch cells after each; W+35 started flag

{layout W: al=0 ah=1 t=2 u=3 bl=4 bh=5 s=6 f=7 x0=8 x1=9 e=10 g=11 chr=12 k=13 sep=14 t2=15 u2=16 e2=17 cont=18 n=19 d0=20 d1=23 d2=26 d3=29 d4=32 st=35 rd=36}
{layout C: ch=0 kk=1 sp=2 tt=3 uu=4}
{mark W}

// ===== read the two numbers =====
// The same code reads both: each pass reads one number into a, then swaps a
// and x (through b, which is 0 here). After two passes x holds the second
// number and a the first; then x moves to b.
>*36++                             // rd = 2
[-
  <*36
  {p=W}
  >*18+                              // cont = 1
  [-                                 // cont = 0; one character per pass
    <<<<<<,                          // p = c: read
    // one character: the contract says what it does to a and cont
    {requires p=W+12 t=0 u=0 bl=0 bh=0 s=0 n=0 k=0 sep=0 t2=0 u2=0 e2=0 cont=0 modifies al ah chr cont}
    // classify: c < 48 (space, newline, end of input) sets sep;
    // otherwise c becomes the digit c - 48
    {requires mark C kk=0 sp=0 tt=0 uu=0 modifies ch sp}
    >+*48                            // kk = 48
    [{invariant p=C+1 kk<=48 tt=0 uu=0 ch=(old(ch)>=48-kk)*(old(ch)-(48-kk)) sp=(old(ch)<48-kk)}
      -                              // 48 times:
      <[->>>+>+<<<<]>>>>[-<<<<+>>>>] // tt = ch (via uu); p = uu
      +<[[-]<<<->>>>-<]              // if tt: ch - 1, uu = 0
      >[-<<[-]+>>]                   // if uu (ch was already 0): sp = 1
      <<<
    ]
    <
    {ensures p=C sp=(old(ch)<48) ch=(old(ch)>=48)*(old(ch)-48)}
    >>>>>+                           // e2 = 1
    <<<[->>>-<<<]                    // at sep: if sep: e2 = 0
    >>>[{invariant p=W+17 e2<=1 t=0 u=0 bl=0 bh=0 s=0 n=0 k=0 sep=0 t2=0 u2=0 (old(chr)<48)<=((e2=0)+(cont=0)+(chr=0)+((al+256*ah)=(old(al)+256*old(ah)))=4) (old(chr)>=48)*(e2=1)<=((cont=0)+(chr=old(chr)-48)+((al+256*ah)=(old(al)+256*old(ah)))=3) (old(chr)>=48)*(e2=0)<=((cont=1)+(chr=0)+((al+256*ah)=((old(al)+256*old(ah))*10+old(chr)-48)%65536)=3)}
      -                              // at e2: if a digit
      >+<                            // cont = 1
      <*17
      {p=W}
      // ===== digit step: a = a*10 + chr =====
      {requires p=W t=0 u=0 bl=0 bh=0 s=0 n=0 modifies al ah chr}
      {requires p=W t=0 bl=0 bh=0 modifies bl bh}
      [->>>>+<<+<<]>>[-<<+>>]<[->>>>+<<<+<]>[-<+>]<<      // copy16: b = a
      {ensures p=W al=old(al) ah=old(ah) bl=al bh=ah t=0}
      >*19+++++++++                    // n = 9
      [{invariant p=W+19 n<=9 t=0 u=0 s=0 chr=old(chr) bl+256*bh=old(al)+256*old(ah) al+256*ah=(old(al)+256*old(ah))*(10-n)%65536}
        -<*19                          // n - 1; p = W
        {requires p=W t=0 u=0 s=0 modifies al ah}
        >>>>
        [{invariant p=W+4 t=0 u=0 bh=old(bh) bl+s=old(bl) al+256*ah=(old(al)+256*old(ah)+s)%65536}
          ->>+<<<<<<
          {requires p=W t=0 u=0 modifies al ah}
          +[->>+>+<<<]>>>[-<<<+>>>]+<[[-]>-<]>[-<<+>>]<<<
          {ensures p=W al+256*ah=(old(al)+256*old(ah)+1)%65536 t=0 u=0}
          >>>>
        ]
        >>[-<<+>>]<[->+<<<<<+>>>>]>[-<+>]<<<<<<
        {ensures p=W al+256*ah=(old(al)+256*old(ah)+old(bl)+256*old(bh))%65536 t=0 u=0 bl=old(bl) bh=old(bh) s=0}
        >*19
      ]
      <<<<<<<<<<<<<<<[-]>[-]<<<<<      // clear b; p = W
      >*12
      [{invariant p=W+12 t=0 u=0 bl=0 bh=0 s=0 n=0 al+256*ah=((old(al)+256*old(ah))*10+old(chr)-chr)%65536}
        -<*12                          // c - 1; p = W
        {requires p=W t=0 u=0 modifies al ah}
        +[->>+>+<<<]>>>[-<<<+>>>]+<[[-]>-<]>[-<<+>>]<<<
        {ensures p=W al+256*ah=(old(al)+256*old(ah)+1)%65536 t=0 u=0}
        >*12
      ]
      <*12
      {ensures p=W al+256*ah=((old(al)+256*old(ah))*10+old(chr))%65536 chr=0 t=0 u=0 bl=0 bh=0 s=0 n=0}
      >*17
    ]
    >                                // cont
    {ensures p=W+18 e2=0 chr=0 t=0 u=0 bl=0 bh=0 s=0 n=0 k=0 sep=0 t2=0 u2=0 (old(chr)<48)<=((cont=0)+((al+256*ah)=(old(al)+256*old(ah)))=2) (old(chr)>=48)<=((cont=1)+((al+256*ah)=((old(al)+256*old(ah))*10+old(chr)-48)%65536)=2)}
  ]
  <*18
  {p=W}
  [->>>>+<<<<]>[->>>>+<<<<]<        // b = a
  >*8[-<*8+>*8]>[-<*8+>*8]<*9       // a = x
  >>>>[->>>>+<<<<]>[->>>>+<<<<]<<<<< // x = b
  >*36
]
<*36
>*8[-<<<<+>>>>]>[-<<<<+>>>>]<*9      // b = x
{p=W}


// ===== main logic: Euclid, then the decimal counter =====
// What is proved: the counter ends at most max(a, b) and is 0 only when both are 0.
// (That it is the greatest common divisor cannot be written in a contract.)
{requires p=W t=0 u=0 s=0 f=0 x0=0 x1=0 e=0 g=0 cont=0 d0=0 d1=0 d2=0 d3=0 d4=0 @W+21:W+22=0 @W+24:W+25=0 @W+27:W+28=0 @W+30:W+31=0 modifies al ah bl bh d0 d1 d2 d3 d4}
// ===== Euclid =====
{requires p=W t=0 u=0 s=0 f=0 x0=0 x1=0 e=0 g=0 modifies al ah bl bh}
{requires p=W t=0 s=0 g=0 modifies g}
>>>>[-<<+>>>>+<<]>>[-<<+>>]<<<<[[-]>>>>>>>>>+<<<<<<<<<]
>>>[-<<<+>>>>+<]>[-<+>]<<<<[[-]>>>>>>>>>+<<<<<<<<<]<<
{ensures p=W bl=old(bl) bh=old(bh) g=(bl!=0)+(bh!=0) t=0 s=0}
>*11
[{invariant p=W+11 g=(bl!=0)+(bh!=0) t=0 u=0 s=0 f=0 x0=0 x1=0 e=0 al+256*ah<=((old(al)+256*old(ah))>(old(bl)+256*old(bh)))*(old(al)+256*old(ah))+((old(al)+256*old(ah))<=(old(bl)+256*old(bh)))*(old(bl)+256*old(bh)) bl+256*bh<=((old(al)+256*old(ah))>(old(bl)+256*old(bh)))*(old(al)+256*old(ah))+((old(al)+256*old(ah))<=(old(bl)+256*old(bh)))*(old(bl)+256*old(bh)) (al+ah+bl+bh=0)=(old(al)+old(ah)+old(bl)+old(bh)=0) decreases 2*(al+256*ah+bl+256*bh)+(al+256*ah<bl+256*bh)}
  [-]<*11                          // g = 0; p = W
  // one step: the contract below says what it does, so the loop's proof can use it
  {requires p=W t=0 u=0 s=0 f=0 x0=0 x1=0 e=0 g=0 modifies al ah bl bh g}
  // cmp16: f = (a < b)
  {requires p=W t=0 u=0 s=0 f=0 modifies f}
  {requires p=W t=0 u=0 s=0 f=0 modifies al ah f}
  >>>>
  [{invariant p=W+4 t=0 u=0 bh=old(bh) bl+s=old(bl) al+256*ah=(old(al)+256*old(ah)+65536-s)%65536 f=(old(al)+256*old(ah)<s)}
    ->>+<<<<<<
    {requires p=W t=0 u=0 modifies al ah f}
    [->>+>+<<<]>>>[-<<<+>>>]+<[[-]>-<]>[-<<[->+>+<<]>>[-<<+>>]+<[[-]>-<]>[->>>>+<<<<]<<->>]<<<-
    {ensures p=W al+256*ah=(old(al)+256*old(ah)+65535)%65536 f=(old(f)+(old(al)+old(ah)=0))%256 t=0 u=0}
    >>>>
  ]
  >>[-<<+>>]<
  [{invariant p=W+5 t=0 u=0 bl=old(bl) bh+s=old(bh) al+256*ah=(old(al)+256*old(ah)+65536-old(bl)+65536-256*s)%65536 f=(old(al)+256*old(ah)<old(bl)+256*s)}
    ->+<<<<<
    {requires p=W+1 t=0 u=0 modifies ah f}
    [->+>+<<]>>[-<<+>>]+<[[-]>-<]>[->>>>+<<<<]<<-
    {ensures p=W+1 ah=(old(ah)+255)%256 f=(old(f)+(old(ah)=0))%256 t=0 u=0}
    >>>>
  ]
  >[-<+>]<<<<<<
  {ensures p=W al+256*ah=(old(al)+256*old(ah)+65536-old(bl)-256*old(bh))%65536 f=(old(al)+256*old(ah)<old(bl)+256*old(bh)) t=0 u=0 bl=old(bl) bh=old(bh) s=0}
  {requires p=W t=0 u=0 s=0 modifies al ah}
  >>>>
  [{invariant p=W+4 t=0 u=0 bh=old(bh) bl+s=old(bl) al+256*ah=(old(al)+256*old(ah)+s)%65536}
    ->>+<<<<<<
    {requires p=W t=0 u=0 modifies al ah}
    +[->>+>+<<<]>>>[-<<<+>>>]+<[[-]>-<]>[-<<+>>]<<<
    {ensures p=W al+256*ah=(old(al)+256*old(ah)+1)%65536 t=0 u=0}
    >>>>
  ]
  >>[-<<+>>]<[->+<<<<<+>>>>]>[-<+>]<<<<<<
  {ensures p=W al+256*ah=(old(al)+256*old(ah)+old(bl)+256*old(bh))%65536 t=0 u=0 bl=old(bl) bh=old(bh) s=0}
  {ensures p=W al=old(al) ah=old(ah) bl=old(bl) bh=old(bh) f=(old(al)+256*old(ah)<old(bl)+256*old(bh)) t=0 u=0 s=0}
  >*10+<<<                         // e = 1; p = f
  [-                               // if a < b: swap a and b
    >>>-<<<                        // e = 0
    <*7
    [->>>>>>>>+<<<<<<<<]>[->>>>>>>>+<<<<<<<<]<   // a to x
    >>>>[-<<<<+>>>>]>[-<<<<+>>>>]<<<<<          // b to a
    >*8[-<<<<+>>>>]>[-<<<<+>>>>]<*9             // x to b
    >*7
  ]
  >>>[{invariant p=W+10 e<=1 f=0 t=0 u=0 s=0 x0=0 x1=0 ((old(al)+256*old(ah))<(old(bl)+256*old(bh)))<=((e=0)+((al+256*ah)=(old(bl)+256*old(bh)))+((bl+256*bh)=(old(al)+256*old(ah)))=3) ((old(al)+256*old(ah))>=(old(bl)+256*old(bh)))<=((bl+256*bh)=(old(bl)+256*old(bh))) ((old(al)+256*old(ah))>=(old(bl)+256*old(bh)))*(e=1)<=((al+256*ah)=(old(al)+256*old(ah))) ((old(al)+256*old(ah))>=(old(bl)+256*old(bh)))*(e=0)<=((al+256*ah)=(old(al)+256*old(ah))-(old(bl)+256*old(bh)))}
    -                            // else: a = a - b
    <*10
    // sub16
    {requires p=W t=0 u=0 s=0 f=0 modifies al ah f}
    >>>>
    [{invariant p=W+4 t=0 u=0 bh=old(bh) bl+s=old(bl) al+256*ah=(old(al)+256*old(ah)+65536-s)%65536 f=(old(al)+256*old(ah)<s)}
      ->>+<<<<<<
      {requires p=W t=0 u=0 modifies al ah f}
      [->>+>+<<<]>>>[-<<<+>>>]+<[[-]>-<]>[-<<[->+>+<<]>>[-<<+>>]+<[[-]>-<]>[->>>>+<<<<]<<->>]<<<-
      {ensures p=W al+256*ah=(old(al)+256*old(ah)+65535)%65536 f=(old(f)+(old(al)+old(ah)=0))%256 t=0 u=0}
      >>>>
    ]
    >>[-<<+>>]<
    [{invariant p=W+5 t=0 u=0 bl=old(bl) bh+s=old(bh) al+256*ah=(old(al)+256*old(ah)+65536-old(bl)+65536-256*s)%65536 f=(old(al)+256*old(ah)<old(bl)+256*s)}
      ->+<<<<<
      {requires p=W+1 t=0 u=0 modifies ah f}
      [->+>+<<]>>[-<<+>>]+<[[-]>-<]>[->>>>+<<<<]<<-
      {ensures p=W+1 ah=(old(ah)+255)%256 f=(old(f)+(old(ah)=0))%256 t=0 u=0}
      >>>>
    ]
    >[-<+>]<<<<<<
    {ensures p=W al+256*ah=(old(al)+256*old(ah)+65536-old(bl)-256*old(bh))%65536 f=(old(al)+256*old(ah)<old(bl)+256*old(bh)) t=0 u=0 bl=old(bl) bh=old(bh) s=0}
    >*10
  ]
  <*10
  // nz16: g = (b != 0)
  {requires p=W t=0 s=0 g=0 modifies g}
  >>>>[-<<+>>>>+<<]>>[-<<+>>]<<<<[[-]>>>>>>>>>+<<<<<<<<<]
  >>>[-<<<+>>>>+<]>[-<+>]<<<<[[-]>>>>>>>>>+<<<<<<<<<]<<
  {ensures p=W bl=old(bl) bh=old(bh) g=(bl!=0)+(bh!=0) t=0 s=0}
  {ensures p=W t=0 u=0 s=0 f=0 x0=0 x1=0 e=0 g=(bl!=0)+(bh!=0) ((old(al)+256*old(ah))<(old(bl)+256*old(bh)))<=((al+256*ah)=(old(bl)+256*old(bh))) ((old(al)+256*old(ah))<(old(bl)+256*old(bh)))<=((bl+256*bh)=(old(al)+256*old(ah))) ((old(al)+256*old(ah))>=(old(bl)+256*old(bh)))<=((al+256*ah)=(old(al)+256*old(ah))-(old(bl)+256*old(bh))) ((old(al)+256*old(ah))>=(old(bl)+256*old(bh)))<=((bl+256*bh)=(old(bl)+256*old(bh)))}
  >*11
]
<*11
{ensures p=W bl=0 bh=0 t=0 u=0 s=0 f=0 g=0 al+256*ah<=((old(al)+256*old(ah))>(old(bl)+256*old(bh)))*(old(al)+256*old(ah))+((old(al)+256*old(ah))<=(old(bl)+256*old(bh)))*(old(bl)+256*old(bh)) (al+ah=0)=(old(al)+old(ah)+old(bl)+old(bh)=0)}

// ===== print a in decimal =====
// Count a down to 0 and a five-digit decimal counter up, then print the counter.
{requires p=W t=0 u=0 f=0 e=0 cont=0 d0=0 d1=0 d2=0 d3=0 d4=0 @W+21:W+22=0 @W+24:W+25=0 @W+27:W+28=0 @W+30:W+31=0 modifies al ah d0 d1 d2 d3 d4}
>*18+                              // cont = 1
[{invariant p=W+18 cont<=1 t=0 u=0 f=0 e=0 d0<=9 d1<=9 d2<=9 d3<=9 d4<=9 @W+21:W+22=0 @W+24:W+25=0 @W+27:W+28=0 @W+30:W+31=0 (cont=1)<=((al+256*ah)+(d0+10*d1+100*d2+1000*d3+10000*d4)=(old(al)+256*old(ah))) (cont=0)<=((d0+10*d1+100*d2+1000*d3+10000*d4)=(old(al)+256*old(ah))) decreases cont*((al+256*ah)+1)}
  // one pass: a - 1 and the counter + 1, or stop when a is 0
  {requires p=W+18 cont=1 t=0 u=0 f=0 e=0 d0<=9 d1<=9 d2<=9 d3<=9 d4<=9 @W+21:W+22=0 @W+24:W+25=0 @W+27:W+28=0 @W+30:W+31=0 (al+256*ah)+(d0+10*d1+100*d2+1000*d3+10000*d4)<=65535 modifies al ah cont d0 d1 d2 d3 d4}
  -                                // cont = 0
  <*18
  // dec16: a - 1; f = 1 when a was already 0
  {requires p=W t=0 u=0 modifies al ah f}
  [->>+>+<<<]>>>[-<<<+>>>]+<[[-]>-<]>[-<<[->+>+<<]>>[-<<+>>]+<[[-]>-<]>[->>>>+<<<<]<<->>]<<<-
  {ensures p=W al+256*ah=(old(al)+256*old(ah)+65535)%65536 f=(old(f)+(old(al)+old(ah)=0))%256 t=0 u=0}
  >*10+<<<[->>>-<<<]               // e = 1; if f: e = 0
  >>>[{invariant p=W+10 e<=1 cont<=1 t=0 u=0 f=0 d0<=9 d1<=9 d2<=9 d3<=9 d4<=9 @W+21:W+22=0 @W+24:W+25=0 @W+27:W+28=0 @W+30:W+31=0 (e=1)<=((cont=0)+((al+256*ah)+1=(old(al)+256*old(ah)))+((d0+10*d1+100*d2+1000*d3+10000*d4)=old(d0+10*d1+100*d2+1000*d3+10000*d4))=3) (e=0)*(cont=1)<=(((al+256*ah)+1=(old(al)+256*old(ah)))+((d0+10*d1+100*d2+1000*d3+10000*d4)=old(d0+10*d1+100*d2+1000*d3+10000*d4)+1)=2) (e=0)*(cont=0)<=(((old(al)+256*old(ah))=0)+((d0+10*d1+100*d2+1000*d3+10000*d4)=old(d0+10*d1+100*d2+1000*d3+10000*d4))=2)}
    -                              // if a was not 0
    >*8+<*8                        // cont = 1
    >*10                           // p = d0
    {requires p=W+20 d0<=9 d1<=9 d2<=9 d3<=9 d4<=8 @W+21:W+22=0 @W+24:W+25=0 @W+27:W+28=0 @W+30:W+31=0 modifies d0 d1 d2 d3 d4}
    +                              // d0 + 1
    // normalize each digit: if it is 10, make it 0 and add 1 to the next one
    {requires p=W+20 d0<=10 @W+21:W+22=0 modifies d0 d1}
    [->+>+<<]>>[-<<+>>]<----------
    >+<[[-]>-<]>[-<<[-]>>>+<]<<
    {ensures p=W+20 d0=old(d0)%10 d1=(old(d1)+old(d0)/10)%256}
    >>>
    {requires p=W+23 d1<=10 @W+24:W+25=0 modifies d1 d2}
    [->+>+<<]>>[-<<+>>]<----------
    >+<[[-]>-<]>[-<<[-]>>>+<]<<
    {ensures p=W+23 d1=old(d1)%10 d2=(old(d2)+old(d1)/10)%256}
    >>>
    {requires p=W+26 d2<=10 @W+27:W+28=0 modifies d2 d3}
    [->+>+<<]>>[-<<+>>]<----------
    >+<[[-]>-<]>[-<<[-]>>>+<]<<
    {ensures p=W+26 d2=old(d2)%10 d3=(old(d3)+old(d2)/10)%256}
    >>>
    {requires p=W+29 d3<=10 @W+30:W+31=0 modifies d3 d4}
    [->+>+<<]>>[-<<+>>]<----------
    >+<[[-]>-<]>[-<<[-]>>>+<]<<
    {ensures p=W+29 d3=old(d3)%10 d4=(old(d4)+old(d3)/10)%256}
    <<<<<<<<<
    {ensures p=W+20 d0+10*d1+100*d2+1000*d3+10000*d4=old(d0)+10*old(d1)+100*old(d2)+1000*old(d3)+10000*old(d4)+1 d0<=9 d1<=9 d2<=9 d3<=9 d4<=9 @W+21:W+22=0 @W+24:W+25=0 @W+27:W+28=0 @W+30:W+31=0}
    <*10
  ]
  >*8                              // cont
  {ensures p=W+18 cont<=1 t=0 u=0 f=0 e=0 d0<=9 d1<=9 d2<=9 d3<=9 d4<=9 @W+21:W+22=0 @W+24:W+25=0 @W+27:W+28=0 @W+30:W+31=0 ((old(al)+256*old(ah))!=0)<=((cont=1)+((al+256*ah)+1=(old(al)+256*old(ah)))+((d0+10*d1+100*d2+1000*d3+10000*d4)=old(d0+10*d1+100*d2+1000*d3+10000*d4)+1)=3) ((old(al)+256*old(ah))=0)<=((cont=0)+((d0+10*d1+100*d2+1000*d3+10000*d4)=old(d0+10*d1+100*d2+1000*d3+10000*d4))=2)}
]
<*18
{ensures p=W (d0+10*d1+100*d2+1000*d3+10000*d4)=(old(al)+256*old(ah)) d0<=9 d1<=9 d2<=9 d3<=9 d4<=9 @W+21:W+22=0 @W+24:W+25=0 @W+27:W+28=0 @W+30:W+31=0 t=0 u=0 f=0 e=0 cont=0}
{ensures p=W bl=0 bh=0 (d0+10*d1+100*d2+1000*d3+10000*d4)<=((old(al)+256*old(ah))>(old(bl)+256*old(bh)))*(old(al)+256*old(ah))+((old(al)+256*old(ah))<=(old(bl)+256*old(bh)))*(old(bl)+256*old(bh)) ((d0+10*d1+100*d2+1000*d3+10000*d4)=0)=((old(al)+256*old(ah))+(old(bl)+256*old(bh))=0) d0<=9 d1<=9 d2<=9 d3<=9 d4<=9}
// print the digits from d4 down to d1, skipping leading zeros
>*32                               // p = d4
[->+>+<<]>>[-<<+>>]<[[-]>>[-]+<<]>>[-<<+>+>]<[->+<]<[[-]<++++++++++++++++++++++++++++++++++++++++++++++++.[-]>]<
<<<                                // p = d3
[->+>+<<]>>[-<<+>>]<[[-]>*5[-]+<*5]>*5[-<*5+>+>*4]<*4[->*4+<*4]<[[-]<++++++++++++++++++++++++++++++++++++++++++++++++.[-]>]<
<<<                                // p = d2
[->+>+<<]>>[-<<+>>]<[[-]>*8[-]+<*8]>*8[-<*8+>+>*7]<*7[->*7+<*7]<[[-]<++++++++++++++++++++++++++++++++++++++++++++++++.[-]>]<
<<<                                // p = d1
[->+>+<<]>>[-<<+>>]<[[-]>*11[-]+<*11]>*11[-<*11+>+>*10]<*10[->*10+<*10]<[[-]<++++++++++++++++++++++++++++++++++++++++++++++++.[-]>]<
<<<                                // p = d0, always printed
++++++++++++++++++++++++++++++++++++++++++++++++.[-]
++++++++++.[-]
