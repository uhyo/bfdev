// Parse a zero-terminated decimal string into a byte with an overflow flag.
//
//   before: 0 0 0 0 0 0 0 '1' '2' '3' 0        (frame S-7..S-1, string at S)
//   after:  0 0 0 ... 0 a 0 f 0 0 0 0 0        (frame now ends just before the
//                                               terminator; a = value % 256,
//                                               f = 1 if the value is over 255)
//
// The 7-cell frame (a d f r t z k) eats the string from the left: each pass
// moves the next character into d, turns it into a digit, runs mul10add, and
// shifts a and f one cell right, so the next character is again at frame+7.
{requires mark S @S-7:S-1=0 @S:next0(S)-1>=48 @S:next0(S)-1<=57 modifies @S-7:next0(S)}
[{invariant p>=S p<=old(next0(S)) @S-7:p-8=0 @(p-6)=0 @(p-5)<=1 @p-4:p-1=0 @p:old(next0(S))-1>=48 @p:old(next0(S))-1<=57 @(old(next0(S)))=0 decreases old(next0(S))-p}
  [-<<<<<<+>>>>>>]                   // character to d
  <<<<<<------------------------------------------------   // d = digit
  <                                  // p = frame start
  {requires mark W @W+1<=9 @W+2<=1 @W+3:W+6=0 modifies @W:W+6}
  [->>>>>>++++++++++[-<<<+>+<[>-]>[-<<+>>>]>]<<<<<<]
  >[->>+>+<[>-]>[-<<+>>>]<<<<]<
  >>[[-]>>+<<]>>[-<<+>>]<<
  >[-<<<+>>>]<<<
  {ensures p=W @W=(old(@W)*10+old(@W+1))%256 @W+1=0 @W+2=((old(@W+2)+(old(@W)*10+old(@W+1)>255))>0) @W+3:W+6=0}
  >>[->+<]<<[->+<]                   // f one right, then a one right
  >>>>>>>>                           // p = new frame + 7: next character
]
{ensures p=old(next0(S)) @(old(next0(S)))=0 @S-7:p-8=0 @(p-6)=0 @(p-5)<=1 @p-4:p-1=0}
