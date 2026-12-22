// One step of reading a token, after `,` has put the character c in cell C.
//
// A separator (0 = end of input, tab, newline, CR, space) ends the token: c is
// cleared and the pointer stays on C. Anything else is kept and the pointer moves
// to C+1, which is set to 1 so that the read loop goes round once more.
// End of input is remembered as e = 1 in C+30, out of the way of later work.
{layout C: ch=0 t=1 w=4 nw=6 e=30}
{requires mark C @C+1:C+7=0 e=0 modifies @C:C+7 e}
{requires p=C @C+1:C+7=0 e=0 modifies @C+1:C+7 e}
[->+>+<<]>>[-<<+>>]<                 // t = c (via C+2); p = C+1
>+<[>-]>[->>+>*26+<*27]<<            // if t = 0: w = 1, e = 1
---------  >+<[>-]>[->>+<]<<        // if t = 9: w = 1
-          >+<[>-]>[->>+<]<<        // if t = 10
---        >+<[>-]>[->>+<]<<        // if t = 13
-*19       >+<[>-]>[->>+<]<<        // if t = 32
[-]<                                 // p = C
{ensures p=C ch=old(ch) w=(ch=0)+(ch=9)+(ch=10)+(ch=13)+(ch=32) e=(ch=0) @C+1:C+3=0 @C+5:C+7=0}
>>>>>>+<<                            // nw = 1; p = C+4: w
[-<<<<[-]>>>>>>-<<]                  // if w: clear c and nw
>>[-<<<<<+>>>>>>{c=0}]               // if nw: C+1 = 1; ends on C+7 (0)
<<<<<<                               // p = C (separator) or C+1 (keep going)
{ensures (p=C)<=(ch=0) (p=C)<=(old(ch)*(old(ch)-9)*(old(ch)-10)*(old(ch)-13)*(old(ch)-32)=0) (p=C+1)<=(old(ch)*(old(ch)-9)*(old(ch)-10)*(old(ch)-13)*(old(ch)-32)!=0) (p=C+1)<=(ch=old(ch)) (p=C+1)<=(@C+1=1) (p=C)+(p=C+1)=1 e=(old(ch)=0) @C+2:C+7=0}
