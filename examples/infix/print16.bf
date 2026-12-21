// fragment: print the 16-bit value at @1 in decimal plus newline; @0 is the 0 sentinel
// A copy of the printer inside infix.bf (END case), kept separate for fragment tests.
{config cells=16}
{layout W: n=0 tmp=+1 ten=+2 r=+3 q=+4}
>
{mark W}
>>++++++++++<<                       // ten = 10
[->+>-[>+>>]>[+[-<+>]>+>>]<<<<<<]    // divmod
{p=W tmp=q*10+r r<10}
>[-]>[-]>[-<<<+>>>]<<<+              // n = r+1 (digit marker)
>>>>[-<<<+>>>]<<<                    // q to W+1
{p=W+1}
[
{mark W}
>>++++++++++<<
[->+>-[>+>>]>[+[-<+>]>+>>]<<<<<<]
{p=W tmp=q*10+r r<10}
>[-]>[-]>[-<<<+>>>]<<<+
>>>>[-<<<+>>>]<<<
{p=W+1}
]
<[+++++++++++++++++++++++++++++++++++++++++++++++.[-]<]
++++++++++.[-]
