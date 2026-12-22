// Print a parsed byte: "ERR\n" when the flag f is set, else its two hex digits
// and a newline. The pointer starts and ends on P+7 (the token's end in hexnums.bf).
//
//   before: a 0 f 0 0 ... 0       after: every cell of P..P+24 is 0
//
// The hex digits are always computed (from whatever a holds), and only the
// printing depends on f: with the hex contract inside the if-shaped loop, the
// SMT proof of this contract fails although the code is right (repro/
// inner-contract-in-if.bf), so the contract stays outside every loop.
//
// Two contracts on the same code: the inner one says how many bytes are
// printed (`out`), which only the exhaustive method can check; the outer one
// leaves `out` out, so that an SMT proof of a caller can use it as a summary.
{layout X: a=0 hi=11 lo=19}
{requires mark P=p-7 @P+2<=1 @P+1=0 @P+3:P+24=0 modifies @P:P+24}
{requires p=P+7 @P+2<=1 @P+1=0 @P+3:P+24=0 modifies @P:P+24}
<<<<<[->*21+<*21]                    // f (P+2) to P+23
<<                                   // p = P
{requires mark X @X+1:X+22=0 modifies @X:X+22}
>>++++++++++++++++<<                 // X+2 = 16
{requires p=X @X+1=0 @X+2=16 @X+3:X+6=0 modifies @X:X+4}
[->+>-[>+>>]>[+[-<+>]>+>>]<<<<<<]    // divmod a by 16
{ensures p=X @X=0 @X+1=old(@X) @X+4=old(@X)/16 @X+3=old(@X)%16 @X+2=16-@X+3}
>[-]>[-]                             // clear the copy of a and 16-r; p = X+2
>>[->>>>+<<<<]                       // X+4 (a/16) to X+8
<[->>>>>>>>>>>>>+<<<<<<<<<<<<<]      // X+3 (a%16) to X+16
>>>>>                                // p = X+8
{requires mark N @N<=15 @N+1:N+6=0 modifies @N:N+6}
>>++++++++++<<
{requires p=N @N+1=0 @N+2=10 @N+3:N+6=0 @N<=15 modifies @N:N+4}
[->+>-[>+>>]>[+[-<+>]>+>>]<<<<<<]
{ensures p=N @N=0 @N+1=old(@N) @N+4=old(@N)/10 @N+3=old(@N)%10 @N+2=10-@N+3}
>[-]>[-]>>[-<+++++++++++++++++>]<++++++++++++++++++++++++++++++++++++++++++++++++<<<
{ensures p=N @N+3=old(@N)+48+7*(old(@N)>=10) @N:N+2=0 @N+4:N+6=0}
>>>>>>>>                             // p = X+16
{requires mark N @N<=15 @N+1:N+6=0 modifies @N:N+6}
>>++++++++++<<
{requires p=N @N+1=0 @N+2=10 @N+3:N+6=0 @N<=15 modifies @N:N+4}
[->+>-[>+>>]>[+[-<+>]>+>>]<<<<<<]
{ensures p=N @N=0 @N+1=old(@N) @N+4=old(@N)/10 @N+3=old(@N)%10 @N+2=10-@N+3}
>[-]>[-]>>[-<+++++++++++++++++>]<++++++++++++++++++++++++++++++++++++++++++++++++<<<
{ensures p=N @N+3=old(@N)+48+7*(old(@N)>=10) @N:N+2=0 @N+4:N+6=0}
<<<<<<<<<<<<<<<<                     // p = X
{ensures p=X hi=old(a)/16+48+7*(old(a)/16>=10) lo=old(a)%16+48+7*(old(a)%16>=10) @X:X+10=0 @X+12:X+18=0 @X+20:X+22=0}
>*24+                                // g = P+24 = 1 (else flag)
<[->-<*15+*69.+*13..[-]+*10.[-]>*14] // if f: g = 0, print "ERR\n" from P+9
>[-<*13.>*8.>+*10.[-]>*4]            // if g: print hi, lo and a newline
<*13[-]>*8[-]                        // clear hi and lo
<*12                                 // p = P+7
{ensures p=P+7 @P:P+24=0 out=old(out)+3+old(@P+2)}
{ensures p=P+7 @P:P+24=0}
