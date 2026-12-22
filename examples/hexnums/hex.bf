// A byte as two hex digits: a becomes the characters of a/16 (at X+11) and
// a%16 (at X+19); every other cell of X..X+22 ends at 0.
//
// divmod by 16 splits the byte into nibbles; each nibble goes to its own
// 7-cell frame and through the nibble routine (divmod by 10 + '0' + 17q).
{layout X: a=0 hi=11 lo=19}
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
