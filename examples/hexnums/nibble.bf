// One hex digit: a nibble n (0..15) becomes its character '0'..'9' or 'A'..'F'.
//
//   before: n 0 0 0 0 0 0      after: 0 0 0 ch 0 0 0
//
// divmod by 10 gives q = n/10 (0 or 1) and r = n%10; ch = '0' + r + 17q,
// since 'A' - '0' = 17.
{layout N: n=0 ch=3}
{requires mark N n<=15 @N+1:N+6=0 modifies @N:N+6}
>>++++++++++<<                       // N+2 = 10
{requires p=N @N+1=0 @N+2=10 @N+3:N+6=0 @N<=15 modifies @N:N+4}
[->+>-[>+>>]>[+[-<+>]>+>>]<<<<<<]    // divmod n by 10
{ensures p=N @N=0 @N+1=old(@N) @N+4=old(@N)/10 @N+3=old(@N)%10 @N+2=10-@N+3}
>[-]>[-]>>                           // clear the copy of n and 10-r; p = N+4: q
[-<+++++++++++++++++>]               // r + 17q
<++++++++++++++++++++++++++++++++++++++++++++++++   // + '0'
<<<
{ensures p=N ch=old(n)+48+7*(old(n)>=10) @N:N+2=0 @N+4:N+6=0}
