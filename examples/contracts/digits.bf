// The three decimal digits of a byte: n 0 0 ... becomes the digits in D+8 (hundreds),
// D+7 (tens) and D+3 (ones).
//
// Each divmod has its own contract, proved by running all of its inputs: its
// inner loops move the pointer, which the solver cannot follow. The outer
// contract is proved by the solver, which uses the two inner contracts in place
// of their code.
{layout D: n=0 ones=3 tens=7 hundreds=8}
{requires mark D @D+1:D+10=0 modifies @D:D+10}
>>++++++++++<<                      // D+2 = 10
{requires p=D @D+1=0 @D+2=10 @D+3:D+6=0 modifies @D:D+4}
[->+>-[>+>>]>[+[-<+>]>+>>]<<<<<<]   // divmod n by 10
{ensures p=D @D=0 @D+1=old(@D) @D+4=old(@D)/10 @D+3=old(@D)%10 @D+2=10-@D+3}
>>>>>>++++++++++<<                  // D+6 = 10; p = D+4: n/10
{requires p=D+4 @D+5=0 @D+6=10 @D+7:D+10=0 @D+4<=25 modifies @D+4:D+8}
[->+>-[>+>>]>[+[-<+>]>+>>]<<<<<<]   // divmod n/10 by 10
{ensures p=D+4 @D+5=old(@D+4) @D+8=old(@D+4)/10 @D+7=old(@D+4)%10}
<<<<
{ensures p=D ones=old(n)%10 tens=old(n)/10%10 hundreds=old(n)/100}
