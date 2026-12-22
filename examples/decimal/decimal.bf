// Read one byte and print its value in decimal, then a newline.
//
// Layout
//   @0 n        @1 scratch  @2 10       @3 ones
//   @4 n/10     @5 scratch  @6 10       @7 tens
//   @8 hundreds @9 tmp      @10 flag (hundreds printed)
,                                   // @0 = n
>>++++++++++<<                      // @2 = 10
// divmod: >n 0 d  becomes  >0 n d-n%d n%d n/d
// The contract is proved for all 256 values of n by `bfdev prove`.
{requires p=0 @1=0 @2=10 @3:6=0 modifies @0:4}
[->+>-[>+>>]>[+[-<+>]>+>>]<<<<<<]
{ensures p=0 @0=0 @1=old(@0) @4=old(@0)/10 @3=old(@0)%10 @2=10-@3}
>>>>                                // p=4: n/10
>>++++++++++<<                      // @6 = 10
{requires p=4 @5=0 @6=10 @7:10=0 @4<=25 modifies @4:8}
[->+>-[>+>>]>[+[-<+>]>+>>]<<<<<<]   // divmod n/10 by 10
{ensures p=4 @5=old(@4) @8=old(@4)/10 @7=old(@4)%10 @8<3}
>>>>                                // p=8: hundreds
[                                   // if hundreds != 0
  >>+<<                             // flag = 1
  ++++++++++++++++++++++++++++++++++++++++++++++++.
  [-]
]
<                                   // p=7: tens
[->+>+<<]>[-<+>]                    // copy tens to @9 (via @8); p=8
>>[-<+>]<                           // add flag to @9; p=9
[                                   // if tens != 0 or hundreds printed
  [-]
  <<++++++++++++++++++++++++++++++++++++++++++++++++.>>
]
{p=9}
<<<<<<                              // p=3: ones
++++++++++++++++++++++++++++++++++++++++++++++++.
[-]++++++++++.                      // newline
