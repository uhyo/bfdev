// Read one byte and print its value in decimal, then a newline.
//
// Layout
//   @0 n        @1 scratch  @2 10       @3 ones
//   @4 n/10     @5 scratch  @6 10       @7 tens
//   @8 hundreds @9 tmp      @10 flag (hundreds printed)
,                                   // @0 = n
>>++++++++++<<                      // @2 = 10
// divmod: >n 0 d  becomes  >0 n d-n%d n%d n/d
[->+>-[>+>>]>[+[-<+>]>+>>]<<<<<<]
{p=0 @3<10 @1=@4*10+@3 @2+@3=10}     // n = 10*(n/10) + n%10
>>>>                                // p=4: n/10
>>++++++++++<<                      // @6 = 10
[->+>-[>+>>]>[+[-<+>]>+>>]<<<<<<]   // divmod n/10 by 10
{p=4 @7<10 @8<3 @5=@8*10+@7}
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
