// Read two digits and print their sum (when it is below 10).
// This version has a bug on purpose; see README "Debugging walkthrough".
,                       // @0 = first digit char
>,                      // @1 = second digit char
>+++++                  // @2 = loop counter
[<-------->-]           // subtract 48 from @1 (counter * 8)
{p=2 @1<10}             // @1 should now be a number 0..9
<[-<+>]                 // add @1 to @0
<.                      // print the sum digit
