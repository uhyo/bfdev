// Hello World
// Layout: @0 outer counter, @1 inner counter, @2..@5 letters, @6 helper
++++++++                // @0 = 8
[
  >++++                 // @1 = 4
  [>++>+++>+++>+<<<<-]  // add 2,3,3,1 to @2..@5, four times
  >+>+>->>+             // @2+1 @3+1 @4-1 @6+1
  [<]                   // walk back to the first zero cell (@1)
  {p=1}
  <-                    // @0 -= 1
]
{p=0 @2=72 @3=104 @4=88 @5=32 @6=8}
>>.                     // H
>---.                   // e
+++++++..+++.           // l l o
>>.                     // space
<-.                     // W
<.+++.------.--------.  // o r l d
>>+.                    // !
>++.                    // newline
