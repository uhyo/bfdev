// RPN calculator: tokens separated by single spaces; ends at newline or EOF
// Operators + - *; values 0..65535 (16 bit cells)
//
// Frame (moves with the stack): F is the loop flag just right of the stack top
//   F-2 S (second)   F-1 T (top)   F flag=1   F+1 N (inside a number)
//   F+2 c (char)     F+3 e (switch else flag) F+4 a/h   F+5 b/g
//   F+6 Pu (push shift)   F+7 always 0   F+8 Po (pop shift)
// Push moves the frame right by 1; an operator moves it left by 1
{config cells=16}
{layout F: S=-2 T=-1 flag=0 N=+1 ch=+2 e=+3 a=+4 b=+5 Pu=+6 z=+7 Po=+8}
>>+                     // cell0 dummy S; cell1 dummy T; F at cell 2
[                       // main loop: one input char per iteration
{mark F}{c=1 @F+2:F+8=0 N<=1}   // frame clean at the top of each iteration
>>,                     // read c at F+2
>+<                     // e = 1
[                       // c != 0 (not EOF)
 ----------
 [                      // c != 10 (not newline)
  ----------------------
  [                     // c != 32 (not space)
   ----------
   [                    // c != 42 (not star)
    -
    [                   // c != 43 (not plus)
     --
     [                  // c != 45 (not minus): a digit
      ---               // c = digit value d
      // DIGIT case at c
      >-<               // e = 0
      >>>+<<<           // g = 1 (else flag: not inside a number)
      <[->>>+<<<]       // move N to h
      >>>
      [-                // inside a number: T = T*10 + d
       <<<+>>>          // restore N
       >-<              // g = 0
       <<<<<[->>>>+<<<<]>>>>   // T to e
       [-<<<<++++++++++>>>>]   // T = 10 * e
       <[-<<<+>>>]      // T += d
       >>
      ]
      >                 // at g
      [-                // new number: push d
       <<<<<-           // F = 0
       >>[-<<+>>]       // F = d (old F becomes new T)
       <+               // N = 1 (becomes the new flag)
       >>>>>+           // Pu = 1
       <
      ]
      <<<               // back at c (now 0)
      {p=F+2 c=0 @F+3:F+5=0}
     ]
     >[                 // MINUS case at e
      <<<<[-<->]+>->>>>>>>>+<<<<<-
     {p=F+3 c=0}]<   // case body must end at e with e=0
    ]
    >[                  // PLUS case at e
     <<<<[-<+>]+>->>>>>>>>+<<<<<-
    {p=F+3 c=0}]<   // case body must end at e with e=0
   ]
   >[                   // STAR case at e
    <<<<<[->>>>>>+<<<<<<]>>>>>>   // S to a
    [-<<<<<[-<+>>>>>>>+<<<<<<]>>>>>>[-<<<<<<+>>>>>>]<]  // S += T (a times) keeping T via b
    <<<<<[-]+>->>>>>>>>+<<<<<-
   {p=F+3 c=0}]<   // case body must end at e with e=0
  ]
  >[                    // SPACE case at e
   <<[-]>>-
  {p=F+3 c=0}]<   // case body must end at e with e=0
 ]
 >[                     // NEWLINE case at e
  <<<->>>-
 {p=F+3 c=0}]<   // case body must end at e with e=0
]
>[                      // EOF case at e
 <<<->>>-
{p=F+3 c=0}]<   // case body must end at e with e=0
// shift the frame; pointer at c (F+2)
{p=F+2 @F+2:F+5=0 z=0 Pu<=1 Po<=1}
>>>>[{mark Shift}[-]<<<<+>>>>>]     // if Pu: new N (F+2) = 1; move right by one
>>[[-]<]                // if Po: move left by one
<<<<<<<<                // now at the new F
{p>=F-1 p<=F+1 @+2:+8=0}            // new frame is clean except N (1 while inside a number)
]
// end: pointer at F (0); T at F-1
>[-]<                   // clear N
<[->>+<<]>>             // move T to F+1 (k0); F is the 0 left of it
// decimal printer (see print.bf)
>>++++++++++<<
[->+>-[>+>>]>[+[-<+>]>+>>]<<<<<<]
>[-]>[-]>+>
[
  >>++++++++++<<
  [->+>-[>+>>]>[+[-<+>]>+>>]<<<<<<]
  >[-]>[-]>+>
]
<
[{mark Digit}>++++++[-<++++++++>]<-.[-]<<<<]
++++++++++.[-]
