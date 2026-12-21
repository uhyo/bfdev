// brackets: read one line of round, square, curly and angle brackets; print YES if balanced and properly nested, else NO
// Stack of bracket types grows to the right; cell 0 is the bottom sentinel (0 = empty).
// Types: round = 1   square = 2   curly = 3   angle = 4   any other char = closer of type 7 (always an error)
//
// Frame G = the loop flag "go", just right of the stack top T.
// A push moves G right by one; a pop moves it left by one.
// On a mismatch: T = 1 (nonzero) and go = 0, so the loop ends and the final test says NO.
{layout G: T=-1 go=0 ch=+1 e=+2 k=+3 op=+4 cl=+5 t1=+6 eq=+7 Pu=+8 z=+9 Po=+10}
>+                      // G at cell 1; T = cell 0 = 0 (empty stack)
[                       // main loop: one char per iteration
{mark G}{go=1 @G+1:G+11=0}
>,                      // read c
>+<                     // e = 1 (no case taken yet)
[                       // c != 0 (not EOF)
 ----------
 [                      // c != 10 (not newline)
  ------------------------------
  [                     // c != 40 (not open paren)
   -
   [                    // c != 41 (not close paren)
    -------------------
    [                   // c != 60 (not open angle)
     --
     [                  // c != 62 (not close angle)
      -----------------------------
      [                 // c != 91 (not open square)
       --
       [                // c != 93 (not close square)
        ------------------------------
        [               // c != 123 (not open curly)
         --
         [              // c != 125: invalid char = closer of type 7
          [-]>->+++++++>>+<<<<
         {p=G+1}]
         >[             // CLOSE CURLY
          >+++>>+<<<-
         {p=G+2 c=0}]<
        ]
        >[              // OPEN CURLY
         >+++>+<<-
        {p=G+2 c=0}]<
       ]
       >[               // CLOSE SQUARE
        >++>>+<<<-
       {p=G+2 c=0}]<
      ]
      >[                // OPEN SQUARE
       >++>+<<-
      {p=G+2 c=0}]<
     ]
     >[                 // CLOSE ANGLE
      >++++>>+<<<-
     {p=G+2 c=0}]<
    ]
    >[                  // OPEN ANGLE
     >++++>+<<-
    {p=G+2 c=0}]<
   ]
   >[                   // CLOSE PAREN
    >+>>+<<<-
   {p=G+2 c=0}]<
  ]
  >[                    // OPEN PAREN
   >+>+<<-
  {p=G+2 c=0}]<
 ]
 >[                     // NEWLINE: stop
  <<->>-
 {p=G+2 c=0}]<
]
>[                      // EOF: stop
 <<->>-
{p=G+2 c=0}]<
{p=G+1 c=0 e=0 k<=7 op<=1 cl<=1 op+cl<=1}
>>>                     // at op
[-                      // OPENER: push k
 <<<<-                  // go = 0
 >>>[-<<<+>>>]          // k becomes the new top (at G)
 <<+                    // new go at G+1
 >>>>>>>+               // Pu = 1
 <<<<
{p=G+4}]
>                       // at cl
[-                      // CLOSER: compare T with k
 <<<<<<[->>>>>>>+>+<<<<<<<<]       // copy T to t1 and eq
 >>>>>>>>[-<<<<<<<<+>>>>>>>>]      // restore T from eq
 <<<<[->>>-<<<]                    // t1 = T - k
 >>>>+<                            // eq = 1; at t1
 [[-]>-<<<<<<<<[-]+>->>>>>>]       // MISMATCH: eq = 0; T = 1; go = 0
 >[-<<<<<<<<[-]+>->>>>>>>>>>+<<<]  // MATCH: pop; T becomes the new go; go = 0; Po = 1
 <<
{p=G+5}]
>>>                     // at Pu
{p=G+8 @G+3:G+7=0 z=0 Pu<=1 Po<=1 Pu+Po<=1}
[->]>>[-<]              // push: end at G+11; pop: at G+9; neither: at G+10
<<<<<<<<<<              // now at the new G
{p>=G-1 p<=G+1}
]
// end: at G with go = 0; T (G-1) is 0 iff the stack is empty and nothing went wrong
+>+<<                   // at T; yes flag at G; no flag at G+1
[[-]>-<]                // T != 0: yes = 0
>[->-<                  // YES
 >>++++++++[->+++++++++++<]>+.     // Y (89)
 --------------------.             // E (69)
 ++++++++++++++.                   // S (83)
 [-]++++++++++.[-]<<<
]
>[-                     // NO
 >++++++++[->++++++++++<]>--.      // N (78)
 +.                                // O (79)
 [-]++++++++++.[-]<<
]
