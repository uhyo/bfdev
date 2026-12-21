// infix.bf: evaluate one arithmetic expression in ordinary infix notation
//
// Input:  non-negative decimal integers, binary + - * and parentheses, no spaces,
//         ended by a newline or EOF; for example 2+3*(4-1)
// Output: the value in decimal and a newline; for example 11
// Cells are 16 bits. Values stay in 0..65535 (wrapping would still be right mod 65536).
//
// Approach: one frame of 17 cells per open parenthesis level (a stack that grows right).
// A frame evaluates  S (+|-) T  where T is the product of the factors seen so far:
//   * a digit:          F = F*10 + d                       (F = factor being read)
//   * any operator:     T = T*F and F = 0                  (the factor is complete)
//   * plus/minus/close/end: S = S +- T (by the pending sub flag) and T = 0
//   * plus/minus:       T = 1 and sub = (operator is minus)
//   * open paren:       push a fresh frame (S=0 T=1) to the right
//   * close paren:      move S into the parent's F and pop the frame
//   * newline/EOF:      print S and stop
// Every operator follows a complete factor (a number or a closing paren), so the
// "T = T*F" step can run on every operator without special cases.
//
// The main loop reads one char per iteration. Dispatch (a chain of nested ifs, as in
// brackets.bf) only sets flags; the actions then run in a fixed order, and the frame
// move (push or pop) comes last so that the loop ends on the go cell of the new frame.
//
// Frame G (17 cells), relative to the go cell:
//   go=0   1 while the frame is live (the main loop's condition)
//   S=+1   sum so far          sub=+2  pending operator is minus
//   T=+3   product so far      F=+4    factor being read
//   R=+5   product scratch     t=+6    scratch
//   ch=+7  input char          e=+8    dispatch else flag
//   flags: fD=+9 (digit, holds d+1)  fO=+10 (operator: T=T*F)  fF=+11 (S=S+-T)
//          fA=+12 (plus/minus: T=1)  fS=+13 (it was minus)       fC=+14 (close)
//          fP=+15 (open)             fE=+16 (end)
// The printer at the end uses cells from G+17 on (G+17 is its 0 sentinel).
{config cells=16}
{layout G: go=0 S=+1 sub=+2 T=+3 F=+4 R=+5 t=+6 ch=+7 e=+8 fD=+9 fO=+10 fF=+11 fA=+12 fS=+13 fC=+14 fP=+15 fE=+16}
{layout W: n=0 dq=+1 ten=+2 rem=+3 quo=+4}

+>>>+<<<                // top frame at 0: go = 1  T = 1
[                       // main loop: one char per iteration
{mark G}
{p%17=0 go=1 sub<=1 @G+5:G+16=0}         // frames sit at multiples of 17
>>>>>>>,                // ch = next char
>+<                     // e = 1
// ---- dispatch: only sets flags ----
[                       // ch != 0 (not EOF)
 ----------
 [                      // ch != 10 (not newline)
  ------------------------------
  [                     // ch != 40 (not open paren)
   -
   [                    // ch != 41 (not close paren)
    -
    [                   // ch != 42 (not star)
     -
     [                  // ch != 43 (not plus)
      --
      [                 // ch != 45 (not minus): a digit; ch = char minus 45
       ---              // ch = digit value d
       [->>+<<]>>+<<    // fD = d + 1
       >-<              // e = 0
      {p=G+7 c=0}]
      >[                // MINUS: fO fF fA fS
       >>+>+>+>+<<<<<-
      {p=G+8 c=0}]<
     ]
     >[                 // PLUS: fO fF fA
      >>+>+>+<<<<-
     {p=G+8 c=0}]<
    ]
    >[                  // STAR: fO
     >>+<<-
    {p=G+8 c=0}]<
   ]
   >[                   // CLOSE PAREN: fO fF fC
    >>+>+>>>+<<<<<<-
   {p=G+8 c=0}]<
  ]
  >[                    // OPEN PAREN: fP
   >>>>>>>+<<<<<<<-
  {p=G+8 c=0}]<
 ]
 >[                     // NEWLINE: fO fF fE
  >>+>+>>>>>+<<<<<<<<-
 {p=G+8 c=0}]<
]
>[                      // EOF: fO fF fE
 >>+>+>>>>>+<<<<<<<<-
{p=G+8 c=0}]<
{p=G+7 ch=0 e=0 fD<=10 fO<=1 fP<=1 fD*fO=0 fD*fP=0 fO*fP=0 fF<=fO fA<=fF fS<=fA fC+fE+fA<=fF}
// ---- actions, in order ----
>>                      // fD
[-                      // DIGIT: F = F*10 + d
 <<<<<[->>++++++++++<<] // F to t times 10
 >>[-<<+>>]             // t back to F
 >>>[-<<<<<+>>>>>]      // fD (now d) added to F
{p=G+9}]
>                       // fO
[-                      // OPERATOR: T = T*F and F = 0
 <<<<<<                 // F
 [-<[->>+>+<<<]>>>[-<<<+>>>]<<]   // R += T, F times (T kept via t)
 <[-]>>[-<<+>>]         // T = R
 >>>>>                  // back to fO
{p=G+10 F=0 R=0 t=0}]
>                       // fF
[-                      // FINALIZE: S = S +- T and T = 0
 <<<<<+                 // t = 1 (else flag)
 <<<<[->[-<<->>]>>>-<<<<]         // if sub: S -= T; t = 0
 >>>>[-<<<[-<<+>>]>>>]  // else: S += T
 >>>>>                  // back to fF
{p=G+11 T=0 sub=0 t=0}]
>                       // fA
[-                      // PLUS or MINUS: T = 1 and sub = fS
 <<<<<<<<<+             // T = 1
 >>>>>>>>>>[-<<<<<<<<<<<+>>>>>>>>>>>]   // fS moved to sub
 <                      // back to fA
{p=G+12 T=1 sub<=1}]
>>>>                    // fE
[-                      // END: print S and stop
 <<<<<<<<<<<<<<<<-      // go = 0
 >[->>>>>>>>>>>>>>>>>+<<<<<<<<<<<<<<<<<]   // S moved to G+18
 >>>>>>>>>>>>>>>>>      // G+18 = printer cell n (G+17 stays 0 as the sentinel)
 {p=G+18 @G+17=0 @G+19:G+24=0}
 // printer: push digits (as d+1) to the right by repeated divmod 10, then print back
 {mark W}
 >>++++++++++<<                         // ten = 10
 [->+>-[>+>>]>[+[-<+>]>+>>]<<<<<<]      // divmod: dq = n  ten = 10-r  rem = r  quo = q
 {p=W dq=quo*10+rem rem<10}
 >[-]>[-]>[-<<<+>>>]<<<+                // n = r+1 (digit marker)
 >>>>[-<<<+>>>]<<<                      // quo moves to W+1: the next n
 {p=W+1}
 [                                      // while the quotient is not 0
  {mark W}
  >>++++++++++<<
  [->+>-[>+>>]>[+[-<+>]>+>>]<<<<<<]
  {p=W dq=quo*10+rem rem<10}
  >[-]>[-]>[-<<<+>>>]<<<+
  >>>>[-<<<+>>>]<<<
  {p=W+1}
 ]
 <[+++++++++++++++++++++++++++++++++++++++++++++++.[-]<]  // print digits back to the sentinel
 {p=G+17}
 ++++++++++.[-]         // newline
 <                      // back to fE
]
<                       // fP
[-                      // OPEN: push a fresh frame at G+17
 >>+                    // child go
 >>>+                   // child T = 1
 >>>>>>>>>>>>           // child fP (0) ends the if
{p=G+32}]
{p%17=15}               // at fP of the frame we are in now (parent or new child)
<                       // fC (of whichever frame we are in now)
[-                      // CLOSE: S into the parent's F and pop
 <<<<<<<<<<<<<          // S
 {p=G+1 F=0 T=0 sub=0 @G-17=1 @G-13=0}  // this frame is done; the parent is live and waits for a factor
 [-<<<<<<<<<<<<<<+>>>>>>>>>>>>>>]       // S moved to parent F (G-13)
 <-                     // go = 0
 <<<                    // parent fC (0) ends the if
{p=G-3}]
{p%17=14 @-14+out>=1}   // at fC of the frame we are in now; its go is 1 unless END has printed
<<<<<<<<<<<<<<          // go of the current frame
]
