// life: Conway's Game of Life on a torus (both edges wrap)
// Input:  "W H G" in decimal (1 <= W H <= 40 and 0 <= G <= 200) then H lines of W chars
//         ('#' alive and '.' dead) each ended by a newline
// Output: the grid after G generations in the same format
//
// Approach
//   The grid is a 2D array with FIXED strides: one 5-cell record per grid cell and one
//   210-cell row (42 records) per grid row, so every neighbour is at a constant offset
//   and the 8-neighbour code is straight-line BF.  Around the W x H grid there is a ring
//   of ghost records (column -1 and column W; row -1 and row H).
//   One generation:
//     1 DISTRIBUTE: every live cell adds 1 to the n of the 9 records around it (itself
//       included), ghost records too.  So n is the 9-sum of the 3x3 block.
//     2 HFOLD: in rows -1..H the ghost column n values are carried along the row and added
//       to the opposite edge (column W into column 0; column -1 into column W-1).
//     3 VFOLD: in columns 0..W-1 the ghost row n values are carried up or down the column
//       (row H into row 0; row -1 into row H-1).  Corners went through HFOLD first, so
//       (W,H) ends in (0,0) as it should.  Now every real n is the torus 9-sum.
//     4 UPDATE: new a = (n = 3) or (n - a = 3), i.e. birth on 3 and survival on 2 or 3.
//   The grid shape is learnt from the input lines (W from the first newline), H from the
//   header; W from the header is read and dropped.
//
// Tape
//   @213..@219  header: hh (H)  pt  e2  e1  go  ch  g (generations left)
//   @12         Z of the (nonexistent) row -2 record: always 0, stops the upward Z scan
//   record (x,y) for x = -1..40 and y = -1..41 starts at 220 + 210*(y+1) + 5*(x+1)
//   O = 220 is record (-1,-1).
//   One record (offsets from its start):
//     +0 X  1 in columns 0..W-1 of rows -1..H (scans along a row stop on X = 0)
//     +1 Y  1 on real cells only (rows 0..H-1, columns 0..W-1); column walks stop on 0
//     +2 a  alive (0/1) on real cells;  in column -1 it is Z: 1 for rows -1..H (row loops)
//     +3 n  neighbour sum (9-sum) while a generation runs; 0 between generations
//     +4 t  temp; carry of the fold walks; loop flag while reading
//   Mark R is the column -1 record of the row being worked on; mark C is a cell record.

{config cells=8 eof=zero max_steps=4000000000 timeout=60}
{layout hh=213 pt=214 e2=215 e1=216 go=217 ch=218 g=219}
{layout R: rX=0 rY=+1 rZ=+2 rn=+3 rt=+4}
{layout C: X=0 Y=+1 a=+2 n=+3 t=+4}

// ---- parse the header: g = the last number; on a space hh = g and g = 0 ------
>*217+                                 // go = 1
[                                       // one header char per iteration
  {p=217 go=1 ch=0 e1=0 e2=0 pt=0}
  >,                                    // ch
  <<+>>                                 // e1 = 1: end of the header unless ch is a digit or space
  [                                     // ch != EOF
    ----------
    [                                   // ch != newline
      <<-                               // e1 = 0
      <+>>>                             // e2 = 1: a space unless ch is a digit
      ----------------------            // ch minus 32
      [                                 // not a space: a digit
        ----------------                // ch = digit value
        {p=218 ch<10 pt=0}
        >[-<<<<<++++++++++>>>>>]        // pt = 10g
        <<<<<[->>>>>+<<<<<]             // g = 10g
        >>>>[->+<]                      // g += digit
        <<<->>>                         // e2 = 0
      {p=218 c=0}]
      <<<[-<<[-]>>>>>>[-<<<<<<+>>>>>>]<<<<]     // space: hh = g and g = 0
      >>>
    {p=218 c=0}]
  {p=218 c=0}]
  <<[->-<]>                             // end of the header: go = 0
{p=217}]
{p=217 hh>=1 hh<=40 g<=200 @214:218=0}

// ---- read the grid --------------------------------------------------------
// the row counter (rows left) rides in n of the column -1 record, one row down per line
<<<<[->*220+<*220]                    // n of record (-1,0) = H
>*220                                  // at n of record (-1,0) = 433
{p=433}
[                                       // one input line per iteration
  {mark R=p-3}
  {rn>=1 rZ=0 rt=0}
  -[->*210+<*210]                     // rows left minus 1 goes to the next row
  <+                                    // Z = 1
  >>+                                   // t = 1: the char loop flag
  [                                     // one char per iteration: record x = -1 0 1 and so on
    {mark C=p-4}
    {t=1}
    ->>>>>,                             // next record: t = c
    <+>                                 // n = 1: end of line unless c is a cell char
    [                                   // c != EOF
      ----------
      [                                 // c != newline: a cell
        <-<<<+>+>+>>                    // n = 0; X = 1; Y = 1; a = 1
        -------------------------       // c minus 35
        [<<->>[-]]                      // not '#': a = 0
      ]
    ]
    +<[->-<]>                           // t = 1 - n: go on unless the line ended
  {p=C+9}]
  // at t of record (W,y)
  <<<<<<<<<[<<<<<]                      // back to X of column -1
  {p=R}
  >*213                                // n of the next row's column -1 record
{p=R+213}]
// at n of record (-1,H)
{mark R=p-3}
<+                                      // Z of row H
<*207                                  // X of record (0,H-1)
{p=R-205}
[{mark W}>*210+<*205{p=W+5}]          // row H gets the X flags of row H-1
<<<<<[<<<<<]                            // X of record (-1,H-1)
{p=R-210}
>>[<*210]                              // scan up on Z to row -1 (Z still 0 there)
{p=222}
+                                       // Z of row -1
>*213                                  // X of record (0,0)
{p=435}
[{mark W}<*210+>*215{p=W+5}]          // row -1 gets the X flags of row 0
<<<<<[<<<<<]                            // X of record (-1,0)
{p=430}
<*211                                  // at g
{p=219}

// ---- generations ------------------------------------------------------------
[                                       // one generation per iteration
  {p=219 @220:221=0 @223:224=0}
  ->                                    // g minus 1; at O = record (-1,-1)

  // ---- 1 DISTRIBUTE: every live cell adds 1 to the n of the 9 records around it
  >>
  [                                     // rows -1 to H (Z = 1)
    {mark R=p-2}
    >>>                                 // X of record (0,y)
    [                                   // columns 0 to W-1 (X = 1)
      {mark C}
      {a<2 t=0}
      >>[->>+<<]>>                      // t = a; a = 0
      [                                 // live cell
        -<<+>>                          // a back
        <*216+>>>>>+>>>>>+             // row above: n of x-1  x  x+1
        >*200+>>>>>+>>>>>+             // same row
        >*200+>>>>>+>>>>>+             // row below
        <*214
      {p=C+4}]
      >                                 // X of the next record
    {p=C+5}]
    <<<<<[<<<<<]                        // X of column -1
    {p=R}
    >*212                              // Z of the next row
  {p=R+212}]
  // at Z of row H+1
  <*210[<*210]                        // scan up on Z to row -2
  {p=12}
  >*210                                // Z of row -1
  {p=222}

  // ---- 2 HFOLD: rows -1 to H; ghost column n goes to the opposite edge
  [
    {mark R=p-2}
    >[->+<]>                            // t of column -1 = its n
    [                                   // carry it right to column W-1
      >                                 // pointer on X of the record after the carry
      [{mark W}<[->>>>>+<<<<<]>>>>>>{p=W+5}]
      <[-<+>]                           // add to n of record (W-1,y)
      <<<<[<<<<<]
      {p=R}
      >>>>
    {p=R+4}]
    >[>>>>>]                            // X of record (W,y)
    {mark E}
    >>>[->+<]>                          // t of column W = its n
    [                                   // carry it left to column 0
      <<<<<<<<<                         // pointer on X of the record before the carry
      [{mark W}>>>>>>>>>[-<<<<<+>>>>>]<<<<<<<<<<<<<<{p=W-5}]
      {p=R}
      >>>>>>>>>[-<+>]                   // add to n of record (0,y)
      <<<<[>>>>>]
      {p=E}
      >>>>
    {p=E+4}]
    <<<<<<<<<[<<<<<]                    // X of column -1
    {p=R @R+3:R+4=0 @E+3:E+4=0}
    >*212                              // Z of the next row
  {p=R+212}]
  // at Z of row H+1

  // ---- 3a VFOLD up: in row H carry each n up its column to row 0
  <*207                                // X of record (0,H)
  [
    {mark C}
    >>>[->+<]>                          // t = n
    [
      <*213                            // Y of the record above the carry
      [{mark W}>*213[-<*210+>*210]<*423{p=W-210}]
      >*213[-<+>]                      // add to n of record (x,0)
      <<<[>*210]                       // scan down on Y to row H
      {p=C+1}
      >>>
    {p=C+4}]
    >
  {p=C+5}]
  <<<<<[<<<<<]                          // X of record (-1,H)
  {mark R}
  >>[<*210]                            // scan up on Z to row -2
  {p=12}
  >*213                                // X of record (0,-1)
  {p=225}

  // ---- 3b VFOLD down: in row -1 carry each n down its column to row H-1
  [
    {mark C}
    >>>[->+<]>                          // t = n
    [
      >*207                            // Y of the record below the carry
      [{mark W}<*207[->*210+<*210]>*417{p=W+210}]
      <*207[-<+>]                      // add to n of record (x,H-1)
      <<<[<*210]                       // scan up on Y to row -1
      {p=C+1}
      >>>
    {p=C+4}]
    >
  {p=C+5}]
  <<<<<[<<<<<]                          // X of record (-1,-1)
  {p=220}

  // ---- 4 UPDATE: rows -1 to H
  >>
  [
    {mark R=p-2}
    >>>
    [
      {mark C}
      {a<2 n<10 t=0 n>=a}
      >>>                               // at n
      [-[-[-                            // n >= 3: n = d = n - 3
        >+<                             // t = 1
        [<[->-<]>                       // d minus a
          [[-]>-<]                      // still not 0: t = 0
        ]
      ]]]
      <[-]>>[-<<+>>]                    // a = t
      >                                 // update: on to the next record
    {p=C+5}]
    <<<<<[<<<<<]
    {p=R}
    >*212
  {p=R+212}]
  <*210[<*210]
  {p=12}
  >*208
  {p=220}
  <
{p=219}]

// ---- print rows 0 to H-1 -------------------------------------------------------
>*217                                  // Y of record (0,0)
{p=436}
[
  {mark P=p-1}
  <
  [                                     // one cell per iteration
    {mark C}
    >>>>++++++++[-<++++++>]<--          // n = 46 '.'
    <[->-----------<]                   // alive: n = 35 '#'
    >.[-]>>
  {p=C+5}]
  >>>++++++++++.[-]<<<                  // newline (n of the ghost column)
  <<<<<[<<<<<]>>>>>
  {p=P}
  >>*210
{p=P+211}]
