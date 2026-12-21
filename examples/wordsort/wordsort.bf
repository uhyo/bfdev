// wordsort: read one line of lowercase words and print them in dictionary order
//
// Input:  words of a to z separated by single spaces, ended by a newline or EOF
//         (at most 40 words, each at most 15 letters)
// Output: the words sorted so that "app" comes before "apple" before "b",
//         separated by single spaces, then a newline. Duplicates are kept;
//         an empty line prints just a newline.
//
// APPROACH: bubble sort on fixed-width records.
//
// The tape is cut into groups of 7 cells (lanes 0 to 6). A record is 17 groups
// (119 cells): one header group, then 16 slot groups with one letter each,
// stored as letter minus 96 (a=1 to z=26; 0 = no letter). A word has at most
// 15 letters, so slot 15 is always 0 and every word ends with at least one 0.
// Comparing records slot by slot therefore gives dictionary order directly:
// "app" against "apple" compares 0 with l at slot 3.
//
//   cells 0 to 6   a dummy group that stays zero (backward walks stop there)
//   record r       starts at 7 + 119r (record 0 at 7, record 1 at 126, ...)
//
//   header group   m=0  act  ex   .    .    .    r
//   slot group     m=1  ch   x    y    t    e    g
//
//   m    lane 0: 0 in a header, 1 in every slot of an existing record. The
//        idiom [>>>>>>>] from a slot's m lane walks to the next header, and
//        [<<<<<<<] walks back to the record's own header.
//   act  1 while the record still takes part in bubble passes
//   ex   1 for every record that holds a word (used by the output loop)
//   r    the comparison result arrives here (1 = this record > the next one)
//   ch   the letter; x y t e g are scratch for reading, comparing and swapping
//
// Because 119 is 17 times 7, every m lane sits on a multiple of 7.
//
// Phases
//   1 read     a cursor S walks the slots of the current record; a space jumps
//              to the next record, newline or EOF ends the phase
//   2 sort     each pass walks a frame F (at record B's act lane) along the
//              active records and compare-swaps A (the record before B) with B.
//              The compare walks A's slots from 15 down to 0, carrying the
//              result r leftwards: a slot where the letters differ overrides r.
//              The last record of each pass is then final and drops out (act=0).
//              Passes stop when record 1 is no longer active.
//   3 print    walk the records, add 96 back to each letter, print it, and print
//              a space before every word except the first
//
// Distances: A's slot j and B's slot j are exactly 119 cells apart, so the
// compare and swap code contain runs of about 119 moves. annotate --rle shows
// them; the p=S+N assertions check every one statically. The loops that make a
// round trip of 117 to 119 cells also assert their position just before their
// closing bracket: without that, a miscounted return run would only make the
// loop drift, and the static check would treat the drift as a data-dependent
// move instead of reporting it.

{layout S: m=0 ch=+1 x=+2 y=+3 t=+4 e=+5 g=+6 Bch=+120 Bx=+121}
{layout F: rA=-114 actB=0 exB=+1}

// ===== Phase 1: read =====================================================
>>>>>>>                         // record 0 header
{p=7}
>+>+<<                          // act=1 ex=1
>>>>>>>+ >>>>>>>+ >>>>>>>+ >>>>>>>+     // m=1 in slots 0 to 3
>>>>>>>+ >>>>>>>+ >>>>>>>+ >>>>>>>+     // slots 4 to 7
>>>>>>>+ >>>>>>>+ >>>>>>>+ >>>>>>>+     // slots 8 to 11
>>>>>>>+ >>>>>>>+ >>>>>>>+ >>>>>>>+     // slots 12 to 15
{p=7+16*7}
[<<<<<<<]>>>>>>>                // back to slot 0
{p=14}
[                               // READ LOOP: one input char per iteration; at the cursor slot's m
{mark S}{m=1 p%7=0 @S+1:S+6=0}
>>,                             // x = char
>>>+<<<                         // e = 1 (end of input unless proven otherwise)
[                               // char is not EOF
 ----------
 [                              // char is not newline
  ----------------------        // x = char minus 32
  >>+>-<<<                      // t = 1 (space) and e = 0
  [                             // char is not space: a letter
   ----------------------------------------------------------------   // x = char minus 96
   [-<+>]                       // ch = letter
   >+>-<<                       // y = 1 (letter) and t = 0
  ]
 ]
]
{p=S+2 x=0 y+t+e=1 ch<=26}
>                               // at y
[->>>>>>>]                      // LETTER: move the cursor to the next slot (its y)
<<<{mark S}>>>>                 // the cursor slot (old or new) is S again; at its t
[-                              // SPACE: start the next record
 <<<<[>>>>>>>]{mark H}{c=0}     // walk to the next header H
 >+>+<<                         // act=1 ex=1
 >>>>>>>+ >>>>>>>+ >>>>>>>+ >>>>>>>+
 >>>>>>>+ >>>>>>>+ >>>>>>>+ >>>>>>>+
 >>>>>>>+ >>>>>>>+ >>>>>>>+ >>>>>>>+
 >>>>>>>+ >>>>>>>+ >>>>>>>+ >>>>>>>+ {p=H+112}
 [<<<<<<<]>>>>>>>{p=H+7}        // slot 0 of the new record
 >>>>                           // its t (zero) ends this if
]
<<<<{mark S}>>>>>               // again: S is the cursor slot; at its e
[-                              // NEWLINE or EOF: leave the cursor on a zero m
 <<<<<[>>>>>>>]                 // walk to the next (unused) header
 >>>>>                          // its lane 5 (zero) ends this if
]
<<<<<                           // m: 1 in a slot (go on) or 0 in a header (stop)
{p%7=0}
]
// at the header of the first unused record n (n is at least 1)
{p%119=7 c=0}

// back to the start: from a header's act lane, step to the previous record's act
// lane, then keep stepping back while act is 1. Ends at cell 1.
>                               // act of record n (0)
<<<<<<<<[<<<<<<<]>              // act of record n-1
[<<<<<<<<[<<<<<<<]>]            // back over the records to cell 1
{p=1}

// ===== Phase 2: sort =====================================================
>>>>>> >>>>>>>[>>>>>>>]>        // record 1's act lane
{p=126+1}
[                               // OUTER: while record 1 is active (two or more active records)
 [                              // PASS: F = act lane of record B; A is the record before it
 {mark F}{actB=1 exB=1 p%119=8}
  <<<<<<<<                      // A's slot 15
  {p=F-8}
  [                             // COMPARE: slots 15 down to 0 of A; r travels left in lane g
  {mark S}{m=1 x=0 y=0 t=0 e=0 g<=1 Bx=0}
   >[->+>>+<<<]>>>[-<<<+>>>]    // x = ch (copied through t)
   {p=S+4}
   >>>>>>>>>> >>>>>>>>>> >>>>>>>>>> >>>>>>>>>> >>>>>>>>>> >>>>>>>>>>
   >>>>>>>>>> >>>>>>>>>> >>>>>>>>>> >>>>>>>>>> >>>>>>>>>> >>>>>>        // 116 right: B's ch
   {p=S+120}
   [-                           // y = B's ch (also into B's x)
    <<<<<<<<<< <<<<<<<<<< <<<<<<<<<< <<<<<<<<<< <<<<<<<<<< <<<<<<<<<<
    <<<<<<<<<< <<<<<<<<<< <<<<<<<<<< <<<<<<<<<< <<<<<<<<<< <<<<<<<     // 117 left: y
    +
    >>>>>>>>>> >>>>>>>>>> >>>>>>>>>> >>>>>>>>>> >>>>>>>>>> >>>>>>>>>>
    >>>>>>>>>> >>>>>>>>>> >>>>>>>>>> >>>>>>>>>> >>>>>>>>>> >>>>>>>    // 117 right: back to B's ch
    >+<
   {p=S+120}]                  // every round trip of 117 must come back here
   >[-<+>]                      // restore B's ch from B's x
   <<<<<<<<<< <<<<<<<<<< <<<<<<<<<< <<<<<<<<<< <<<<<<<<<< <<<<<<<<<<
   <<<<<<<<<< <<<<<<<<<< <<<<<<<<<< <<<<<<<<<< <<<<<<<<<< <<<<<<<<<   // 119 left: x
   {p=S+2 x=ch y=Bch Bx=0}
   [                            // count x and y down together
    -
    >>>+<<                      // e = 1; at y
    [-[->+<]>>-<<]              // y nonzero: y minus 1 (rest parked in t) and e = 0
    >[-<+>]                     // t back to y
    >[->[-]+<<<<[-]>>>]         // y was zero first: A's letter is greater here so g = 1 and stop
    <<<
   ]
   // y is what is left of B's letter: positive exactly when A's letter is smaller
   {p=S+2 x=0 t=0 e=0 y*(y-Bch+ch)=0 y+ch>=Bch g<=1}
   >[[-]>>>[-]<<<]              // A's letter is smaller here: g = 0
   {y=0}
   >>>                          // at g: the result so far
   [-<<<<<<<+>>>>>>>]           // carry it to the previous slot (or to A's header)
   <<<<<<<<<<<<<                // previous slot's m
   {p=S-7}
  ]
  {p=F-120 rA<=1}
  >>>>>>                        // r of A
  [-                            // A is greater than B: SWAP them slot by slot
   >[>>>>>>>]                   // walk A's slots to B's header
   {p=F-1}
   <<<<<<<                      // A's slot 15
   [                            // SWAP slot: A's ch and B's ch through A's x
   {mark S}{m=1 x=0}
    >[->+<]                     // ch to x
    >>>>>>>>>> >>>>>>>>>> >>>>>>>>>> >>>>>>>>>> >>>>>>>>>> >>>>>>>>>>
    >>>>>>>>>> >>>>>>>>>> >>>>>>>>>> >>>>>>>>>> >>>>>>>>>> >>>>>>>>>   // 119 right: B's ch
    {p=S+120}
    [-
     <<<<<<<<<< <<<<<<<<<< <<<<<<<<<< <<<<<<<<<< <<<<<<<<<< <<<<<<<<<<
     <<<<<<<<<< <<<<<<<<<< <<<<<<<<<< <<<<<<<<<< <<<<<<<<<< <<<<<<<<<  // 119 left: A's ch
     +
     >>>>>>>>>> >>>>>>>>>> >>>>>>>>>> >>>>>>>>>> >>>>>>>>>> >>>>>>>>>>
     >>>>>>>>>> >>>>>>>>>> >>>>>>>>>> >>>>>>>>>> >>>>>>>>>> >>>>>>>>>  // 119 right
    {p=S+120}]
    <<<<<<<<<< <<<<<<<<<< <<<<<<<<<< <<<<<<<<<< <<<<<<<<<< <<<<<<<<<<
    <<<<<<<<<< <<<<<<<<<< <<<<<<<<<< <<<<<<<<<< <<<<<<<<<< <<<<<<<<    // 118 left: A's x
    {p=S+2}
    [-
     >>>>>>>>>> >>>>>>>>>> >>>>>>>>>> >>>>>>>>>> >>>>>>>>>> >>>>>>>>>>
     >>>>>>>>>> >>>>>>>>>> >>>>>>>>>> >>>>>>>>>> >>>>>>>>>> >>>>>>>>   // 118 right: B's ch
     +
     <<<<<<<<<< <<<<<<<<<< <<<<<<<<<< <<<<<<<<<< <<<<<<<<<< <<<<<<<<<<
     <<<<<<<<<< <<<<<<<<<< <<<<<<<<<< <<<<<<<<<< <<<<<<<<<< <<<<<<<<   // 118 left
    {p=S+2}]
    <<<<<<<<<                   // previous slot's m
    {p=S-7}
   ]
   {p=F-120}
   >>>>>>                       // r of A (zero) ends this if
  ]
  {p=F-114 rA=0}
  >[>>>>>>>]                    // walk A's slots to B's header
  {p=F-1}
  >>>>>>>[>>>>>>>]>             // walk B's slots to the next record's act
  {p=F+119}
 ]
 // at the act lane of the first inactive record: the record before it is final
 {p%119=8 c=0}
 <<<<<<<<[<<<<<<<]>-            // last active record: act = 0
 <<<<<<<<[<<<<<<<]>[<<<<<<<<[<<<<<<<]>]   // back to cell 1
 {p=1}
 >>>>>> >>>>>>>[>>>>>>>]>       // record 1's act lane
 {p=127}
]

// ===== Phase 3: print ====================================================
<<<<<<<<[<<<<<<<]>>             // record 0's ex lane
{p=9}
[                               // PRINT: while this record holds a word; at its ex lane
{mark R}{p%119=9}
 >>>>>>                         // slot 0's ch
 [{mark Ltr}                              // a letter
  >++++++++[-<++++++++++++>]<   // add 96
  .[-]
  >>>>>>>                       // next slot's ch
 ]
 <[>>>>>>>]                     // walk on to the next header
 >>                             // its ex lane
 {p=R+119}
 [->+>+<<]>>[-<<+>>]<           // copy ex to lane 3; at lane 3
 [->++++[-<++++++++>]<.[-]]     // another word follows: print a space
 <                              // ex
]
++++++++++.                     // newline
