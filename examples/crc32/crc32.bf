// crc32: print the CRC-32 (IEEE 802.3 / zlib) of the input as 8 lowercase hex digits and a newline
//
// Input restriction: bytes 1..255 only; the first 0 byte (or EOF) ends the input
//   With 8-bit cells a read at EOF leaves one of the 256 byte values in the cell (eof=zero gives 0
//   and eof=max gives 255 and eof=keep leaves the old value) so EOF looks exactly like some
//   real byte. Reading again does not help: with eof=keep the program can preset the cell before
//   each read but for any strategy the input "the presets it would choose and then EOF" gives the
//   same cell values as "EOF now" forever after so no program can tell them apart.
//   Hence bytes 0..255 plus EOF cannot be told apart with 8-bit cells; this program uses eof=zero
//   and treats a 0 byte as the end. (With cells=16 and eof=max EOF would be 65535 and distinct.)
//
// Approach: one cell per register bit and the bits are kept LAZILY as parities
//   Bit i of the CRC register is (cell value) mod 2. Flipping a bit is then a single plus and
//   8-bit wrapping keeps the parity (256 is even). Only the bit that is shifted out needs its
//   parity computed (a toggle loop) to decide whether to xor in the polynomial.
//   Shifting the register right by one is free: the frame R (bit 0) moves one cell right;
//   the consumed cell becomes scratch on the left. One round (one input bit):
//     f = (bit k of the input byte) xor parity(cell R)      (crc xor byte then test bit 0)
//     if f: add 1 to cells R+1+j for every bit j of 0xEDB88320 (j = 5 8 9 15 19 20 21 23 24
//           26 27 29 30 31); R+32 (new bit 31) is still 0 before that so it becomes f
//     R = R+1
//   The input byte travels with the frame: each round halves it (n becomes q = n/2 one cell
//   further right) and the remainder n%2 is the flag cell f that the parity loop toggles.
//   A cell gets at most one plus per round while it is in the register (32 rounds) so values
//   stay below 34 and the parity loops stay short.
//   Init 0xFFFFFFFF = 32 cells of 1. Final xor 0xFFFFFFFF = add 1 to every cell before printing.
//
// Tape layout (the register walks right by 8 cells per input byte)
//   round frame R:  R-5 c (rounds left)  R-4 s (toggle temp)  R-3 n (byte left)  R-2 q (n/2)
//                   R-1 f (flag)          R+0 .. R+31 the register bits 0..31 (as parities)
//   At the start R = 8 (c at @3).
//   print frame N (one hex digit; N = bit 0 of the nibble; walks left by 4 from R+28 to R):
//     N+0..N+3 the four bit cells   N+4 g (bit)   N+5 t (toggle temp)   N+6 D (digit value)
//     N+7..N+11 divmod cells (D by 10: N+7 copy of D  N+10 D/10)   N+12 must stay 0
//     N+13 K (digits left)

{config cells=8 eof=zero}
{layout R: rc=-5 s=-4 n=-3 q=-2 f=-1 v=0}
{layout N: g=+4 t=+5 D=+6 dcp=+7 dq=+10 K=+13}

// ---- init: register = 0xFFFFFFFF ------------------------------------------------
>>>>>>>>                                // @8 = bit 0
+>+>+>+>+>+>+>+>+>+>+>+>+>+>+>+>        // bits 0..15
+>+>+>+>+>+>+>+>+>+>+>+>+>+>+>+         // bits 16..31; p=39
{p=39 @8:39=1}
<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<      // back to n at @5
{p=5}
,                                       // n = first byte
[                                       // ---- byte loop: one input byte per iteration
  {mark R=p+3}
  {n>0 rc=0 s=0 q=0 f=0 @R+32:R+50=0 @R:R+31<34}
  <<++++++++                            // c = 8 rounds
  [                                     // ---- round loop: one input bit per iteration
    {mark R=p+5}
    {rc>0 rc<=8 s=0 q=0 f=0 @R+32=0}
    >>                                  // round: at n
    // halve n: n = 0 and q = n/2 and f = n%2 (f toggles each step; s is the temp)
    [-<+>>>[-<<<->>+>]<<<[->>>+<<<]>]
    {p=R-3 n=0 f<2 s=0}
    >>>                                 // at v: f ^= parity(v) and v = 0
    [-<<<<+>>>[-<<<->>>]<<<[->>>+<<<]>>>>]
    {p=R v=0 f<2 s=0}
    <                                   // at f: if set xor in the polynomial (one cell right)
    [-
      >>>>>>>+                          // R+6   j=5
      >>>+                              // R+9   j=8
      >+                                // R+10  j=9
      >>>>>>+                           // R+16  j=15
      >>>>+                             // R+20  j=19
      >+                                // R+21  j=20
      >+                                // R+22  j=21
      >>+                               // R+24  j=23
      >+                                // R+25  j=24
      >>+                               // R+27  j=26
      >+                                // R+28  j=27
      >>+                               // R+30  j=29
      >+                                // R+31  j=30
      >+                                // R+32  j=31 (new bit 31)
      {p=R+32}
      <<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<< // back to f
    {p=R-1}]
    {p=R-1 f=0 v=0}
    <<<<[->+<]>-                        // move c one cell right and count the round
    {p=R-4}
  ]
  // the frame has moved 8 cells: c is at R-5 of the new frame and n is 0
  >>                                    // after 8 rounds: at n
  ,                                     // next byte
]
{mark E=p+3}{p=E-3}                     // E = final register base (the p= assertion anchors the static analysis)
{@E-5:E-1=0 @E+32:E+50=0}

// ---- print the register as 8 hex digits from the top nibble down -----------------
>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>> // 44 cells right: K of the top nibble (N = E+28)
{p=E+41}
++++++++                                // K = 8 digits
[                                       // ---- digit loop
  {mark N=p-13}
  {K>0 K<=8 @N+4:N+12=0}
  <<<<<<<<<<                            // at bit 3 (N+3)
  // each bit: add 1 (final xor) then g = parity and the cell = 0; then D += g * 2^bit
  +[->>+<[->-<]>[-<+>]<<]               // bit 3 parity into g
  >[->>++++++++<<]                      // D += 8 g; at g
  <<+[->>>+<[->-<]>[-<+>]<<<]           // bit 2
  >>[->>++++<<]                         // D += 4 g
  <<<+[->>>>+<[->-<]>[-<+>]<<<<]        // bit 1
  >>>[->>++<<]                          // D += 2 g
  <<<<+[->>>>>+<[->-<]>[-<+>]<<<<<]     // bit 0
  >>>>[->>+<<]                          // D += g
  {p=N+4 D<16 @N:N+5=0 @N+7:N+12=0}
  >>                                    // at D
  >>++++++++++<<                        // divisor 10 at N+8
  [->+>-[>+>>]>[+[-<+>]>+>>]<<<<<<]     // divmod: N+7 = D  N+9 = D%10  N+10 = D/10
  {p=N+6 dcp<16 dq<2 dcp=dq*10+@N+9}
  >>>>[-<<<+++++++++++++++++++++++++++++++++++++++>>>]   // D/10 = 1: add 39 ('a'-'0'-10)
  <<<++++++++++++++++++++++++++++++++++++++++++++++++.   // + '0' and print
  [-]>[-]>[-]                           // clear N+7 N+8 N+9
  {p=N+9 @N:N+12=0}
  >>>>[-<<<<+>>>>]<<<<-                 // K moves 4 left (next nibble) minus one
  {p=N+9}
]
{p=E+9 @E:E+20=0}
++++++++++.                             // newline
