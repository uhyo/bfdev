// lib16.bf: 16-bit arithmetic on 8-bit cells.
//
// A number is two cells, low byte then high byte; its value is lo + 256*hi.
// Every routine works on the same frame, starting at mark W, and starts and
// ends with the pointer on al:
//
//   W+0 al   W+1 ah    number a (the one that changes)
//   W+2 t    W+3 u     scratch, 0 before and after
//   W+4 bl   W+5 bh    number b (never changed except by copy16)
//   W+6 s              scratch, 0 before and after
//   W+7 f              flag: borrow out of dec16/sub16, a<b from cmp16
//   W+11 g             flag: b is not zero (nz16)
//
// Routines (each one is a contract, proved by `bfdev prove lib16.bf`):
//   inc16   a = a+1 mod 65536
//   dec16   a = a-1 mod 65536, f += (a was 0)
//   add16   a = a+b mod 65536, b kept
//   sub16   a = a-b mod 65536, b kept, f = (a<b) (the borrow); needs f=0
//   cmp16   f = (a<b), a and b kept (sub16 then add16)
//   copy16  b = a, a kept; needs b=0
//   nz16    g = (bl!=0)+(bh!=0), so g is 0 exactly when b is 0; b kept
//
// The program gcd.bf has copies of these routines (BF has no calls).
// Each section below can be run on its own with `bfdev test` (from/until).

{layout W: al=0 ah=1 t=2 u=3 bl=4 bh=5 s=6 f=7 g=11}

// ===== inc16 =====
{requires mark W t=0 u=0 modifies al ah}
+                          // al + 1
[->>+>+<<<]>>>[-<<<+>>>]   // t = al (via u); p = u
+<[[-]>-<]>                // u = (al == 0): the low byte wrapped
[-<<+>>]                   // if so, ah + 1
<<<
{ensures p=W al+256*ah=(old(al)+256*old(ah)+1)%65536 t=0 u=0}

// ===== dec16 =====
{requires mark W t=0 u=0 modifies al ah f}
[->>+>+<<<]>>>[-<<<+>>>]   // t = al (via u); p = u
+<[[-]>-<]>                // u = (al == 0)
[                          // if al is 0: borrow from ah
  -
  <<[->+>+<<]>>[-<<+>>]    // t = ah (via u); p = u
  +<[[-]>-<]>              // u = (ah == 0)
  [->>>>+<<<<]             // if ah is 0 too: f + 1
  <<->>                    // ah - 1
]
<<<-                       // al - 1
{ensures p=W al+256*ah=(old(al)+256*old(ah)+65535)%65536 f=(old(f)+(old(al)+old(ah)=0))%256 t=0 u=0}

// ===== add16 =====
// For each unit of bl: inc16 (bl is counted into s, then moved back).
// Then bh is added to ah directly (and copied back through s).
{requires mark W t=0 u=0 s=0 modifies al ah}
>>>>
[{invariant p=W+4 t=0 u=0 bh=old(bh) bl+s=old(bl) al+256*ah=(old(al)+256*old(ah)+s)%65536}
  ->>+<<<<<<               // bl - 1, s + 1; p = W
  {requires p=W t=0 u=0 modifies al ah}
  +[->>+>+<<<]>>>[-<<<+>>>]+<[[-]>-<]>[-<<+>>]<<<
  {ensures p=W al+256*ah=(old(al)+256*old(ah)+1)%65536 t=0 u=0}
  >>>>
]
>>[-<<+>>]<                // bl = s; p = bh
[->+<<<<<+>>>>]            // ah + bh, s = bh
>[-<+>]<<<<<<              // bh = s; p = W
{ensures p=W al+256*ah=(old(al)+256*old(ah)+old(bl)+256*old(bh))%65536 t=0 u=0 bl=old(bl) bh=old(bh) s=0}

// ===== sub16 =====
// For each unit of bl: dec16. Then for each unit of bh: decrement ah, with
// the same borrow check. The value wraps at most once (b < 65536), so f ends
// as 0 or 1: the borrow, which is a<b.
{requires mark W t=0 u=0 s=0 f=0 modifies al ah f}
>>>>
[{invariant p=W+4 t=0 u=0 bh=old(bh) bl+s=old(bl) al+256*ah=(old(al)+256*old(ah)+65536-s)%65536 f=(old(al)+256*old(ah)<s)}
  ->>+<<<<<<               // bl - 1, s + 1; p = W
  {requires p=W t=0 u=0 modifies al ah f}
  [->>+>+<<<]>>>[-<<<+>>>]+<[[-]>-<]>[-<<[->+>+<<]>>[-<<+>>]+<[[-]>-<]>[->>>>+<<<<]<<->>]<<<-
  {ensures p=W al+256*ah=(old(al)+256*old(ah)+65535)%65536 f=(old(f)+(old(al)+old(ah)=0))%256 t=0 u=0}
  >>>>
]
>>[-<<+>>]<                // bl = s; p = bh
[{invariant p=W+5 t=0 u=0 bl=old(bl) bh+s=old(bh) al+256*ah=(old(al)+256*old(ah)+65536-old(bl)+65536-256*s)%65536 f=(old(al)+256*old(ah)<old(bl)+256*s)}
  ->+<<<<<                 // bh - 1, s + 1; p = W+1
  {requires p=W+1 t=0 u=0 modifies ah f}
  [->+>+<<]>>[-<<+>>]+<[[-]>-<]>[->>>>+<<<<]<<-
  {ensures p=W+1 ah=(old(ah)+255)%256 f=(old(f)+(old(ah)=0))%256 t=0 u=0}
  >>>>
]
>[-<+>]<<<<<<              // bh = s; p = W
{ensures p=W al+256*ah=(old(al)+256*old(ah)+65536-old(bl)-256*old(bh))%65536 f=(old(al)+256*old(ah)<old(bl)+256*old(bh)) t=0 u=0 bl=old(bl) bh=old(bh) s=0}

// ===== cmp16 =====
// f = (a < b): subtract (which leaves the borrow in f), then add b back.
{requires mark W t=0 u=0 s=0 f=0 modifies f}
{requires p=W t=0 u=0 s=0 f=0 modifies al ah f}
>>>>
[{invariant p=W+4 t=0 u=0 bh=old(bh) bl+s=old(bl) al+256*ah=(old(al)+256*old(ah)+65536-s)%65536 f=(old(al)+256*old(ah)<s)}
  ->>+<<<<<<
  {requires p=W t=0 u=0 modifies al ah f}
  [->>+>+<<<]>>>[-<<<+>>>]+<[[-]>-<]>[-<<[->+>+<<]>>[-<<+>>]+<[[-]>-<]>[->>>>+<<<<]<<->>]<<<-
  {ensures p=W al+256*ah=(old(al)+256*old(ah)+65535)%65536 f=(old(f)+(old(al)+old(ah)=0))%256 t=0 u=0}
  >>>>
]
>>[-<<+>>]<
[{invariant p=W+5 t=0 u=0 bl=old(bl) bh+s=old(bh) al+256*ah=(old(al)+256*old(ah)+65536-old(bl)+65536-256*s)%65536 f=(old(al)+256*old(ah)<old(bl)+256*s)}
  ->+<<<<<
  {requires p=W+1 t=0 u=0 modifies ah f}
  [->+>+<<]>>[-<<+>>]+<[[-]>-<]>[->>>>+<<<<]<<-
  {ensures p=W+1 ah=(old(ah)+255)%256 f=(old(f)+(old(ah)=0))%256 t=0 u=0}
  >>>>
]
>[-<+>]<<<<<<
{ensures p=W al+256*ah=(old(al)+256*old(ah)+65536-old(bl)-256*old(bh))%65536 f=(old(al)+256*old(ah)<old(bl)+256*old(bh)) t=0 u=0 bl=old(bl) bh=old(bh) s=0}
{requires p=W t=0 u=0 s=0 modifies al ah}
>>>>
[{invariant p=W+4 t=0 u=0 bh=old(bh) bl+s=old(bl) al+256*ah=(old(al)+256*old(ah)+s)%65536}
  ->>+<<<<<<
  {requires p=W t=0 u=0 modifies al ah}
  +[->>+>+<<<]>>>[-<<<+>>>]+<[[-]>-<]>[-<<+>>]<<<
  {ensures p=W al+256*ah=(old(al)+256*old(ah)+1)%65536 t=0 u=0}
  >>>>
]
>>[-<<+>>]<[->+<<<<<+>>>>]>[-<+>]<<<<<<
{ensures p=W al+256*ah=(old(al)+256*old(ah)+old(bl)+256*old(bh))%65536 t=0 u=0 bl=old(bl) bh=old(bh) s=0}
{ensures p=W al=old(al) ah=old(ah) bl=old(bl) bh=old(bh) f=(old(al)+256*old(ah)<old(bl)+256*old(bh)) t=0 u=0 s=0}

// ===== copy16 =====
{requires mark W t=0 bl=0 bh=0 modifies bl bh}
[->>>>+<<+<<]>>[-<<+>>]<<  // al to bl and t; t back to al
>[->>>>+<<<+<]>[-<+>]<<    // ah to bh and t; t back to ah
{ensures p=W al=old(al) ah=old(ah) bl=al bh=ah t=0}

// ===== nz16 =====
{requires mark W t=0 s=0 g=0 modifies g}
>>>>[-<<+>>>>+<<]>>[-<<+>>]  // t = bl (via s); p = s
<<<<[[-]>>>>>>>>>+<<<<<<<<<] // if t: g + 1; p = t
>>>[-<<<+>>>>+<]>[-<+>]      // t = bh (via s); p = s
<<<<[[-]>>>>>>>>>+<<<<<<<<<] // if t: g + 1; p = t
<<
{ensures p=W bl=old(bl) bh=old(bh) g=(bl!=0)+(bh!=0) t=0 s=0}
