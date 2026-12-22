// The larger of two cells: x y 0 0 becomes 0 0 max(x,y) 0.
//
// For each unit of x: r goes up by one, and y goes down by one unless it is
// already 0. Then what is left of y (the amount y was larger by) is added to r.
// The inner [-[-<<+>>]] is an "if": one pass always leaves its cell at 0, so
// prove handles it without an invariant.
{layout F: x=0 y=1 r=2 f=3}
{requires mark F r=0 f=0 modifies x y r f}
[{invariant r=old(x)-x f=0 y=(old(y)-r)*(old(y)>r)}
  -                   // x - 1
  >>+<<               // r + 1
  >[->>+<<]>>         // move y to f
  [-[-<<+>>]]         // if f: drop one and move the rest back to y
  <<<
]
>[->+<]<              // r + what is left of y
{ensures p=F x=0 y=0 f=0 r=(old(x)>old(y))*old(x)+(old(x)<=old(y))*old(y)}
