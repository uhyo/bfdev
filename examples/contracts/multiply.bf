// Multiply two cells: a b 0 0 becomes 0 b a*b 0 (mod 256).
//
// The outer loop runs a times, so trying every input takes a while; the
// {invariant} lets an SMT solver prove it at once instead. It says what holds
// each time the loop condition is tested: b and tmp are as they started, and
// prod already holds b times the number of passes so far.
{layout M: a=0 b=1 prod=2 tmp=3}
{requires mark M prod=0 tmp=0 modifies a prod}
[{invariant b=old(b) tmp=0 prod=(old(a)-a)*b%256}
  >[->+>+<<]          // add b to prod, and copy b to tmp
  >>[-<<+>>]          // move tmp back to b
  <<<-                // one pass done
]
{ensures p=M a=0 b=old(b) prod=old(a)*old(b)%256 tmp=0}
