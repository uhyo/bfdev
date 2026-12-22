// The classic divmod, with a contract that bfdev prove checks for every input.
//
//   before: n 0 d 0 0 0 0      after: 0 n d-n%d n%d n/d 0 0
//
// Proving it showed two things the usual description leaves out:
// - it needs d >= 2: with d = 1 the pointer ends three cells left of n;
// - it reads a seventh cell (D+6), which must be 0, not just the six it writes.
{layout D: n=0 d=2 r=3 q=4}
{requires mark D d>=2 @D+1=0 @D+3:D+6=0 modifies @D:D+4}
[->+>-[>+>>]>[+[-<+>]>+>>]<<<<<<]
{ensures p=D n=0 @D+1=old(n) q=old(n)/old(d) r=old(n)%old(d) d=old(d)-r}
