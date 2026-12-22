// Two routines on a zero-terminated string with a zero cell before it. Start with
// the pointer on the string's first character. Their loops move the pointer by
// however long the string is, so prove uses its array method: the tape is one
// unknown array and the pointer an unknown position.

// Go to the end of the string and back. The scans need no invariant: prove knows
// that a scan stops at the first zero cell on its way.
{requires mark S @S-1=0 reads @S-1:next0(S)}
[>]                   // to the terminator
<[<]                  // back to the zero before the string
{ensures p=S-1}
>

// Clear the string. The invariant says what holds before each pass: everything
// from S up to the pointer is 0, the rest of the string is still non-zero, and the
// terminator (the first zero after S when the routine starts) is still there.
// `decreases` is the distance left, so the loop finishes.
{requires mark S modifies @S:next0(S)}
[{invariant p>=S p<=old(next0(S)) @S:p-1=0 @p:old(next0(S))-1!=0 @(old(next0(S)))=0 decreases old(next0(S))-p}
  [-]>                // clear this character and step right
]
{ensures p=old(next0(S)) @S:p-1=0}
