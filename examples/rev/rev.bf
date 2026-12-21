// Print the input backwards.
// Layout: @0 stays 0 as a stop marker, input bytes from @1 on.
{config eof=zero}
>,[>,]      // read bytes into @1, @2, ... until EOF (0)
<[.<]       // walk back printing each byte; stops at @0
{p=0}
