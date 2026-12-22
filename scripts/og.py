#!/usr/bin/env python3
"""Draw the site's social preview image, site/og.png (1200x630).

Needs Pillow and the Geist fonts. Pass the folder that holds Geist-*.ttf and
GeistMono-*.ttf (for example node_modules/geist/dist/fonts after `npm i geist`):

    python3 scripts/og.py path/to/fonts
"""
import pathlib
import sys

from PIL import Image, ImageDraw, ImageFont

W, H, S = 1200, 630, 2  # drawn at 2x, then scaled down for smooth edges
BG, PANEL, LINE = "#0e1116", "#151a21", "#252c36"
INK, MUTE, DIM = "#e8ecf1", "#9aa4b2", "#6b7685"
ACC, SKY, SUN, SEA = "#ff7158", "#7cc4ff", "#f2cc60", "#5fd3b5"


def font(root, name, size):
    hits = sorted(pathlib.Path(root).rglob(name))
    if not hits:
        sys.exit(f"font {name} not found under {root}")
    return ImageFont.truetype(str(hits[0]), size * S)


def main():
    root = sys.argv[1] if len(sys.argv) > 1 else "."
    bold = lambda n: font(root, "Geist-Bold.ttf", n)
    mono = lambda n: font(root, "GeistMono-Medium.ttf", n)

    img = Image.new("RGB", (W * S, H * S), BG)
    d = ImageDraw.Draw(img)
    s = lambda *v: [x * S for x in v]

    # faint dot grid, fading toward the left where the text sits
    for gx in range(40, W, 40):
        for gy in range(40, H, 40):
            if gx > 560:
                d.ellipse(s(gx - 1.2, gy - 1.2, gx + 1.2, gy + 1.2), fill="#1a2029")

    # logo: the site's favicon mark and the name
    x0, y0 = 80, 72
    d.rounded_rectangle(s(x0, y0, x0 + 52, y0 + 52), radius=12 * S, fill=ACC)
    k = 52 / 30
    stroke = dict(fill="#1a0a06", width=round(2.4 * k * S), joint="curve")
    pt = lambda x, y: (x0 * S + x * k * S, y0 * S + y * k * S)
    d.line([pt(10, 8), pt(7, 8), pt(7, 22), pt(10, 22)], **stroke)
    d.line([pt(20, 8), pt(23, 8), pt(23, 22), pt(20, 22)], **stroke)
    d.line([pt(15, 11), pt(15, 19)], **stroke)
    d.line([pt(11, 15), pt(19, 15)], **stroke)
    d.text(s(x0 + 70, y0 + 26), "bfdev", font=bold(38), fill=INK, anchor="lm")

    # headline, as on the site
    h1 = bold(72)
    d.text(s(80, 196), "Write real programs", font=h1, fill=INK)
    d.text(s(80, 280), "in Brainf*ck.", font=h1, fill=INK)
    d.text(s(80, 364), "Prove they work.", font=h1, fill=SEA)

    # the eight commands, coloured like the site's tiles
    tiles = [("+", ACC), ("-", ACC), ("<", SKY), (">", SKY),
             ("[", SUN), ("]", SUN), (".", SEA), (",", SEA)]
    size, gap, ty = 64, 12, 494
    g = mono(32)
    for i, (c, col) in enumerate(tiles):
        tx = 80 + i * (size + gap)
        d.rounded_rectangle(s(tx, ty, tx + size, ty + size), radius=12 * S,
                            fill=PANEL, outline=LINE, width=2 * S)
        d.text(s(tx + size / 2, ty + size / 2), c, font=g, fill=col, anchor="mm")

    # the tool's commands, quietly beside the logo
    d.text(s(W - 80, y0 + 26), "check · run · test · debug · prove",
           font=mono(22), fill=DIM, anchor="rm")

    out = pathlib.Path(__file__).resolve().parent.parent / "site" / "og.png"
    img.resize((W, H), Image.LANCZOS).save(out, optimize=True)
    print(f"wrote {out}")


if __name__ == "__main__":
    main()
