# Katrina's Staircase and Katrina's Necklace

Two counting theorems by Myles Parslow, dedicated to Katrina. Read [the paper](katrina.pdf).

**The staircase.** Paint every height gold or blue. From gold a climb goes up one, from blue two, and a step down goes down one. The walks from the ground back to the ground with 1, 2, 3, 4, 5, … climbs number 1, 2, 6, 22, 90, …, the large Schröder numbers, exactly when the ground is gold and successive gold heights are two or three apart. Any other painting first goes wrong at a count that can be named in advance, by exactly a power of two. This settles which shifts work in Mikhail Kurkov's array, [OEIS A376317](https://oeis.org/A376317).

**The necklace.** Beads on a ring come in two or more colors. On each tick every bead takes the difference between its color and its left neighbor's, modulo the number of colors. Putting q − 1 white beads after every bead multiplies the number of different necklaces seen, the white one aside, by q for every starting necklace exactly when q = 1, or the number of colors is prime and q is a power of it. Peter Kagey's first conjecture in [OEIS A355255](https://oeis.org/A355255) follows.

## Check it yourself

| File | What it holds |
|---|---|
| [`Staircase.lean`](Staircase.lean) | Proofs of Theorems 1 and 2 and Corollary 3: `staircase`, `first_wrong`, `blue_start`, `kurkov` |
| [`Necklace.lean`](Necklace.lean) | Proofs of Theorem 4 and Corollary 5: `necklace`, `necklace_any`, `kagey_first` |
| [`check.py`](check.py) | An independent count, in plain Python |
| [`katrina.tex`](katrina.tex) | Source of the paper |

With [Lean 4](https://lean-lang.org) installed, in this folder:

```
lean Staircase.lean
lean Necklace.lean
python3 check.py
```

The proofs use no library, only Lean 4.29.0 and its three standard axioms.

## Credit

Kurkov's two cases and both of Kagey's conjectures were settled by others first. The paper says by whom. The results here were found with ChatGPT (OpenAI) and rechecked, extended and formalized with Claude (Anthropic). The paper says which did what.
