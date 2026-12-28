# The complexity exponent of the Kolakoski sequence exists

This is a Lean 4 proof of a theorem about the Kolakoski sequence `K = 1, 2, 2, 1, 1, 2, 1, 2, 2, 1, …`, the
sequence over `{1, 2}` that begins with 1 and is its own sequence of run lengths.

Let `p_K(n)` be the number of different words of length `n` that occur in `K`. The theorem says that
`log p_K(n) / log n` converges. The limit `1 + d_K` stays the same if one counts only the words whose starting
positions have positive upper Banach density. The number `d_K` is the only nonnegative zero of a function that is
formed from the iterated run expansions occurring in `K`. **The value of `d_K` is not determined**, and `d_K = 0`
is not excluded.

## What is proved

`Challenge.lean` states five theorems. `Solution.lean` proves them. All names are in the namespace
`Kolakoski`.

| Declaration | Statement | In the paper |
| --- | --- | --- |
| `existsUnique_isKolakoski` | The Kolakoski sequence exists and is unique. | Section 1.1, well known |
| `tendsto_upperBanachDensity` | The upper Banach density of the starts of a word, defined as an infimum, is also a limit. | Section 1.1 |
| `complexity_exponent` | The limits, the bounds for every `n ≥ 1`, the zero of the pressure, and the comparison with all smooth words. | Theorem 1 |
| `denseLanguage_subset_recurrentLanguage` | A word whose starts have positive density occurs infinitely often. | Remark after Theorem 1 |
| `intermediate_exponent` | Every set of words between these two languages has the same exponent, for example the words that occur infinitely often. | Remark after Theorem 1 |

In detail, `complexity_exponent` says that there is a real number `d ≥ 0` with these properties:

1. `log p_K(n) / log n` and `log p₊(n) / log n` converge to `1 + d`. Here `p₊(n)` counts the words of length `n`
   whose starts have positive upper Banach density.
2. There is a `c > 0`, and for every `ε > 0` a `C > 0`, such that
   `c n^(1+d) / log(2n) ≤ p₊(n) ≤ p_K(n) ≤ C n^(1+d+ε)` for all `n ≥ 1`.
3. The pressure `f(s) = lim (1/k) log ∑ Y(v)^(-s)` exists for every `s ≥ 0`, and `d` is its only zero there.
4. The number of all smooth words of length `n` also has a growth exponent `1 + d'`, and `d ≤ d'`.

**What is not proved.**

- The value of `d_K`, or that `d_K > 0`. Both stay open.
- Whether every smooth word occurs in the Kolakoski sequence, and whether the 2s have a frequency. Both stay open.
- Corollary 10 of the paper, which reads `p₊(n)` as the complexity of the measure centre of a subshift.
- The value of the exponent `d'` of the smooth words, and the bounds for it by other authors.

## The source

Johnny Paglino, *The complexity exponent of the Kolakoski sequence exists*, December 2026,
[hexagon:2612.09925](https://hexagonmath.org/abs/2612.09925). Its Theorem 1 is from a note that has been public since 22 December 2026:
<https://github.com/paglijoh-code/kolakoski-results>, folder `results/structure/complexity-exponent`. The numbers
here are those of the paper.

The count of smooth words in Section 6.1 follows W. D. Weakley (*On the number of C^∞-words of each length*,
J. Combin. Theory Ser. A 51 (1989), 55–62) and J. Cassaigne and R. Henry (*The complexity of smooth words over
binary alphabets*, arXiv:2603.10733, Section 3). It is proved here, so no result is assumed.

An earlier Lean proof of the same theorem is in the folder `lean` of the repository named above (`CxMain.lean` and
`CxFour.lean`), by the same author. The files here are taken from it. The definitions of `Challenge.lean` and
`Main.lean`, which connects them to the proof, are new.

## Files

| File in `ComplexityExponent/` | Content | In the paper |
| --- | --- | --- |
| `Statement.lean` | The definitions of `Challenge.lean`, repeated | Section 1 |
| `Words.lean` | Expansion of a word of run lengths | |
| `Sequence.lean` | Construction and uniqueness of the sequence; its runs | Section 1.1 |
| `Basics.lean` | Small facts about words and about the sequence | |
| `Records.lean` | Padded words, records and their sizes | Lemmas 2 and 3 |
| `Occurrences.lean` | Where padded words occur in the sequence | Lemma 4 |
| `Pressure.lean` | Weighted counts, the pressure and its zero | Proposition 6, Section 3.2 |
| `Density.lean` | Upper Banach density | Lemma 5 |
| `Counting.lean` | Records stopped at a length | Lemma 8 |
| `Exponent.lean` | The number `d_K` | Proposition 6, (3.3) |
| `RightSpecial.lean` | Words with two right extensions | Lemma 7 |
| `Language.lean` | The bounds and the limits | Lemma 9, Section 5.3 |
| `Derivative.lean` | The derivative of a word, smooth words | Section 1.2 |
| `SmoothWords.lean` | The number of smooth words | Section 6.1 |
| `SmoothCount.lean` | The growth exponent of the smooth words | Section 6.1 |
| `Main.lean` | From words over `Bool` to the public definitions; the theorem | Theorem 1 |

## How it was made

The author is Johnny Paglino (ORCID [0009-0004-6768-9612](https://orcid.org/0009-0004-6768-9612)).
The results were discovered with AI research tools, directed by the author. The text of the paper and the Lean
files were written mainly by AI tools. AI systems refereed the proof in the note. **No person has checked the
proof line by line, and there has been no peer review.**

The proof contains no `sorry` and no `native_decide`. It uses only Lean's three standard axioms:
`propext`, `Classical.choice` and `Quot.sound`. The five `sorry`s in `Challenge.lean` are deliberate:
that file only states the theorems.

## Checking it

The project uses Lean and Mathlib v4.36.0.

```text
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

The last command needs Linux and `bubblewrap`. GitHub Actions runs all of these checks. The layout and
the scripts come from the [Palomar](https://palomar-registry.org/) template; submissions to Palomar go
through <https://submit.palomar-registry.org/>.

## Licence

Apache License 2.0, see `LICENSE`. The paper has its own licence.
