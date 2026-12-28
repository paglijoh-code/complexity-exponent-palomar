module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.List.SplitBy
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# The complexity exponent of the Kolakoski sequence exists

The Kolakoski sequence `K` is the sequence over `{1, 2}` that begins with 1 and is its own sequence
of run lengths. Let `p_K(n)` be the number of different words of length `n` that occur in it. This
file states that `log p_K(n) / log n` converges. Its limit `1 + d` is also the growth exponent of
the words whose starts have positive upper Banach density, and `d` is the only nonnegative zero of
a function that is formed from the iterated run expansions occurring in `K`. The proofs are in
`Solution.lean`.
-/

namespace Kolakoski

open Finset Filter Topology

/-- The position at which run number `m` starts, if the run lengths are `K 0, K 1, K 2, …`:
the sum `K 0 + ⋯ + K (m - 1)`. Runs and positions are numbered from 0. -/
def runStart (K : ℕ → ℕ) (m : ℕ) : ℕ := ∑ i ∈ range m, K i

/-- `K` is the Kolakoski sequence `1, 2, 2, 1, 1, 2, 1, 2, 2, 1, …` with terms numbered from 0:
the sequence of 1s and 2s that begins with 1 and is its own sequence of run lengths.

In detail, every term is 1 or 2. For every `m`, run number `m` has length `K m`, that is, it
occupies the positions `runStart K m ≤ i < runStart K (m + 1)`. The runs alternate between the
letters, starting with 1: run `m` consists of 1s if `m` is even and of 2s if `m` is odd. -/
def IsKolakoski (K : ℕ → ℕ) : Prop :=
  (∀ n, K n = 1 ∨ K n = 2) ∧
    ∀ m i, runStart K m ≤ i → i < runStart K (m + 1) → K i = if Even m then 1 else 2

/-! ### Words that occur in a sequence -/

/-- The word `w` occurs in the sequence `K` at position `a`: the terms `K a, K (a + 1), …` begin
with `w`. We also say that `a` is a *start* of `w`. The empty word occurs at every position. -/
def OccursAt (K : ℕ → ℕ) (w : List ℕ) (a : ℕ) : Prop :=
  ∀ i (hi : i < w.length), K (a + i) = w[i]

/-- `L(K)`: the words that occur in `K`, also called the factors of `K`. -/
def language (K : ℕ → ℕ) : Set (List ℕ) := {w | ∃ a, OccursAt K w a}

/-- The words that occur in `K` infinitely often. -/
def recurrentLanguage (K : ℕ → ℕ) : Set (List ℕ) := {w | ∀ m, ∃ a ≥ m, OccursAt K w a}

/-- The number of starts of `w` among the `L` consecutive positions `a, a + 1, …, a + L - 1`. The
occurrences themselves may extend beyond these positions. -/
noncomputable def startsInWindow (K : ℕ → ℕ) (w : List ℕ) (a L : ℕ) : ℕ :=
  {i | i < L ∧ OccursAt K w (a + i)}.ncard

/-- `ν_w(L)`: the largest number of starts of `w` in `L` consecutive positions of `K`. This is the
supremum over all windows. It is a maximum, because each of these numbers is at most `L`. -/
noncomputable def maxStarts (K : ℕ → ℕ) (w : List ℕ) (L : ℕ) : ℕ := ⨆ a, startsInWindow K w a L

/-- `BD(w)`: the upper Banach density of the set of starts of `w` in `K`, defined as the infimum of
`ν_w(L) / L` over `L ≥ 1`. By `tendsto_upperBanachDensity` it is also the limit of
`ν_w(L) / L`. -/
noncomputable def upperBanachDensity (K : ℕ → ℕ) (w : List ℕ) : ℝ :=
  ⨅ L : ℕ, (maxStarts K w (L + 1) : ℝ) / ((L + 1 : ℕ) : ℝ)

/-- `L₊(K)`: the words whose starts in `K` have positive upper Banach density. -/
def denseLanguage (K : ℕ → ℕ) : Set (List ℕ) := {w | 0 < upperBanachDensity K w}

/-- The number of words of length `n` in a set `A` of words. For `A = L(K)` this is the factor
complexity `p_K(n)`, and for `A = L₊(K)` it is `p₊(n)`. All sets to which this is applied below
consist of words over `{1, 2}`, so only finitely many words are counted. -/
noncomputable def wordCount (A : Set (List ℕ)) (n : ℕ) : ℕ := {w | w ∈ A ∧ w.length = n}.ncard

/-! ### Records and the weighted counts -/

/-- The word over `{1, 2}` with the run lengths `l` whose first letter is `a`: `l₁` copies of `a`,
then `l₂` copies of the other letter `3 - a`, and so on. -/
def spell : ℕ → List ℕ → List ℕ
  | _, [] => []
  | a, n :: l => List.replicate n a ++ spell (3 - a) l

/-- `J_e(w)`: the word whose run lengths are `1, w₁, …, w_l, 1` and whose last letter is `e`. It is
written from right to left. For example `J₁(ε) = 21` and `J₂(21) = 12212`. -/
def paddedWord (e : ℕ) (w : List ℕ) : List ℕ := (spell e (1 :: (w.reverse ++ [1]))).reverse

/-- The word `M(v)` of a record `v`. A record is a word over `{1, 2}`. The word of the empty record
is empty, and `M(ev) = J_e(M(v))`. -/
def recordWord : List ℕ → List ℕ
  | [] => []
  | e :: v => paddedWord e (recordWord v)

/-- `R_k`: the records `v` of length `k` whose word `M(v)` occurs in `K`. -/
def records (K : ℕ → ℕ) (k : ℕ) : Set (List ℕ) :=
  {v | v.length = k ∧ (∀ e ∈ v, e = 1 ∨ e = 2) ∧ recordWord v ∈ language K}

/-- The weighted count `∑ Y(v)^(-s)` over the records `v` in `R_k`, where `Y(v) = |M(v)| + 4`. The
set `R_k` is finite. -/
noncomputable def weightedCount (K : ℕ → ℕ) (k : ℕ) (s : ℝ) : ℝ :=
  ∑ᶠ v ∈ records K k, (((recordWord v).length + 4 : ℕ) : ℝ) ^ (-s)

/-! ### Smooth words -/

/-- The lengths of the runs (maximal blocks of equal letters) of a word, from left to right. -/
def runLengths (w : List ℕ) : List ℕ := (w.splitBy (· == ·)).map List.length

/-- Delete the first entry of a list if it is 1. -/
def dropFirstOne (l : List ℕ) : List ℕ := if l.head? = some 1 then l.tail else l

/-- Delete the last entry of a list if it is 1. -/
def dropLastOne (l : List ℕ) : List ℕ := if l.getLast? = some 1 then l.dropLast else l

/-- The derivative of a word: the list of its run lengths, with a 1 deleted at each end where it
occurs. A single letter has the empty derivative, and a double letter has the derivative `2`. -/
def derivative (w : List ℕ) : List ℕ := dropLastOne (dropFirstOne (runLengths w))

/-- A word over `{1, 2}` is *smooth* if taking derivatives leads to the empty word, and all words
on the way have only runs of length at most 2. -/
def IsSmooth (w : List ℕ) : Prop :=
  (∀ x ∈ w, x = 1 ∨ x = 2) ∧
    ∃ n, derivative^[n] w = [] ∧ ∀ m < n, ∀ r ∈ runLengths (derivative^[m] w), r ≤ 2

/-! ### The theorems -/

/-- There is exactly one sequence with the property `IsKolakoski`, so the theorems below are about
one well-defined sequence. -/
theorem existsUnique_isKolakoski : ∃! K : ℕ → ℕ, IsKolakoski K := by
  sorry

/-- The upper Banach density of the starts of a word `w` in `K` is the limit of `ν_w(L) / L`. -/
theorem tendsto_upperBanachDensity {K : ℕ → ℕ} (hK : IsKolakoski K) (w : List ℕ) :
    Tendsto (fun L : ℕ => (maxStarts K w L : ℝ) / L) atTop (𝓝 (upperBanachDensity K w)) := by
  sorry

/-- **The main theorem.** Let `K` be the Kolakoski sequence. There is a real number `d ≥ 0` (called
`d_K` in the paper) with the following properties.

1. `log p_K(n) / log n` and `log p₊(n) / log n` both converge to `1 + d`.
2. For some `c > 0`, and for every `ε > 0` with some `C > 0`, all `n ≥ 1` satisfy
   `c n^(1 + d) / log (2n) ≤ p₊(n) ≤ p_K(n) ≤ C n^(1 + d + ε)`.
3. For every `s ≥ 0` the limit `f(s)` of `(1/k) log ∑ Y(v)^(-s)`, with the sum over the records `v`
   in `R_k`, exists, and `d` is the only zero of `f` on `[0, ∞)`.
4. The number of all smooth words of length `n` has a growth exponent `1 + d'`, and `d ≤ d'`.

By the first property there is only one such number `d`. -/
theorem complexity_exponent {K : ℕ → ℕ} (hK : IsKolakoski K) :
    ∃ d : ℝ, 0 ≤ d ∧
      Tendsto (fun n : ℕ => Real.log (wordCount (language K) n) / Real.log n) atTop
        (𝓝 (1 + d)) ∧
      Tendsto (fun n : ℕ => Real.log (wordCount (denseLanguage K) n) / Real.log n) atTop
        (𝓝 (1 + d)) ∧
      (∃ c > 0, ∀ n : ℕ, 1 ≤ n →
        c * (n : ℝ) ^ (1 + d) / Real.log (2 * n) ≤ wordCount (denseLanguage K) n) ∧
      (∀ n, wordCount (denseLanguage K) n ≤ wordCount (language K) n) ∧
      (∀ ε > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
        (wordCount (language K) n : ℝ) ≤ C * (n : ℝ) ^ (1 + d + ε)) ∧
      (∃ f : ℝ → ℝ,
        (∀ s ≥ 0, Tendsto (fun k : ℕ => Real.log (weightedCount K k s) / k) atTop (𝓝 (f s))) ∧
        ∀ s ≥ 0, f s = 0 ↔ s = d) ∧
      ∃ d' : ℝ, d ≤ d' ∧
        Tendsto (fun n : ℕ => Real.log (wordCount {w | IsSmooth w} n) / Real.log n) atTop
          (𝓝 (1 + d')) := by
  sorry

/-- Every word whose starts have positive upper Banach density occurs infinitely often. -/
theorem denseLanguage_subset_recurrentLanguage {K : ℕ → ℕ} (hK : IsKolakoski K) :
    denseLanguage K ⊆ recurrentLanguage K := by
  sorry

/-- Every set of words between `L₊(K)` and `L(K)` has the same growth exponent as `L(K)`: if `x` is
the limit of `log p_K(n) / log n`, then `x` is also the limit for this set. By the previous
theorem this applies to the words that occur in `K` infinitely often. -/
theorem intermediate_exponent {K : ℕ → ℕ} (hK : IsKolakoski K) {A : Set (List ℕ)}
    (h₁ : denseLanguage K ⊆ A) (h₂ : A ⊆ language K) {x : ℝ}
    (hx : Tendsto (fun n : ℕ => Real.log (wordCount (language K) n) / Real.log n) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => Real.log (wordCount A n) / Real.log n) atTop (𝓝 x) := by
  sorry

end Kolakoski
