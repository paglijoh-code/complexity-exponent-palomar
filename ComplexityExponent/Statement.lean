module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.List.SplitBy
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# The definitions used in the statement

These are the definitions of `Challenge.lean`, repeated word for word.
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

end Kolakoski
