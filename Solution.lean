module

public import ComplexityExponent

@[expose] public section

/-!
# Proved solution

The theorems of `Challenge.lean`, with the same statements, proved from the library
`ComplexityExponent`.
-/

namespace Kolakoski

open Finset Filter Topology

/-- There is exactly one sequence with the property `IsKolakoski`, so the theorems below are about
one well-defined sequence. -/
theorem existsUnique_isKolakoski : ∃! K : ℕ → ℕ, IsKolakoski K :=
  Internal.existsUnique

/-- The upper Banach density of the starts of a word `w` in `K` is the limit of `ν_w(L) / L`. -/
theorem tendsto_upperBanachDensity {K : ℕ → ℕ} (hK : IsKolakoski K) (w : List ℕ) :
    Tendsto (fun L : ℕ => (maxStarts K w L : ℝ) / L) atTop (𝓝 (upperBanachDensity K w)) :=
  Internal.density_limit hK w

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
          (𝓝 (1 + d')) :=
  Internal.main hK

/-- Every word whose starts have positive upper Banach density occurs infinitely often. -/
theorem denseLanguage_subset_recurrentLanguage {K : ℕ → ℕ} (hK : IsKolakoski K) :
    denseLanguage K ⊆ recurrentLanguage K :=
  Internal.dense_recurrent hK

/-- Every set of words between `L₊(K)` and `L(K)` has the same growth exponent as `L(K)`: if `x` is
the limit of `log p_K(n) / log n`, then `x` is also the limit for this set. By the previous
theorem this applies to the words that occur in `K` infinitely often. -/
theorem intermediate_exponent {K : ℕ → ℕ} (hK : IsKolakoski K) {A : Set (List ℕ)}
    (h₁ : denseLanguage K ⊆ A) (h₂ : A ⊆ language K) {x : ℝ}
    (hx : Tendsto (fun n : ℕ => Real.log (wordCount (language K) n) / Real.log n) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => Real.log (wordCount A n) / Real.log n) atTop (𝓝 x) :=
  Internal.intermediate hK h₁ h₂ hx

end Kolakoski
