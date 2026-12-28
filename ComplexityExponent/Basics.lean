module

public import ComplexityExponent.Sequence

@[expose] public section

/-!
# Small facts about words and about K

Words without three equal consecutive letters, properties of run expansion, and the two maps
`left a = P a - 1` and `right b = P b + 1` that lift a block of K.
-/

namespace Kolakoski.Internal

open List

/-- Complement (swap `1 ↔ 2`). -/
def comp (w : List Bool) : List Bool := w.map (!·)

/-- `E_{1−b} w` is the complement of `E_b w`. -/
lemma E_not (b : Bool) (w : List Bool) : E (!b) w = comp (E b w) := by
  induction w generalizing b with
  | nil => rfl
  | cons x w ih =>
    simp only [E, comp, map_append, map_replicate] at ih ⊢
    rw [ih (!b)]

lemma k_P_succ {x : ℕ} (hx : k x = true) : k (P x + 1) = x.bodd := by
  have h := seg_run x
  have hlt : P x + 1 < P (x + 1) := by rw [P_succ, hx]; simp
  rw [seg_cons (by omega), seg_cons hlt, hx] at h
  simp at h
  exact h.2.1

lemma k_mem_seg {a i b : ℕ} (h1 : a ≤ i) (h2 : i < b) : k i ∈ seg a b := by
  rw [← seg_append h1 h2.le, seg_cons h2]; simp

lemma P_lt_succ (c : ℕ) : P c < P (c + 1) := by rw [P_succ]; have := val_pos (k c); omega

lemma P_succ_le (c : ℕ) : P (c + 1) ≤ P c + 2 := by rw [P_succ]; cases k c <;> simp [val]

/-- **No 111.** Among three consecutive letters of K there is a 2. -/
lemma no_111 (j : ℕ) : k j = true ∨ k (j + 1) = true ∨ k (j + 2) = true := by
  obtain ⟨c, h1, h2⟩ := exists_run j
  have hj := k_run h1 h2
  have h3 := P_succ_le c
  have hn : k (P (c + 1)) = !c.bodd := by rw [k_P]; simp [Nat.bodd_succ]
  by_cases h : j + 1 < P (c + 1)
  · have e : P (c + 1) = j + 2 := by omega
    rw [e] at hn
    cases hb : c.bodd <;> simp_all
  · have e : P (c + 1) = j + 1 := by omega
    rw [e] at hn
    cases hb : c.bodd <;> simp_all

lemma P_strictMono : StrictMono P := strictMono_nat_of_lt_succ P_lt_succ

lemma no3 (j : ℕ) (h : k j = k (j + 1)) : k (j + 2) ≠ k (j + 1) := by
  obtain ⟨c, h1, h2⟩ := exists_run j
  have hj := k_run h1 h2
  have h3 := P_succ_le c
  have hn : k (P (c + 1)) = !c.bodd := by rw [k_P]; simp [Nat.bodd_succ]
  by_cases h' : j + 1 < P (c + 1)
  · have e : P (c + 1) = j + 2 := by omega
    rw [e] at hn
    have : k (j + 1) = c.bodd := k_run (by omega) h'
    rw [hn, this]; cases c.bodd <;> simp
  · have e : P (c + 1) = j + 1 := by omega
    rw [e] at hn
    rw [hn, hj] at h
    exact absurd h (by cases c.bodd <;> simp)

lemma no_222 (j : ℕ) : k j = false ∨ k (j + 1) = false ∨ k (j + 2) = false := by
  by_contra hc
  simp only [not_or, Bool.not_eq_false] at hc
  obtain ⟨h1, h2, h3⟩ := hc
  exact no3 j (by rw [h1, h2]) (by rw [h3, h2])

lemma k_P_pred' {x : ℕ} (hx : 1 ≤ x) : k (P x - 1) = (x - 1).bodd := by
  have h1 := P_lt_succ (x - 1)
  rw [Nat.sub_add_cancel hx] at h1
  exact k_run (by omega) (by rw [Nat.sub_add_cancel hx]; omega)

/-- No three equal consecutive letters (every run has length `≤ 2`). -/
def NoTriple : List Bool → Prop
  | a :: b :: c :: w => ¬ (a = b ∧ b = c) ∧ NoTriple (b :: c :: w)
  | _ => True

lemma NoTriple.drop3 {a b c : Bool} {w : List Bool} (h : NoTriple (a :: b :: c :: w)) :
    NoTriple w ∧ ¬ (a = b ∧ b = c) := by
  refine ⟨?_, h.1⟩
  match w, h with
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | _ :: _ :: _ :: _, h => exact h.2.2.2

/-- In a word with all runs of length `≤ 2`, each letter occurs at least `⌊|w|/3⌋` times, so every
shift-invariant measure on the smooth subshift has `μ[2] ∈ [1/3, 2/3]` (by taking frequencies). -/
theorem count_ge (x : Bool) (w : List Bool) (h : NoTriple w) : w.length / 3 ≤ w.count x := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    match w, h with
    | [], _ => subst hn; simp
    | [_], _ => subst hn; simp
    | [_, _], _ => subst hn; simp
    | a :: b :: c :: w, h =>
      obtain ⟨hw, habc⟩ := h.drop3
      simp only [List.length_cons] at hn
      have := ih w.length (by omega) w hw rfl
      have hx : 1 ≤ [a, b, c].count x := by
        cases x <;> cases a <;> cases b <;> cases c <;> simp_all
      have e : (a :: b :: c :: w).count x = [a, b, c].count x + w.count x := by
        rw [show a :: b :: c :: w = [a, b, c] ++ w from rfl, List.count_append]
      omega

lemma noTriple_cons {x : Bool} {l : List Bool} (hl : NoTriple l) (hx : l.head? ≠ some x) :
    NoTriple (x :: l) := by
  match l, hl, hx with
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | y :: z :: m, hl, hx => exact ⟨fun h => hx (by simp [h.1]), hl⟩

/-- The expansion `E_c(T)` has no run of length `> 2` (and starts with colour `c` when nonempty). -/
theorem noTriple_E : ∀ (w : List Bool) (b : Bool), NoTriple (E b w) ∧ (E b w).head? ≠ some (!b)
  | [], b => by simp [E]; trivial
  | x :: w, b => by
    obtain ⟨h1, h2⟩ := noTriple_E w (!b)
    simp only [Bool.not_not] at h2
    cases x
    · simp only [E, val, Bool.false_eq_true, ↓reduceIte, List.replicate, List.cons_append,
        List.nil_append]
      exact ⟨noTriple_cons h1 h2, by simp⟩
    · simp only [E, val, ↓reduceIte, List.replicate, List.cons_append, List.nil_append]
      refine ⟨?_, by simp⟩
      have h3 := noTriple_cons h1 h2
      match hE : E (!b) w, h1, h2, h3 with
      | [], _, _, _ => trivial
      | y :: m, _, h2, h3 => exact ⟨fun h => h2 (by simp [h.2]), h3⟩

lemma noTriple_tail {x : Bool} {w : List Bool} (h : NoTriple (x :: w)) : NoTriple w := by
  match w, h with
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, h => exact h.2

lemma noTriple_drop (n : ℕ) {w : List Bool} (h : NoTriple w) : NoTriple (w.drop n) := by
  induction n generalizing w with
  | zero => simpa using h
  | succ n ih =>
    cases w with
    | nil => simpa using h
    | cons x w => simpa using ih (noTriple_tail h)

lemma E_cons_head (b x : Bool) (w : List Bool) : ∃ r, E b (x :: w) = b :: r := by
  cases x <;> simp [E, val, List.replicate]

lemma E_snoc_last (b x : Bool) (w : List Bool) : ∃ r, E b (w ++ [x]) = r ++ [b ^^ w.length.bodd] := by
  rw [E_append]
  cases x
  · exact ⟨E b w, by simp [E, val]⟩
  · exact ⟨E b w ++ [b ^^ w.length.bodd], by simp [E, val, List.replicate]⟩

lemma E_inj : ∀ (b : Bool) (u v : List Bool), E b u = E b v → u = v
  | _, [], [] => fun _ => rfl
  | b, [], y :: v => by
    intro h; cases y <;> simp [E, val] at h
  | b, x :: u, [] => by
    intro h; cases x <;> simp [E, val] at h
  | b, x :: u, y :: v => by
    intro h
    have key : ∀ (c : Bool) (u : List Bool), E c u = [] ∨ ∃ t, E c u = c :: t := by
      intro c u; cases u with
      | nil => left; rfl
      | cons z u => right; cases z <;> simp [E, val]
    cases x <;> cases y <;> simp only [E, val, Bool.false_eq_true, ite_false, ite_true,
      List.replicate, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
    · rw [E_inj _ u v h]
    · rcases key (!b) u with h1 | ⟨t, h1⟩ <;> rw [h1] at h <;> simp at h
    · rcases key (!b) v with h1 | ⟨t, h1⟩ <;> rw [h1] at h <;> simp at h
    · rw [E_inj _ u v h]

lemma P_add_ge {x y : ℕ} (h : x ≤ y) : P x + (y - x) ≤ P y := by
  have := P_add_le x (y - x); rwa [Nat.add_sub_cancel' h] at this

lemma val_of_true {x : Bool} (h : x = true) : val x = 2 := by rw [h]; rfl

lemma P_add3 (t : ℕ) : P t + 4 ≤ P (t + 3) := by
  have e1 := P_succ t; have e2 := P_succ (t + 1); have e3 := P_succ (t + 2)
  rw [show t + 1 + 1 = t + 2 by omega] at e2
  rw [show t + 2 + 1 = t + 3 by omega] at e3
  have v1 := val_pos (k t); have v2 := val_pos (k (t + 1)); have v3 := val_pos (k (t + 2))
  rcases no_111 t with e | e | e <;> have := val_of_true e <;> omega

def left (a : ℕ) := P a - 1

def right (b : ℕ) := P b + 1

lemma left_grows {a : ℕ} (ha : 3 ≤ a) : a+1 ≤ left a := by
  have h := P_add_ge ha
  rw [show P 3 = 5 by decide] at h
  unfold left
  omega

end Kolakoski.Internal
