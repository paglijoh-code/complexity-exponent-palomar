module

public import ComplexityExponent.SmoothCount

@[expose] public section

/-!
# From the library to the public statement

The library works with words over `Bool`, and the public statement with words over `{1, 2}` and
with an arbitrary sequence that has the property `IsKolakoski`. This file translates the
definitions: `cod w` is the word over `{1, 2}` that is written as the list `w` of Booleans.
-/

namespace Kolakoski.Internal

open List Filter Topology

variable {a b c m n L : ℕ} {e : Bool} {u v w : List Bool} {s : ℝ}

/-- The word over `{1, 2}` with the Boolean word `w`. -/
def cod (w : List Bool) : List ℕ := w.map val

lemma val_inj : Function.Injective val := by intro x y; cases x <;> cases y <;> simp [val]

lemma cod_inj : Function.Injective cod := val_inj.list_map

lemma length_cod (w : List Bool) : (cod w).length = w.length := length_map _

lemma val_or (x : Bool) : val x = 1 ∨ val x = 2 := by cases x <;> simp [val]

lemma mem_cod {x : ℕ} (h : x ∈ cod w) : x = 1 ∨ x = 2 := by
  obtain ⟨y,-,rfl⟩ := mem_map.1 h; exact val_or y

lemma exists_cod : ∀ {w : List ℕ}, (∀ x ∈ w, x = 1 ∨ x = 2) → ∃ u, w = cod u
  | [], _ => ⟨[],rfl⟩
  | x :: w, h => by
    obtain ⟨u,rfl⟩ := exists_cod fun y hy => h y (mem_cons_of_mem _ hy)
    rcases h x mem_cons_self with rfl | rfl
    · exact ⟨false :: u,rfl⟩
    · exact ⟨true :: u,rfl⟩

/-! ### Occurrences and counts -/

lemma occursAt_cons {K : ℕ → ℕ} {x : ℕ} {w : List ℕ} :
    OccursAt K (x :: w) a ↔ K a = x ∧ OccursAt K w (a+1) := by
  constructor
  · intro h
    refine ⟨h 0 (Nat.succ_pos _),fun i hi => ?_⟩
    have := h (i+1) (by simpa using hi)
    rwa [getElem_cons_succ,show a+(i+1) = a+1+i by omega] at this
  · rintro ⟨h1,h2⟩ i hi
    cases i with
    | zero => simpa using h1
    | succ i =>
      rw [getElem_cons_succ,show a+(i+1) = a+1+i by omega]
      exact h2 i (by simpa using hi)

lemma occursAt_cod : ∀ (w : List Bool) (a : ℕ), OccursAt kval (cod w) a ↔ Occ w a
  | [], a => ⟨fun _ => by simp [Occ,seg_self],fun _ i hi => absurd hi (Nat.not_lt_zero i)⟩
  | x :: w, a => by
    rw [show cod (x :: w) = val x :: cod w from rfl,occursAt_cons,occ_cons,occursAt_cod w (a+1),
      kval,val_inj.eq_iff]

/-- A word that occurs in K is a word over {1, 2}. -/
lemma occursAt_letters {w : List ℕ} (h : OccursAt kval w a) : ∃ u, w = cod u := by
  refine exists_cod fun x hx => ?_
  obtain ⟨i,hi,rfl⟩ := getElem_of_mem hx
  rw [← h i hi]; exact val_or _

lemma language_eq : language kval = cod '' LK := by
  ext w
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨u,rfl⟩ := occursAt_letters h
    exact ⟨u,⟨a,(occursAt_cod u a).1 h⟩,rfl⟩
  · rintro ⟨u,⟨a,h⟩,rfl⟩
    exact ⟨a,(occursAt_cod u a).2 h⟩

lemma wordCount_cod (A : Set (List Bool)) (n : ℕ) : wordCount (cod '' A) n = (wn A n).card := by
  have : {w | w ∈ cod '' A ∧ w.length = n} = cod '' (wn A n : Set (List Bool)) := by
    ext w
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,l⟩
      exact ⟨u,mem_wn.2 ⟨by rwa [length_cod] at l,hu⟩,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨l,hu⟩ := mem_wn.1 hu
      exact ⟨⟨u,hu,rfl⟩,by rw [length_cod,l]⟩
  rw [wordCount,this,Set.ncard_image_of_injective _ cod_inj,Set.ncard_coe_finset]

/-! ### Upper Banach density -/

lemma startsInWindow_cod (w : List Bool) (a L : ℕ) :
    startsInWindow kval (cod w) a L = ct w a L := by
  classical
  rw [startsInWindow,ct,← Set.ncard_coe_finset]
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq,Finset.coe_filter,Finset.mem_range,occursAt_cod]

lemma maxStarts_cod (w : List Bool) (L : ℕ) : maxStarts kval (cod w) L = nu w L := by
  simp only [maxStarts,startsInWindow_cod,nu,iSup]

lemma density_cod (w : List Bool) : upperBanachDensity kval (cod w) = BD w := by
  simp only [upperBanachDensity,maxStarts_cod]
  have low : BddBelow (Set.range fun L : ℕ => (nu w (L+1) : ℝ)/((L+1 : ℕ) : ℝ)) :=
    ⟨0,by rintro _ ⟨L,rfl⟩; positivity⟩
  refine le_antisymm ?_ (le_ciInf fun L => BD_le w (Nat.succ_ne_zero L))
  refine ge_of_tendsto (BD_tendsto w) ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le' hL
  exact ciInf_le low L

/-- A word that does not occur has no starts. -/
lemma maxStarts_zero {w : List ℕ} (h : ∀ a, ¬ OccursAt kval w a) (L : ℕ) :
    maxStarts kval w L = 0 := by
  simp [maxStarts,startsInWindow,h]

lemma density_zero {w : List ℕ} (h : ∀ a, ¬ OccursAt kval w a) :
    upperBanachDensity kval w = 0 := by
  simp [upperBanachDensity,maxStarts_zero h]

lemma denseLanguage_eq : denseLanguage kval = cod '' LP := by
  ext w
  constructor
  · intro h
    have h : 0 < upperBanachDensity kval w := h
    by_cases q : ∃ a, OccursAt kval w a
    · obtain ⟨a,q⟩ := q
      obtain ⟨u,rfl⟩ := occursAt_letters q
      rw [density_cod] at h
      exact ⟨u,h,rfl⟩
    · rw [density_zero (not_exists.1 q)] at h
      exact absurd h (lt_irrefl _)
  · rintro ⟨u,h,rfl⟩
    change 0 < upperBanachDensity kval (cod u)
    rw [density_cod]; exact h

theorem density_limit {K : ℕ → ℕ} (hK : IsKolakoski K) (w : List ℕ) :
    Tendsto (fun L : ℕ => (maxStarts K w L : ℝ)/L) atTop (𝓝 (upperBanachDensity K w)) := by
  rw [eq_kval hK]
  by_cases q : ∃ a, OccursAt kval w a
  · obtain ⟨a,q⟩ := q
    obtain ⟨u,rfl⟩ := occursAt_letters q
    simp only [maxStarts_cod,density_cod]
    exact BD_tendsto u
  · simp [density_zero (not_exists.1 q),maxStarts_zero (not_exists.1 q)]

theorem dense_recurrent {K : ℕ → ℕ} (hK : IsKolakoski K) :
    denseLanguage K ⊆ recurrentLanguage K := by
  rw [eq_kval hK,denseLanguage_eq]
  rintro _ ⟨u,h,rfl⟩ m
  obtain ⟨a,h1,h2⟩ := LP_LI h m
  exact ⟨a,h1,(occursAt_cod u a).2 h2⟩

/-! ### Records -/

lemma spell_cod : ∀ (w : List Bool) (b : Bool), spell (val b) (cod w) = cod (E b w)
  | [], _ => rfl
  | x :: w, b => by
    have o : 3-val b = val (!b) := by cases b <;> rfl
    rw [show cod (x :: w) = val x :: cod w from rfl,spell,o,spell_cod w (!b),E,cod,cod,map_append,
      map_replicate]

lemma E_reverse : ∀ (w : List Bool) (e : Bool),
    (E e w.reverse).reverse = E (e ^^ (w.length+1).bodd) w
  | [], _ => rfl
  | x :: w, e => by
    have h1 : (e ^^ ((x :: w).length+1).bodd) = (e ^^ w.length.bodd) := by simp
    have h2 : (!(e ^^ w.length.bodd)) = (e ^^ (w.length+1).bodd) := by simp
    rw [reverse_cons,E_append,reverse_append,E_reverse w e,h1,E,length_reverse,E,E,append_nil,
      reverse_replicate,h2]

lemma paddedWord_cod (e : Bool) (w : List Bool) : paddedWord (val e) (cod w) = cod (Pd e w) := by
  have h : 1 :: ((cod w).reverse ++ [1]) = cod (false :: (w ++ [false])).reverse := by
    simp [cod,val]
  have l : (e ^^ ((false :: (w ++ [false])).length+1).bodd) = !(e ^^ w.length.bodd) := by simp
  rw [paddedWord,h,spell_cod,cod,← map_reverse,E_reverse,l,Pd,cod]

lemma recordWord_cod : ∀ p : List Bool, recordWord (cod p) = cod (Mk p)
  | [] => rfl
  | e :: p => by
    rw [show cod (e :: p) = val e :: cod p from rfl,recordWord,recordWord_cod p,paddedWord_cod,Mk]

lemma records_eq (k : ℕ) : records kval k = cod '' (layer RK k : Set (List Bool)) := by
  ext v
  constructor
  · rintro ⟨l,h,a,o⟩
    obtain ⟨p,rfl⟩ := exists_cod h
    rw [recordWord_cod,occursAt_cod] at o
    exact ⟨p,mem_layer.2 ⟨by rwa [length_cod] at l,a,o⟩,rfl⟩
  · rintro ⟨p,h,rfl⟩
    obtain ⟨l,a,o⟩ := mem_layer.1 h
    exact ⟨by rw [length_cod,l],fun _ h => mem_cod h,a,by rwa [recordWord_cod,occursAt_cod]⟩

lemma weightedCount_eq (k : ℕ) (s : ℝ) : weightedCount kval k s = Wt RK k s := by
  rw [weightedCount,records_eq,finsum_mem_image cod_inj.injOn,finsum_mem_coe_finset,Wt]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [recordWord_cod,length_cod,Y]

/-! ### Smooth words -/

lemma runLengths_const {c : ℕ} (hn : 0 < n) : runLengths (replicate n c) = [n] := by
  unfold runLengths
  rw [splitBy_of_isChain (by simp; omega) (isChain_replicate_of_rel n (by simp))]
  simp

/-- A run in front of a word that begins with another letter. -/
lemma runLengths_run {c : ℕ} {w : List ℕ} (hn : 0 < n) (h : ∀ d ∈ w.head?, c ≠ d) :
    runLengths (replicate n c ++ w) = n :: runLengths w := by
  have := runLengths_const (c := c) hn
  unfold runLengths at this ⊢
  rw [splitBy_append,map_append,this,singleton_append]
  intro d hd e he
  have : d = c := eq_of_mem_replicate (mem_of_getLast? hd)
  subst this
  exact beq_eq_false_iff_ne.mpr (h e he)

/-- Every nonempty word begins with a run. -/
lemma first_run : ∀ (w : List Bool) (a : Bool), ∃ n v, a :: w = replicate (n+1) a ++ v ∧
    v.head? ≠ some a ∧ v.length ≤ w.length
  | [], a => ⟨0,[],rfl,by simp,le_rfl⟩
  | b :: w, a => by
    by_cases h : b = a
    · subst h
      obtain ⟨n,v,h1,h2,h3⟩ := first_run w b
      exact ⟨n+1,v,by rw [h1]; rfl,h2,h3.trans (Nat.le_succ _)⟩
    · exact ⟨0,b :: w,rfl,by simpa using h,le_rfl⟩

lemma runLengths_cod (w : List Bool) : runLengths (cod w) = rl w := by
  induction l : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    cases w with
    | nil => rfl
    | cons a w =>
      obtain ⟨n,v,h1,h2,h3⟩ := first_run w a
      rw [length_cons] at l
      rw [h1,rl_rep_append a v h2 (n+1) (by omega),cod,map_append,map_replicate,
        runLengths_run (Nat.succ_pos n),← ih v.length (by omega) v rfl,cod]
      intro d hd e
      rw [head?_map] at hd
      obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 hd)
      exact h2 (by rw [hx,val_inj e])

lemma derivative_cod (h : ∀ r ∈ rl w, r ≤ 2) : derivative (cod w) = cod (Dw w) := by
  rw [derivative,runLengths_cod]
  change dl (d1 (rl w)) = cod (Dw w)
  rw [Dw,cod,List.map_map]
  refine (map_id _).symm.trans (map_congr_left fun r hr => ?_)
  have hr : r ∈ rl w := by
    refine (d1_suffix _).subset ?_
    unfold dl at hr
    split_ifs at hr
    · exact dropLast_subset _ hr
    · exact hr
  have h1 := h r hr
  have h2 := rl_pos w r hr
  obtain rfl | rfl : r = 1 ∨ r = 2 := by omega
  · rfl
  · rfl

lemma length_dl (r : List ℕ) : (dl r).length ≤ r.length := by
  unfold dl; split_ifs
  · rw [length_dropLast]; exact Nat.sub_le _ _
  · exact le_rfl

/-- The derivative of a nonempty word is shorter than the word. -/
lemma length_Dw (a : Bool) (w : List Bool) : (Dw (a :: w)).length ≤ w.length := by
  rw [Dw,length_map]
  refine (length_dl _).trans ?_
  have h := length_rl w
  rw [rl_cons]
  split_ifs with q
  · refine (d1_suffix _).length_le.trans ?_
    rcases e : rl w with _ | ⟨m,r⟩
    · cases w with
      | nil => simp at q
      | cons b w => simp [bump]
    · rw [e] at h; simpa [bump] using h
  · simpa [d1] using h

lemma iter_nil (w : List Bool) : Dw^[w.length] w = [] := by
  suffices H : ∀ (n : ℕ) (w : List Bool), w.length ≤ n → Dw^[n] w = [] from H _ w le_rfl
  intro n
  induction n with
  | zero => intro w h; exact length_eq_zero_iff.1 (Nat.le_zero.1 h)
  | succ n ih =>
    intro w h
    rw [Function.iterate_succ_apply]
    refine ih _ ?_
    cases w with
    | nil => exact Nat.zero_le _
    | cons a w => exact (length_Dw a w).trans (Nat.le_of_succ_le_succ h)

lemma iter_cod : ∀ (n : ℕ) (w : List Bool), (∀ m < n, ∀ r ∈ rl (Dw^[m] w), r ≤ 2) →
    derivative^[n] (cod w) = cod (Dw^[n] w)
  | 0, _, _ => rfl
  | n+1, w, h => by
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,derivative_cod (w := w) (h 0 (by omega))]
    exact iter_cod n _ fun m hm => h (m+1) (by omega)

lemma isSmooth_cod (w : List Bool) : IsSmooth (cod w) ↔ Smooth w := by
  constructor
  · rintro ⟨-,n,e,h⟩
    have H : ∀ m ≤ n, ∀ j < m, ∀ r ∈ rl (Dw^[j] w), r ≤ 2 := by
      intro m
      induction m with
      | zero => intro _ j hj; omega
      | succ m ih =>
        intro hm j hj r hr
        have low := ih (by omega)
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact low j hj r hr
        · refine h j (by omega) r ?_
          rwa [iter_cod j w low,runLengths_cod]
    refine smooth_of_iter n (cod_inj ?_) (H n le_rfl)
    rw [← iter_cod n w (H n le_rfl),e]; rfl
  · intro h
    refine ⟨fun _ hx => mem_cod hx,w.length,?_,fun m _ r hr => ?_⟩
    · rw [iter_cod _ w fun m _ => h m,iter_nil]; rfl
    · rw [iter_cod _ w fun m _ => h m,runLengths_cod] at hr
      exact h m r hr

lemma smooth_eq : {w | IsSmooth w} = cod '' LS := by
  ext w
  constructor
  · intro h
    obtain ⟨u,rfl⟩ := exists_cod (show IsSmooth w from h).1
    exact ⟨u,(isSmooth_cod u).1 h,rfl⟩
  · rintro ⟨u,h,rfl⟩
    exact (isSmooth_cod u).2 h

/-! ### The theorems -/

theorem main {K : ℕ → ℕ} (hK : IsKolakoski K) :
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
  rw [eq_kval hK]
  simp only [language_eq,denseLanguage_eq,smooth_eq,wordCount_cod,weightedCount_eq]
  obtain ⟨h1,h2,h3,h4,-⟩ := theorem_one_limits
  obtain ⟨b1,b2,b3⟩ := theorem_one_bounds
  refine ⟨dK,h1,h3,h4,b1,b2,b3,⟨lm RK,fun s hs => lm_limit dict_RK hs,fun s hs => ?_⟩,dA,h2,
    smooth_exponent⟩
  exact ⟨fun h => (unique_zero dict_RK).unique ⟨hs,h⟩ (ex_spec dict_RK),
    fun h => h ▸ (ex_spec dict_RK).2⟩

theorem intermediate {K : ℕ → ℕ} (hK : IsKolakoski K) {A : Set (List ℕ)}
    (h₁ : denseLanguage K ⊆ A) (h₂ : A ⊆ language K) {x : ℝ}
    (hx : Tendsto (fun n : ℕ => Real.log (wordCount (language K) n) / Real.log n) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => Real.log (wordCount A n) / Real.log n) atTop (𝓝 x) := by
  rw [eq_kval hK] at h₁ h₂ hx
  rw [language_eq] at h₂ hx
  rw [denseLanguage_eq] at h₁
  obtain ⟨B,hB,rfl⟩ := Set.subset_image_iff.1 h₂
  simp only [wordCount_cod] at hx ⊢
  rw [tendsto_nhds_unique hx theorem_one_limits.2.2.1]
  exact theorem_one ((Set.image_subset_image_iff cod_inj).1 h₁) hB

end Kolakoski.Internal
