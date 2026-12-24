module

public import LargeN.CoverDefs

@[expose] public section

/-!
# Step 5: the leftover arcs outside `W`
-/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

variable {V : Type}

/-! ## Large `m` -/

lemma s5_pow (c : ℝ) {x y : ℝ} (h : x < y) :
    ∀ᶠ m : ℕ in Filter.atTop, c * (m : ℝ) ^ x ≤ (m : ℝ) ^ y := by
  have h1 := ((tendsto_rpow_atTop (sub_pos.2 h)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop c
  filter_upwards [h1, Filter.eventually_ge_atTop 1] with m hm h0
  have hp : (0 : ℝ) < m := by exact_mod_cast h0
  have e : (m : ℝ) ^ y = (m : ℝ) ^ (y - x) * (m : ℝ) ^ x := by
    rw [← Real.rpow_add hp]; congr 1; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hp.le _)

lemma s5_exp : ∀ᶠ m : ℕ in Filter.atTop,
    4 * (m : ℝ) ^ 2 * Real.exp (-(m : ℝ) ^ (0.1 : ℝ) / 2) < 1 := by
  have h0 := ((tendsto_rpow_atTop (show (0 : ℝ) < 0.1 by norm_num)).comp
    tendsto_natCast_atTop_atTop).atTop_div_const (show (0 : ℝ) < 2 by norm_num)
  have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 20).comp h0).eventually_lt_const
    (show (0 : ℝ) < 1 / (4 * 2 ^ 20) by positivity)
  filter_upwards [h1] with m hm
  simp only [Function.comp] at hm
  have hp : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have e : (m : ℝ) ^ 2 = 2 ^ 20 * ((m : ℝ) ^ (0.1 : ℝ) / 2) ^ 20 := by
    rw [div_pow, ← Real.rpow_natCast ((m : ℝ) ^ (0.1 : ℝ)) 20, ← Real.rpow_mul hp,
      ← Real.rpow_natCast (m : ℝ) 2]
    norm_num
    ring
  rw [e, neg_div]
  rw [lt_div_iff₀ (by positivity)] at hm
  linarith

/-- All facts that need `m` large. `κ = ρ r²`, `ψ = r^{3/2}`, `t = m^{0.1}`. -/
lemma s5_large (C : ℝ) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∃ ψ t : ℝ, 0 < ψ ∧ 0 ≤ t ∧ 1 ≤ m ∧
    0 < rho m ∧ 0 < rr m ∧ 0 < (m : ℝ) ^ (0.48 : ℝ) ∧
    4 * (m : ℝ) ^ 2 * Real.exp (-t / 2) < 1 ∧
    (∀ D : ℝ, (m : ℝ) ^ (0.48 : ℝ) ≤ D → 12 * (C * (m : ℝ) ^ (1 / 8 : ℝ) +
      (m : ℝ) ^ (-9 * ea) * D) ≤ ψ * (rho m * rr m ^ 2 * D)) ∧
    (∀ X : ℝ, rho m * rr m ^ 2 * (m : ℝ) ^ (0.48 : ℝ) / 3 ≤ X → 2 * ψ * X + t ≤ X / 4) ∧
    ∀ Y : ℝ, 0.9 * rr m * rho m * (m : ℝ) ^ (0.48 : ℝ) ≤ Y →
      2 * ψ * Y + t ≤ (m : ℝ) ^ (-2 * ea) * Y := by
  have hea : ea = 1 / 10 ^ 5 := rfl
  have H := (s5_pow (24 * C) (x := 1 / 8) (y := -8 * ea + 0.48) (by rw [hea]; norm_num)).and
    ((s5_pow 24 (x := -9 * ea) (y := -8 * ea) (by rw [hea]; norm_num)).and
    ((s5_pow 16 (x := -3 * ea) (y := 0) (by rw [hea]; norm_num)).and
    ((s5_pow 24 (x := 0.1) (y := -5 * ea + 0.48) (by rw [hea]; norm_num)).and
    ((s5_pow 4 (x := -3 * ea) (y := -2 * ea) (by rw [hea]; norm_num)).and
    ((s5_pow 4 (x := 0.1) (y := -2 * ea + (-3 * ea + 0.48)) (by rw [hea]; norm_num)).and
    (s5_exp.and (Filter.eventually_ge_atTop 1)))))))
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 H
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hm₀ m hm
  have hp : (0 : ℝ) < m := by exact_mod_cast a8
  have e5 : rho m * rr m ^ 2 = (m : ℝ) ^ (-5 * ea) := by
    rw [rho, rr, sq, ← Real.rpow_add hp, ← Real.rpow_add hp]; congr 1; ring
  have e3 : rr m * rho m = (m : ℝ) ^ (-3 * ea) := by
    rw [rho, rr, ← Real.rpow_add hp]; congr 1; ring
  have e8 : (m : ℝ) ^ (-8 * ea) = (m : ℝ) ^ (-3 * ea) * (m : ℝ) ^ (-5 * ea) := by
    rw [← Real.rpow_add hp]; congr 1; ring
  rw [Real.rpow_add hp] at a1 a4 a6
  rw [Real.rpow_add hp] at a6
  rw [Real.rpow_zero] at a3
  have p3 := Real.rpow_pos_of_pos hp (-3 * ea)
  have p2 := Real.rpow_pos_of_pos hp (-2 * ea)
  have p5 := Real.rpow_pos_of_pos hp (-5 * ea)
  have p48 := Real.rpow_pos_of_pos hp (0.48 : ℝ)
  have p8 := Real.rpow_pos_of_pos hp (-8 * ea)
  have p1 := Real.rpow_pos_of_pos hp (0.1 : ℝ)
  refine ⟨(m : ℝ) ^ (-3 * ea), (m : ℝ) ^ (0.1 : ℝ), p3, p1.le, a8,
    Real.rpow_pos_of_pos hp _, Real.rpow_pos_of_pos hp _, p48, a7, ?_, ?_, ?_⟩
  · intro D hD
    rw [e5, ← mul_assoc, ← e8]
    have h1 := mul_le_mul_of_nonneg_left hD p8.le
    have h2 := mul_le_mul_of_nonneg_right a2 (p48.le.trans hD)
    linarith
  · intro X hX
    rw [e5] at hX
    have hX0 : 0 ≤ X := le_trans (by positivity) hX
    have h1 := mul_le_mul_of_nonneg_right a3 hX0
    linarith
  · intro Y hY
    rw [mul_assoc (0.9 : ℝ), e3] at hY
    have hY0 : 0 ≤ Y := le_trans (by positivity) hY
    have h1 := mul_le_mul_of_nonneg_right a5 hY0
    have h2 := mul_le_mul_of_nonneg_left hY p2.le
    have h3 : 0 < (m : ℝ) ^ (-2 * ea) * ((m : ℝ) ^ (-3 * ea) * (m : ℝ) ^ (0.48 : ℝ)) := by
      positivity
    linarith

/-! ## The process -/

/-- The two elements used when `b` picks `w`. -/
def s5u (b : V × V) (w : V) : Finset (V × V) := {(b.1, w), (b.2, w)}

lemma s5_mem_u {b : V × V} {w : V} {e : V × V} :
    e ∈ s5u b w ↔ (e.1 = b.1 ∨ e.1 = b.2) ∧ e.2 = w := by
  obtain ⟨x, y⟩ := e
  simp only [s5u, mem_insert, mem_singleton, Prod.mk.injEq]; tauto

/-- The elements of `A` that `b` can still pick. -/
def s5f (b : V × V) (A : Finset V) (X : Finset (V × V)) : Finset V :=
  {w ∈ A | (b.1, w) ∉ X ∧ (b.2, w) ∉ X}

/-- The element `{v} × Y` as a set of pairs. -/
def s5T (p : V × Finset V) : Finset (V × V) := p.2.image fun w => (p.1, w)

lemma s5_mem_T {p : V × Finset V} {e : V × V} : e ∈ s5T p ↔ e.1 = p.1 ∧ e.2 ∈ p.2 := by
  obtain ⟨x, y⟩ := e
  simp only [s5T, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨w, hw, rfl, rfl⟩; exact ⟨rfl, hw⟩
  · rintro ⟨h, hw⟩; exact ⟨y, hw, h.symm, rfl⟩

lemma s5_card_T (p : V × Finset V) : #(s5T p) = #p.2 :=
  card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2

/-- At least half of `A` is free. -/
lemma s5_free (b : V × V) (A : Finset V) (X : Finset (V × V))
    (h1 : (#(X ∩ s5T (b.1, A)) : ℝ) < #A / 4) (h2 : (#(X ∩ s5T (b.2, A)) : ℝ) < #A / 4) :
    (#A : ℝ) / 2 ≤ #(s5f b A X) := by
  have h : A ⊆ s5f b A X ∪ ((X ∩ s5T (b.1, A)).image Prod.snd ∪
      (X ∩ s5T (b.2, A)).image Prod.snd) := by
    intro w hw
    by_cases c1 : (b.1, w) ∈ X
    · exact mem_union_right _ (mem_union_left _ (mem_image.2
        ⟨(b.1, w), mem_inter.2 ⟨c1, s5_mem_T.2 ⟨rfl, hw⟩⟩, rfl⟩))
    by_cases c2 : (b.2, w) ∈ X
    · exact mem_union_right _ (mem_union_right _ (mem_image.2
        ⟨(b.2, w), mem_inter.2 ⟨c2, s5_mem_T.2 ⟨rfl, hw⟩⟩, rfl⟩))
    exact mem_union_left _ (mem_filter.2 ⟨hw, c1, c2⟩)
  have h3 : #A ≤ #(s5f b A X) + (#(X ∩ s5T (b.1, A)) + #(X ∩ s5T (b.2, A))) :=
    (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _))
  have h4 : (#A : ℝ) ≤ #(s5f b A X) + (#(X ∩ s5T (b.1, A)) + #(X ∩ s5T (b.2, A))) := by
    exact_mod_cast h3
  linarith

/-- The states after `b` picks. A state is the used set and the last pick. -/
def s5n (b : V × V) (A : Finset V) (s : Finset (V × V) × V) : Finset (Finset (V × V) × V) :=
  (s5f b A s.1).image fun w => (s.1 ∪ s5u b w, w)

lemma s5_card_n (b : V × V) (A : Finset V) (s) : #(s5n b A s) = #(s5f b A s.1) :=
  card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2

/-- The probability that `b` uses `e`. -/
def s5q (b : V × V) (A : Finset V) (e : V × V) : ℝ :=
  if (e.1 = b.1 ∨ e.1 = b.2) ∧ e.2 ∈ A then 2 / #A else 0

lemma s5_q_nonneg (b : V × V) (A : Finset V) (e : V × V) : 0 ≤ s5q b A e := by
  unfold s5q; split_ifs <;> positivity

/-- One step of the process satisfies the hypotheses of `SpreadRunStmt`. -/
lemma s5_step (b : V × V) (A : Finset V) (s : Finset (V × V) × V) (hA : A.Nonempty)
    (hf : (#A : ℝ) / 2 ≤ #(s5f b A s.1)) (𝓨 : Finset (V × Finset V)) :
    (s5n b A s).Nonempty ∧
      (∀ s' ∈ s5n b A s, s.1 ⊆ s'.1 ∧ ∀ T ∈ 𝓨.image s5T, #((s'.1 \ s.1) ∩ T) ≤ 1) ∧
      ∀ J : Finset (V × V), #J ≤ 1 →
        (#{s' ∈ s5n b A s | J ⊆ s'.1 \ s.1} : ℝ) ≤ (∏ e ∈ J, s5q b A e) * #(s5n b A s) := by
  have hA0 : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [← card_pos, s5_card_n]
    exact Nat.cast_pos.1 (lt_of_lt_of_le (half_pos hA0) hf)
  · intro s' hs'
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hs'
    refine ⟨subset_union_left, fun T hT => card_le_one.2 fun e he e' he' => ?_⟩
    obtain ⟨p, -, rfl⟩ := mem_image.1 hT
    simp only [mem_inter, mem_sdiff, mem_union, s5_mem_T, s5_mem_u] at he he'
    have h1 : e.2 = w := by tauto
    have h2 : e'.2 = w := by tauto
    exact Prod.ext (he.2.1.trans he'.2.1.symm) (h1.trans h2.symm)
  · intro J hJ
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hJ with h | h
    · rw [card_eq_zero.1 h]; simp
    obtain ⟨e, rfl⟩ := card_eq_one.1 h
    rw [prod_singleton]
    have key : ∀ s' ∈ s5n b A s, {e} ⊆ s'.1 \ s.1 →
        s' = (s.1 ∪ s5u b e.2, e.2) ∧ (e.1 = b.1 ∨ e.1 = b.2) ∧ e.2 ∈ A := by
      intro s' hs' hJ'
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hs'
      rw [singleton_subset_iff, mem_sdiff, mem_union, s5_mem_u] at hJ'
      have h1 : (e.1 = b.1 ∨ e.1 = b.2) ∧ e.2 = w := by tauto
      obtain ⟨h2, rfl⟩ := h1
      exact ⟨rfl, h2, (mem_filter.1 hw).1⟩
    by_cases hq : (e.1 = b.1 ∨ e.1 = b.2) ∧ e.2 ∈ A
    · have h1 : #{s' ∈ s5n b A s | {e} ⊆ s'.1 \ s.1} ≤ 1 :=
        card_le_one.2 fun x hx y hy => by
          rw [mem_filter] at hx hy
          exact (key x hx.1 hx.2).1.trans (key y hy.1 hy.2).1.symm
      have h2 : (1 : ℝ) ≤ s5q b A e * #(s5n b A s) := by
        rw [s5q, if_pos hq, s5_card_n]
        calc (1 : ℝ) = 2 / #A * (#A / 2) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hf (by positivity)
      exact le_trans (by exact_mod_cast h1) h2
    · rw [filter_eq_empty_iff.2 fun s' hs' hJ' => hq (key s' hs' hJ').2]
      simpa using mul_nonneg (s5_q_nonneg b A e) (Nat.cast_nonneg _)

/-- The process along an enumeration. -/
lemma s5_run (hP : SpreadRunStmt) (N : ℕ) (b : ℕ → V × V) (A : ℕ → Finset V)
    (𝓨 : Finset (V × Finset V)) (ψ t : ℝ) (ht : 0 ≤ t)
    (h𝓨 : (#𝓨 : ℝ) * Real.exp (-t / 2) < 1)
    (h1 : ∀ i < N, ((b i).1, A i) ∈ 𝓨 ∧ ((b i).2, A i) ∈ 𝓨)
    (hA : ∀ i < N, (A i).Nonempty ∧ 2 * ψ * #(A i) + t ≤ #(A i) / 4)
    (hq : ∀ e, ∑ i ∈ range N, s5q (b i) (A i) e ≤ ψ) :
    ∃ c : ℕ → V, (∀ i < N, c i ∈ A i) ∧
      (∀ i < N, ∀ j < i, ∀ e ∈ s5u (b j) (c j), e ∉ s5u (b i) (c i)) ∧
      ∀ p ∈ 𝓨, (#{w ∈ p.2 | ∃ i < N, (p.1, w) ∈ s5u (b i) (c i)} : ℝ) < 2 * ψ * #p.2 + t := by
  have h𝓨' : ((#(∅ : Finset (Finset (V × V))) : ℕ) : ℝ) * ψ ^ 1 +
      #(𝓨.image s5T) * Real.exp (-t / 2) < 1 := by
    rw [card_empty, Nat.cast_zero, zero_mul, zero_add]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) h𝓨
    exact_mod_cast card_image_le
  obtain ⟨σ, h0, hs, hT, -⟩ := hP (Finset (V × V) × V) (V × V) N (fun i => s5n (b i) (A i))
    Prod.fst (fun i => s5q (b i) (A i)) ψ t (𝓨.image s5T) ∅ 1 (∅, (b 0).1)
    (fun i e => s5_q_nonneg _ _ _) hq rfl le_rfl (by simp) ht h𝓨' (by
      intro i hi s hs
      have g : ∀ v, (v, A i) ∈ 𝓨 → (#(s.1 ∩ s5T (v, A i)) : ℝ) < #(A i) / 4 := fun v hv => by
        have := hs _ (mem_image_of_mem s5T hv)
        rw [s5_card_T] at this
        convert this.trans_le (hA i hi).2
      convert s5_step _ _ _ (hA i hi).1 (s5_free _ _ _ (g _ (h1 i hi).1) (g _ (h1 i hi).2)) 𝓨)
  have hstep : ∀ i < N, (σ (i + 1)).2 ∈ s5f (b i) (A i) (σ i).1 ∧
      (σ (i + 1)).1 = (σ i).1 ∪ s5u (b i) (σ (i + 1)).2 := by
    intro i hi
    obtain ⟨w, hw, e⟩ := mem_image.1 (hs i hi)
    rw [← e]; exact ⟨hw, rfl⟩
  have hsub : ∀ i ≤ N, ∀ j < i, s5u (b j) (σ (j + 1)).2 ⊆ (σ i).1 := by
    intro i
    induction i with
    | zero => intro _ j hj; omega
    | succ i ih =>
      intro hi j hj
      rw [(hstep i hi).2]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · exact (ih (by omega) j h).trans subset_union_left
      · exact subset_union_right
  refine ⟨fun i => (σ (i + 1)).2, fun i hi => (mem_filter.1 (hstep i hi).1).1, ?_, ?_⟩
  · intro i hi j hj e he he'
    have h2 := hsub i hi.le j hj he
    have h3 := (mem_filter.1 (hstep i hi).1).2
    obtain ⟨h4, h5⟩ := s5_mem_u.1 he'
    obtain ⟨x, y⟩ := e
    simp only at h4 h5
    subst h5
    rcases h4 with rfl | rfl
    · exact h3.1 h2
    · exact h3.2 h2
  · intro p hp
    have h2 := hT N le_rfl _ (mem_image_of_mem s5T hp)
    rw [s5_card_T] at h2
    refine lt_of_le_of_lt ?_ h2
    have : #{w ∈ p.2 | ∃ i < N, (p.1, w) ∈ s5u (b i) (σ (i + 1)).2} ≤ #((σ N).1 ∩ s5T p) := by
      refine card_le_card_of_injOn (fun w => (p.1, w)) ?_ fun _ _ _ _ h => (Prod.mk.inj h).2
      intro w hw
      obtain ⟨h3, i, hi, h4⟩ := mem_filter.1 (mem_coe.1 hw)
      exact mem_coe.2 (mem_inter.2 ⟨hsub N le_rfl i hi h4, s5_mem_T.2 ⟨rfl, h3⟩⟩)
    convert Nat.cast_le (α := ℝ).2 this

/-- The process for a finite set `Λ`, without the order. -/
lemma s5_process (hP : SpreadRunStmt) (Λ : Finset (V × V)) (A : V × V → Finset V)
    (𝓨 : Finset (V × Finset V)) (ψ t : ℝ) (ht : 0 ≤ t)
    (h𝓨 : (#𝓨 : ℝ) * Real.exp (-t / 2) < 1)
    (h1 : ∀ b ∈ Λ, (b.1, A b) ∈ 𝓨 ∧ (b.2, A b) ∈ 𝓨)
    (hA : ∀ b ∈ Λ, (A b).Nonempty ∧ 2 * ψ * #(A b) + t ≤ #(A b) / 4)
    (hq : ∀ e, ∑ b ∈ Λ, s5q b (A b) e ≤ ψ) :
    ∃ c : V × V → V, (∀ b ∈ Λ, c b ∈ A b) ∧
      (∀ b ∈ Λ, ∀ b' ∈ Λ, b ≠ b' → ∀ e ∈ s5u b (c b), e ∉ s5u b' (c b')) ∧
      ∀ p ∈ 𝓨, (#{w ∈ p.2 | ∃ b ∈ Λ, (p.1, w) ∈ s5u b (c b)} : ℝ) < 2 * ψ * #p.2 + t := by
  rcases Λ.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · by_cases hV : Nonempty V
    · obtain ⟨v⟩ := hV
      obtain ⟨c, -, -, h⟩ := s5_run hP 0 (fun _ => (v, v)) (fun _ => ∅) 𝓨 ψ t ht h𝓨
        (by simp) (by simp) (by simpa using hq)
      exact ⟨fun _ => v, by simp, by simp, by simpa using h⟩
    · exact ⟨fun b => b.1, by simp, by simp, fun p => (hV ⟨p.1⟩).elim⟩
  let b : ℕ → V × V := fun i => if h : i < #Λ then (Λ.equivFin.symm ⟨i, h⟩ : V × V) else b₀
  let k : V × V → ℕ := fun x => if h : x ∈ Λ then (Λ.equivFin ⟨x, h⟩ : ℕ) else 0
  have hb : ∀ i < #Λ, b i ∈ Λ := fun i hi => by simp only [b, dif_pos hi]; exact coe_mem _
  have hk : ∀ x ∈ Λ, k x < #Λ := fun x hx => by simp only [k, dif_pos hx]; exact Fin.is_lt _
  have hbk : ∀ x ∈ Λ, b (k x) = x := fun x hx => by
    have := hk x hx
    simp only [b, dif_pos this]
    simp only [k, dif_pos hx, Fin.eta, Equiv.symm_apply_apply]
  have hkb : ∀ i < #Λ, k (b i) = i := fun i hi => by
    have := hb i hi
    simp only [k, dif_pos this]
    simp only [b, dif_pos hi, Subtype.coe_eta, Equiv.apply_symm_apply]
  obtain ⟨c, c1, c2, c3⟩ := s5_run hP #Λ b (fun i => A (b i)) 𝓨 ψ t ht h𝓨
    (fun i hi => h1 _ (hb i hi)) (fun i hi => hA _ (hb i hi)) (fun e => by
      refine le_trans (le_of_eq ?_) (hq e)
      exact sum_bij' (fun i _ => b i) (fun x _ => k x) (fun i hi => hb i (mem_range.1 hi))
        (fun x hx => mem_range.2 (hk x hx)) (fun i hi => hkb i (mem_range.1 hi)) hbk
        (fun i _ => rfl))
  refine ⟨fun x => c (k x), fun x hx => ?_, fun x hx y hy n e he he' => ?_, fun p hp => ?_⟩
  · have := c1 _ (hk x hx); rwa [hbk x hx] at this
  · have n' : k x ≠ k y := fun h => n (by rw [← hbk x hx, h, hbk y hy])
    rcases lt_or_gt_of_ne n' with h | h
    · exact c2 _ (hk y hy) _ h e (by rwa [hbk x hx]) (by rwa [hbk y hy])
    · exact c2 _ (hk x hx) _ h e (by rwa [hbk y hy]) (by rwa [hbk x hx])
  · refine lt_of_le_of_lt ?_ (c3 p hp)
    refine Nat.cast_le.2 (card_le_card fun w hw => ?_)
    obtain ⟨h2, x, hx, h3⟩ := mem_filter.1 hw
    exact mem_filter.2 ⟨h2, k x, hk x hx, by rwa [hbk x hx]⟩

/-! ## Translation -/

lemma s5_mem_nb {adj : V → V → Prop} {U : Finset V} {s : Bool} {v w : V} :
    w ∈ nb adj U s v ↔ w ∈ U ∧ if s then adj v w else adj w v := by
  cases s <;> simp [nb]

/-- The set `A_b`. -/
def s5A (adj R : V → V → Prop) (U W : Finset V) (b : V × V) : Finset V :=
  if #(nb adj U false b.2) ≤ #(nb adj U true b.1) then
    {w ∈ nb adj W true b.1 | R b.1 w ∧ R b.2 w} else {w ∈ nb adj W false b.2 | R b.1 w ∧ R b.2 w}

/-- The set `Λ`. -/
def s5L (adj G : V → V → Prop) (U W : Finset V) (τ : ℝ) (M : Finset (Finset V)) :
    Finset (V × V) :=
  {b ∈ (U \ W) ×ˢ (U \ W) | adj b.1 b.2 ∧ G b.1 b.2 ∧ ¬ Cov M b.1 b.2 ∧
    ¬ ((#(nb adj U true b.1) : ℝ) < τ ∧ (#(nb adj U false b.2) : ℝ) < τ)}

/-- The triple of `b` and its pick. -/
def s5t (c : V × V → V) (b : V × V) : Finset V := {b.1, b.2, c b}

/-- A pair in a triple is `b` or is used by `b`. -/
lemma s5_pair {c : V × V → V} {b : V × V} {x y : V} (n : x ≠ y) (hx : x ∈ s5t c b)
    (hy : y ∈ s5t c b) : (x = b.1 ∧ y = b.2) ∨ (x = b.2 ∧ y = b.1) ∨ (x, y) ∈ s5u b (c b) ∨
      (y, x) ∈ s5u b (c b) := by
  simp only [s5t, mem_insert, mem_singleton] at hx hy
  simp only [s5_mem_u]
  rcases hx with rfl | rfl | rfl <;> rcases hy with h | h | h <;> simp_all

/-- A sum over one star. -/
lemma s5_star {β : Type} (L : Finset β) (a : β → ℝ) {k D X ψ : ℝ} (hk : 0 < k) (hD : 0 < D)
    (h : ∀ b ∈ L, k * D / 3 ≤ a b) (hc : (#L : ℝ) ≤ X) (hX : 12 * X ≤ ψ * (k * D)) :
    ∑ b ∈ L, 2 / a b ≤ ψ / 2 := by
  have hp : 0 < k * D := mul_pos hk hD
  calc ∑ b ∈ L, 2 / a b ≤ ∑ _b ∈ L, 6 / (k * D) := sum_le_sum fun b hb => by
        have h1 := h b hb
        rw [div_le_div_iff₀ (by linarith) hp]; linarith
    _ = #L * 6 / (k * D) := by rw [sum_const, nsmul_eq_mul, mul_div_assoc]
    _ ≤ ψ / 2 := by rw [div_le_iff₀ hp]; linarith

variable {adj H G R : V → V → Prop} {U W : Finset V} {x : Finset V → ℝ} {τ z ε δ' C : ℝ} {k₀ : ℕ}
  {M : Finset (Finset V)}

lemma s5_mem_L {b : V × V} : b ∈ s5L adj G U W τ M ↔ (b.1 ∈ U \ W ∧ b.2 ∈ U \ W) ∧
    adj b.1 b.2 ∧ G b.1 b.2 ∧ ¬ Cov M b.1 b.2 ∧
    ¬ ((#(nb adj U true b.1) : ℝ) < τ ∧ (#(nb adj U false b.2) : ℝ) < τ) := by
  rw [s5L, mem_filter, mem_product]

lemma s5_mem_A (hT : IsTour adj) (hW : WROK adj U H G x τ z ε δ' W R) {b : V × V} {w : V}
    (hb : b ∈ s5L adj G U W τ M) (hw : w ∈ s5A adj R U W b) :
    w ∈ W ∧ R b.1 w ∧ R b.2 w ∧ Tr adj {b.1, b.2, w} := by
  obtain ⟨⟨h1, h2⟩, h3, -⟩ := s5_mem_L.1 hb
  unfold s5A at hw
  split_ifs at hw
  · obtain ⟨h4, h5, h6⟩ := mem_filter.1 hw
    obtain ⟨h7, h8⟩ := s5_mem_nb.1 h4
    exact ⟨h7, h5, h6, hT.tr_out h3 (by simpa using h8)
      fun e => (mem_sdiff.1 h2).2 (e ▸ h7)⟩
  · obtain ⟨h4, h5, h6⟩ := mem_filter.1 hw
    obtain ⟨h7, h8⟩ := s5_mem_nb.1 h4
    refine ⟨h7, h5, h6, ?_⟩
    rw [insert_comm]
    exact hT.tr_in h3 (by simpa using h8) fun e => (mem_sdiff.1 h1).2 (e ▸ h7)

lemma s5_card_A (hT : IsTour adj) (hW : WROK adj U H G x τ z ε δ' W R) (h0 : 0 < rho #U)
    {b : V × V} (hb : b ∈ s5L adj G U W τ M) :
    rho #U * rr #U ^ 2 * max (#(nb adj U true b.1) : ℝ) τ / 3 ≤ #(s5A adj R U W b) ∧
    rho #U * rr #U ^ 2 * max (#(nb adj U false b.2) : ℝ) τ / 3 ≤ #(s5A adj R U W b) := by
  obtain ⟨⟨h1, h2⟩, h3, -, -, h4⟩ := s5_mem_L.1 hb
  have hk : 0 ≤ rho #U * rr #U ^ 2 := by positivity
  have n := hT.ne h3
  have key : ∀ D B : ℝ, D ≤ B → rho #U * rr #U ^ 2 * D / 3 ≤ rho #U * rr #U ^ 2 * B / 3 :=
    fun D B h => by have := mul_le_mul_of_nonneg_left h hk; linarith
  unfold s5A
  split_ifs with c
  · have c' : (#(nb adj U false b.2) : ℝ) ≤ #(nb adj U true b.1) := by exact_mod_cast c
    have h5 : τ ≤ #(nb adj U true b.1) := by
      by_contra h; exact h4 ⟨not_le.1 h, c'.trans_lt (not_le.1 h)⟩
    have h6 := hW.ab _ h1 _ h2 n _ (mem_sdiff.1 h1).1 true h5
    exact ⟨(key _ _ (max_le le_rfl h5)).trans h6, (key _ _ (max_le c' h5)).trans h6⟩
  · have c' : (#(nb adj U true b.1) : ℝ) ≤ #(nb adj U false b.2) := by
      exact_mod_cast (not_le.1 c).le
    have h5 : τ ≤ #(nb adj U false b.2) := by
      by_contra h; exact h4 ⟨c'.trans_lt (not_le.1 h), not_le.1 h⟩
    have h6 := hW.ab _ h1 _ h2 n _ (mem_sdiff.1 h2).1 false h5
    exact ⟨(key _ _ (max_le c' h5)).trans h6, (key _ _ (max_le le_rfl h5)).trans h6⟩

/-- A pair of `Λ` is counted in `dag1`. -/
lemma s5_JJ (hW : WROK adj U H G x τ z ε δ' W R) {u v : V} (hu : u ∈ U \ W) (hv : v ∈ U \ W)
    (h : G u v) : JJ G R W u v :=
  ⟨h, fun e => (mem_sdiff.1 hu).2 e.1, fun e => (mem_sdiff.1 hv).2 (hW.rsub _ _ e).2.1,
    fun e => (mem_sdiff.1 hu).2 (hW.rsub _ _ e).2.1⟩

/-- The rates at one element sum to at most `ψ`. -/
lemma s5_rate (hT : IsTour adj) (hG : GOK U H G k₀) (hW : WROK adj U H G x τ z ε δ' W R)
    (hM : MOK adj U W G R C M) (h0 : 0 < rho #U) (h0' : 0 < rr #U) (hτ : 0 < τ) {ψ : ℝ}
    (hψ : 0 < ψ) (hX : ∀ D : ℝ, τ ≤ D → 12 * (C * (#U : ℝ) ^ (1 / 8 : ℝ) +
      (#U : ℝ) ^ (-9 * ea) * D) ≤ ψ * (rho #U * rr #U ^ 2 * D)) (e : V × V) :
    ∑ b ∈ s5L adj G U W τ M, s5q b (s5A adj R U W b) e ≤ ψ := by
  set L := s5L adj G U W τ M with hL
  have hk : 0 < rho #U * rr #U ^ 2 := by positivity
  have hD : ∀ s, (0 : ℝ) < max (#(nb adj U s e.1) : ℝ) τ := fun s => lt_max_of_lt_right hτ
  have hdeg : ∀ s, C * (#U : ℝ) ^ (1 / 8 : ℝ) + (#U : ℝ) ^ (-9 * ea) * #(nb adj (U \ W) s e.1) ≤
      C * (#U : ℝ) ^ (1 / 8 : ℝ) + (#U : ℝ) ^ (-9 * ea) * max (#(nb adj U s e.1) : ℝ) τ := by
    intro s
    have h1 : #(nb adj (U \ W) s e.1) ≤ #(nb adj U s e.1) := card_le_card fun w hw => by
      rw [s5_mem_nb] at hw ⊢; exact ⟨(mem_sdiff.1 hw.1).1, hw.2⟩
    have h2 : (#(nb adj (U \ W) s e.1) : ℝ) ≤ max (#(nb adj U s e.1) : ℝ) τ :=
      (Nat.cast_le.2 h1).trans (le_max_left _ _)
    have h3 : (0 : ℝ) ≤ (#U : ℝ) ^ (-9 * ea) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have := mul_le_mul_of_nonneg_left h2 h3
    linarith
  have h1 : ∑ b ∈ L with b.1 = e.1, 2 / (#(s5A adj R U W b) : ℝ) ≤ ψ / 2 := by
    rcases (L.filter fun b => b.1 = e.1).eq_empty_or_nonempty with h | ⟨b₀, hb₀⟩
    · rw [h, sum_empty]; positivity
    have hu : e.1 ∈ U := by
      obtain ⟨h, h'⟩ := mem_filter.1 hb₀
      rw [← h']; exact (mem_sdiff.1 (s5_mem_L.1 h).1.1).1
    refine s5_star _ _ hk (hD true) (fun b hb => ?_) (le_trans ?_ ((hM.dag1 _ hu true).trans
      (hdeg true))) (hX _ (le_max_right _ _))
    · obtain ⟨h, h'⟩ := mem_filter.1 hb
      rw [← h']; exact (s5_card_A hT hW h0 h).1
    · refine Nat.cast_le.2 (card_le_card_of_injOn Prod.snd (fun b hb => ?_)
        fun b hb b' hb' h => Prod.ext ?_ h)
      · obtain ⟨h, h'⟩ := mem_filter.1 (mem_coe.1 hb)
        obtain ⟨⟨g1, g2⟩, g3, g4, g5, -⟩ := s5_mem_L.1 h
        rw [← h']
        exact mem_coe.2 (mem_filter.2 ⟨s5_mem_nb.2 ⟨g2, by simpa using g3⟩, s5_JJ hW g1 g2 g4, g5⟩)
      · exact (mem_filter.1 (mem_coe.1 hb)).2.trans (mem_filter.1 (mem_coe.1 hb')).2.symm
  have h2 : ∑ b ∈ L with b.2 = e.1, 2 / (#(s5A adj R U W b) : ℝ) ≤ ψ / 2 := by
    rcases (L.filter fun b => b.2 = e.1).eq_empty_or_nonempty with h | ⟨b₀, hb₀⟩
    · rw [h, sum_empty]; positivity
    have hu : e.1 ∈ U := by
      obtain ⟨h, h'⟩ := mem_filter.1 hb₀
      rw [← h']; exact (mem_sdiff.1 (s5_mem_L.1 h).1.2).1
    refine s5_star _ _ hk (hD false) (fun b hb => ?_) (le_trans ?_ ((hM.dag1 _ hu false).trans
      (hdeg false))) (hX _ (le_max_right _ _))
    · obtain ⟨h, h'⟩ := mem_filter.1 hb
      rw [← h']; exact (s5_card_A hT hW h0 h).2
    · refine Nat.cast_le.2 (card_le_card_of_injOn Prod.fst (fun b hb => ?_)
        fun b hb b' hb' h => Prod.ext h ?_)
      · obtain ⟨h, h'⟩ := mem_filter.1 (mem_coe.1 hb)
        obtain ⟨⟨g1, g2⟩, g3, g4, g5, -⟩ := s5_mem_L.1 h
        rw [← h']
        exact mem_coe.2 (mem_filter.2 ⟨s5_mem_nb.2 ⟨g1, by simpa using g3⟩,
          s5_JJ hW g2 g1 (hG.symm _ _ g4), fun h => g5 h.symm⟩)
      · exact (mem_filter.1 (mem_coe.1 hb)).2.trans (mem_filter.1 (mem_coe.1 hb')).2.symm
  calc ∑ b ∈ L, s5q b (s5A adj R U W b) e
      ≤ ∑ b ∈ L, ((if b.1 = e.1 then 2 / (#(s5A adj R U W b) : ℝ) else 0) +
          if b.2 = e.1 then 2 / (#(s5A adj R U W b) : ℝ) else 0) := sum_le_sum fun b _ => by
        have h3 : (0 : ℝ) ≤ 2 / #(s5A adj R U W b) := by positivity
        unfold s5q
        by_cases c1 : b.1 = e.1 <;> by_cases c2 : b.2 = e.1 <;>
          simp only [c1, c2, if_true, if_false, eq_comm (a := e.1)] <;> split_ifs <;>
          first | linarith | (exfalso; tauto)
    _ ≤ ψ := by rw [sum_add_distrib, ← sum_filter, ← sum_filter]; linarith

/-- The picks give the packing `M₁`. -/
lemma s5_M1 (hT : IsTour adj) (hG : GOK U H G k₀) (hW : WROK adj U H G x τ z ε δ' W R)
    (hM : MOK adj U W G R C M) (c : V × V → V)
    (h1 : ∀ b ∈ s5L adj G U W τ M, c b ∈ s5A adj R U W b)
    (h2 : ∀ b ∈ s5L adj G U W τ M, ∀ b' ∈ s5L adj G U W τ M, b ≠ b' → ∀ e ∈ s5u b (c b),
      e ∉ s5u b' (c b'))
    (h3 : ∀ v ∈ U \ W, ∀ s, τ ≤ #(nb adj U s v) →
      (#{w ∈ {w ∈ nb adj W s v | R v w} | ∃ b ∈ s5L adj G U W τ M, (v, w) ∈ s5u b (c b)} : ℝ) ≤
        (#U : ℝ) ^ (-2 * ea) * #{w ∈ nb adj W s v | R v w}) :
    M1OK adj U W G R τ M ((s5L adj G U W τ M).image (s5t c)) := by
  set L := s5L adj G U W τ M with hL
  have hu : ∀ b ∈ L, ∀ v w, (v, w) ∈ s5u b (c b) → v ∈ U \ W ∧ w ∈ W ∧ R v w := by
    intro b hb v w h
    obtain ⟨h4, h5⟩ := s5_mem_u.1 h
    simp only at h4 h5
    obtain ⟨a1, a2, a3, -⟩ := s5_mem_A hT hW hb (h1 b hb)
    obtain ⟨⟨g1, g2⟩, -⟩ := s5_mem_L.1 hb
    subst h5
    rcases h4 with rfl | rfl
    · exact ⟨g1, a1, a2⟩
    · exact ⟨g2, a1, a3⟩
  have hcov : ∀ x y, Cov (L.image (s5t c)) x y → ∃ b ∈ L, (x = b.1 ∧ y = b.2) ∨
      (x = b.2 ∧ y = b.1) ∨ (x, y) ∈ s5u b (c b) ∨ (y, x) ∈ s5u b (c b) := by
    rintro x y ⟨n, T, hT', hx, hy⟩
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hT'
    exact ⟨b, hb, s5_pair n hx hy⟩
  have hR : ∀ v w, R v w → ¬ Cov M v w := fun v w h h' => (hM.cov _ _ h').2.2.1 h
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro T hT'
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hT'
    obtain ⟨a1, -, -, a4⟩ := s5_mem_A hT hW hb (h1 b hb)
    obtain ⟨⟨g1, g2⟩, -⟩ := s5_mem_L.1 hb
    refine ⟨?_, a4⟩
    intro v hv
    simp only [s5t, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact (mem_sdiff.1 g1).1
    · exact (mem_sdiff.1 g2).1
    · exact hW.sub a1
  · intro T hT1 T' hT2 n
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hT1
    obtain ⟨b', hb', rfl⟩ := mem_image.1 hT2
    have nb' : b ≠ b' := fun h => n (by rw [h])
    by_contra hc
    obtain ⟨x, hx, y, hy, nxy⟩ := one_lt_card.1 (not_le.1 hc)
    rw [mem_inter] at hx hy
    obtain ⟨⟨g1, g2⟩, g3, -⟩ := s5_mem_L.1 hb
    obtain ⟨⟨g1', g2'⟩, g3', -⟩ := s5_mem_L.1 hb'
    rw [mem_sdiff] at g1 g2 g1' g2'
    rcases s5_pair nxy hx.1 hy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | p | p <;>
      rcases s5_pair nxy hx.2 hy.2 with ⟨q1, q2⟩ | ⟨q1, q2⟩ | q | q
    · exact nb' (Prod.ext q1 q2)
    · rw [← q1, ← q2] at g3'; exact hT.asymm g3 g3'
    · exact g2.2 (hu _ hb' _ _ q).2.1
    · exact g1.2 (hu _ hb' _ _ q).2.1
    · rw [← q1, ← q2] at g3'; exact hT.asymm g3 g3'
    · exact nb' (Prod.ext q2 q1)
    · exact g1.2 (hu _ hb' _ _ q).2.1
    · exact g2.2 (hu _ hb' _ _ q).2.1
    · exact g2'.2 (q2 ▸ (hu _ hb _ _ p).2.1)
    · exact g1'.2 (q2 ▸ (hu _ hb _ _ p).2.1)
    · exact h2 b hb b' hb' nb' _ p q
    · exact (mem_sdiff.1 (hu _ hb _ _ p).1).2 (hu _ hb' _ _ q).2.1
    · exact g1'.2 (q1 ▸ (hu _ hb _ _ p).2.1)
    · exact g2'.2 (q1 ▸ (hu _ hb _ _ p).2.1)
    · exact (mem_sdiff.1 (hu _ hb _ _ p).1).2 (hu _ hb' _ _ q).2.1
    · exact h2 b hb b' hb' nb' _ p q
  · intro x y h
    obtain ⟨b, hb, h⟩ := hcov x y h
    obtain ⟨⟨g1, g2⟩, g3, g4, g5, -⟩ := s5_mem_L.1 hb
    rw [mem_sdiff] at g1 g2
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | p | p
    · exact ⟨g4, g5, fun h => g1.2 h.1, fun h => (g1.2 h).elim, fun h => (g2.2 h).elim⟩
    · exact ⟨hG.symm _ _ g4, fun h => g5 h.symm, fun h => g1.2 h.2, fun h => (g2.2 h).elim,
        fun h => (g1.2 h).elim⟩
    · obtain ⟨p1, p2, p3⟩ := hu _ hb _ _ p
      rw [mem_sdiff] at p1
      exact ⟨(hW.rsub _ _ p3).2.2, hR _ _ p3, fun h => p1.2 h.1, fun h => (p1.2 h).elim,
        fun _ => p3⟩
    · obtain ⟨p1, p2, p3⟩ := hu _ hb _ _ p
      rw [mem_sdiff] at p1
      exact ⟨hG.symm _ _ (hW.rsub _ _ p3).2.2, fun h => hR _ _ p3 h.symm, fun h => p1.2 h.2,
        fun _ => p3, fun h => (p1.2 h).elim⟩
  · intro v hv v' hv' a g n
    by_cases h : (#(nb adj U true v) : ℝ) < τ ∧ (#(nb adj U false v') : ℝ) < τ
    · exact Or.inr h
    · refine Or.inl ⟨hT.ne a, s5t c (v, v'), mem_image_of_mem _
        (s5_mem_L.2 ⟨⟨hv, hv'⟩, a, g, n, h⟩), ?_, ?_⟩ <;> simp [s5t]
  · intro v hv s hs
    refine le_trans (Nat.cast_le.2 (card_le_card fun w hw => ?_)) (h3 v hv s hs)
    obtain ⟨w1, w2, w3⟩ := mem_filter.1 hw
    have hwW := (s5_mem_nb.1 w1).1
    refine mem_filter.2 ⟨mem_filter.2 ⟨w1, w2⟩, ?_⟩
    obtain ⟨b, hb, h⟩ := hcov v w w3
    obtain ⟨⟨g1, g2⟩, -⟩ := s5_mem_L.1 hb
    rw [mem_sdiff] at g1 g2 hv
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | p | p
    · exact (g2.2 hwW).elim
    · exact (g1.2 hwW).elim
    · exact ⟨b, hb, p⟩
    · exact (hv.2 (hu _ hb _ _ p).2.1).elim

/-- Step 5. -/
theorem step5 (hP : SpreadRunStmt) : Step5Stmt := by
  intro C _
  obtain ⟨m₀, hm₀⟩ := s5_large C
  refine ⟨m₀, fun V adj H G R U W x τ z ε δ' k₀ M hT hm hτ hG hW hM => ?_⟩
  obtain ⟨ψ, t, hψ, ht, hm1, h0, h0', h48, f1, f2, f3, f4⟩ := hm₀ _ hm
  have hτ0 : 0 < τ := h48.trans_le hτ.1
  set L := s5L adj G U W τ M with hL
  let Y : V × Bool → V × Finset V := fun p => (p.1, {w ∈ nb adj W p.2 p.1 | R p.1 w})
  let 𝓨 : Finset (V × Finset V) := (L.image fun b => (b.1, s5A adj R U W b)) ∪
    ((L.image fun b => (b.2, s5A adj R U W b)) ∪ ((U \ W) ×ˢ univ).image Y)
  have hk : 0 < rho #U * rr #U ^ 2 := by positivity
  have hAc : ∀ b ∈ L, rho #U * rr #U ^ 2 * (#U : ℝ) ^ (0.48 : ℝ) / 3 ≤ #(s5A adj R U W b) := by
    intro b hb
    refine le_trans ?_ (s5_card_A hT hW h0 hb).1
    have := mul_le_mul_of_nonneg_left (hτ.1.trans (le_max_right (#(nb adj U true b.1) : ℝ) τ)) hk.le
    linarith
  have hL2 : #L ≤ #U ^ 2 := by
    refine (card_filter_le _ _).trans ?_
    rw [card_product, sq]
    exact Nat.mul_le_mul (card_le_card sdiff_subset) (card_le_card sdiff_subset)
  have h𝓨 : #𝓨 ≤ 4 * #U ^ 2 := by
    have a1 : #(((U \ W) ×ˢ (univ : Finset Bool)).image Y) ≤ #U * 2 := by
      refine card_image_le.trans ?_
      rw [card_product, card_univ, Fintype.card_bool]
      exact Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
    have a2 := (card_union_le (L.image fun b => (b.1, s5A adj R U W b))
      ((L.image fun b => (b.2, s5A adj R U W b)) ∪ ((U \ W) ×ˢ univ).image Y)).trans
      (Nat.add_le_add card_image_le ((card_union_le _ _).trans
        (Nat.add_le_add card_image_le a1)))
    refine a2.trans ?_
    nlinarith
  obtain ⟨c, c1, c2, c3⟩ := s5_process hP L (s5A adj R U W) 𝓨 ψ t ht
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast h𝓨) (Real.exp_pos _).le) f1)
    (fun b hb => ⟨mem_union_left _ (mem_image_of_mem (fun b => (b.1, s5A adj R U W b)) hb),
      mem_union_right _ (mem_union_left _
        (mem_image_of_mem (fun b => (b.2, s5A adj R U W b)) hb))⟩)
    (fun b hb => ⟨card_pos.1 (Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) (hAc b hb))),
      f3 _ (hAc b hb)⟩)
    (s5_rate hT hG hW hM h0 h0' hτ0 hψ fun D hD => f2 D (hτ.1.trans hD))
  refine ⟨_, s5_M1 hT hG hW hM c c1 c2 fun v hv s hs => ?_⟩
  have h1 := c3 (Y (v, s)) (mem_union_right _ (mem_union_right _ (mem_image_of_mem Y
    (mem_product.2 ⟨hv, mem_univ _⟩))))
  refine h1.le.trans (f4 _ (le_trans ?_ (hW.rdeg v hv s hs).1))
  exact mul_le_mul_of_nonneg_left (hτ.1.trans hs) (by positivity)

end LargeN
