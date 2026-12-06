module

public import Tuza32.AnchoredSmall

@[expose] public section

/-! Finite anchored designs and exact, integer-scaled weak duality. -/

open Finset

namespace Tuza32.Finite

variable {n : ℕ}

/-- Read a block's type from its class profile. The certificate also checks the
whole profile, so malformed blocks cannot pass by receiving a type number. -/
def blockCode (lab : Fin n → Fin 3) (B : Finset (Fin n)) : Fin 6 :=
  let o := (B.filter fun v => lab v = 1).card
  if (B.filter fun v => lab v = 0).card = 0 then Fin.ofNat 6 o
  else if o = 2 then 4 else 5

/-- Exact integral multiplicity of a type in the block list. -/
def weightBy {κ : Type*} [BEq κ] (code : Finset (Fin n) → κ)
    (bs : List (Finset (Fin n))) (j : κ) : ℕ := (bs.map code).count j

abbrev weight (lab : Fin n → Fin 3) := weightBy (blockCode lab)

/-- Local profile verification, without enumerating pairs of block indices. -/
def profilesOK (lab : Fin n → Fin 3) (bs : List (Finset (Fin n))) : Bool :=
  bs.all fun B => decide (∀ c : Fin 3, (B.filter fun v => lab v = c).card = profOf (blockCode lab B) c)

/-- Computable label map for the explicit certificates. `labA` itself uses classical decidability. -/
def labels (n a : ℕ) (v : Fin n) : Fin 3 :=
  if v.val + 1 = n then 0 else if v.val < a then 1 else 2

lemma labels_eq (n a : ℕ) : labels n a = labA n a := by
  funext v
  by_cases h0 : v.val + 1 = n <;> by_cases h1 : v.val < a <;> simp [labels, labA, h0, h1]

private lemma card_weight {κ : Type*} [DecidableEq κ] {bs : List (Finset (Fin n))}
    (f : Finset (Fin n) → κ) (j : κ) :
    (univ.filter fun i : Fin bs.length => f (bs.get i) = j).card = weightBy f bs j := by
  rw [← List.toFinset_finRange, List.Nodup.card_eq_countP (List.nodup_finRange _)]
  have e : (List.finRange bs.length).map (fun i => f (bs.get i)) = bs.map f := calc
    _ = (List.ofFn bs.get).map f := by simp only [List.ofFn_eq_map, List.map_map, Function.comp_def]
    _ = _ := by rw [List.ofFn_get]
  rw [weightBy, ← e, List.count_eq_countP, List.countP_map]
  apply List.countP_congr
  intro i _
  simp [Function.comp_def]

open scoped Classical
noncomputable section

/-- A checked design gives the weighted anchored bound. Arbitrary computable
label maps are allowed; a permutation moves their classes to the canonical labels. -/
theorem weighted_boundWith {κ : Type*} [Fintype κ] [DecidableEq κ]
    {adj : Fin n → Fin n → Prop} (hT : IsTournament adj)
    {x : Fin n} {a : ℕ} (hx : outdeg adj x = a)
    (lab : Fin n → Fin 3)
    (hlab : ∀ c, (univ.filter fun v => lab v = c).card = ![1, a, n - 1 - a] c)
    (hcanon : ∀ c, (univ.filter fun v => labels n a v = c).card = ![1, a, n - 1 - a] c)
    (bs : List (Finset (Fin n))) (hbs : bs.Pairwise fun B C => (B ∩ C).card ≤ 1)
    (f : Finset (Fin n) → κ) (prof : κ → Fin 3 → ℕ) (lb : κ → ℚ)
    (hp : ∀ B ∈ bs, ∀ c, (B.filter fun v => lab v = c).card = prof (f B) c)
    (hfrac : ∀ σ0, Resp (colA adj x) (labA n a) σ0 → ∀ B j,
      (∀ c, (B.filter fun v => labA n a v = c).card = prof j c) →
      lb j ≤ typeFrac adj (colA adj x) (labA n a) B) :
    ∃ P, IsPacking adj P ∧ ∑ j, (weightBy f bs j : ℚ) * lb j ≤ (P.card : ℚ) := by
  rw [labels_eq] at hcanon
  obtain ⟨σ, hσ⟩ := exists_perm_fibers lab (labA n a) fun c => (hlab c).trans (hcanon c).symm
  let B (i : Fin bs.length) := (bs.get i).image σ
  let code (i : Fin bs.length) := f (bs.get i)
  have hB (i j : Fin bs.length) (hij : i ≠ j) : (B i ∩ B j).card ≤ 1 := by
    dsimp [B]
    rw [← image_inter _ _ σ.injective, card_image_of_injective _ σ.injective]
    rcases lt_or_gt_of_ne hij with h | h
    · exact hbs.rel_get_of_lt h
    · rw [inter_comm]; exact hbs.rel_get_of_lt h
  have hcode (i : Fin bs.length) (c : Fin 3) :
      ((B i).filter fun v => labA n a v = c).card = prof (code i) c := by
    rw [sameProfile_image (show Resp (labA n a) lab σ from hσ) (bs.get i) c]
    exact hp _ (List.get_mem _ _) c
  obtain ⟨σ0, hσ0⟩ := respA hT hx hcanon
  obtain ⟨_, _, P, hP, _, hc⟩ := theoremP hT B hB univ (fun _ => 0)
    (fun i hi => absurd (mem_univ i) hi) (colA adj x) (labA n a) ⟨σ0, hσ0⟩
  have hc' := Int.ceil_le.1 hc
  simp only [compl_univ, sum_empty, zero_add, Int.cast_natCast] at hc'
  refine ⟨P, hP, ?_⟩
  have e : ∑ i, lb (code i) = ∑ j, (weightBy f bs j : ℚ) * lb j := by
    rw [← sum_fiberwise_of_maps_to' (s := univ) (t := univ) (g := code) (fun _ _ => mem_univ _) lb]
    apply sum_congr rfl
    intro j _
    rw [sum_const, nsmul_eq_mul]
    exact congrArg (fun z : ℕ => (z : ℚ) * lb j) (card_weight f j)
  rw [← e]
  exact (sum_le_sum fun i _ => hfrac σ0 hσ0 _ _ (hcode i)).trans hc'

theorem weighted_bound {adj : Fin n → Fin n → Prop} (hT : IsTournament adj)
    {x : Fin n} {a : ℕ} (hx : outdeg adj x = a)
    (lab : Fin n → Fin 3)
    (hlab : ∀ c, (univ.filter fun v => lab v = c).card = ![1, a, n - 1 - a] c)
    (hcanon : ∀ c, (univ.filter fun v => labels n a v = c).card = ![1, a, n - 1 - a] c)
    (bs : List (Finset (Fin n))) (hbs : bs.Pairwise fun B C => (B ∩ C).card ≤ 1)
    (hp : profilesOK lab bs = true) :
    ∃ P, IsPacking adj P ∧ ∑ j, (weight lab bs j : ℚ) * lbc adj x n a j ≤ (P.card : ℚ) :=
  weighted_boundWith hT hx lab hlab hcanon bs hbs (blockCode lab) profOf (lbc adj x n a)
    (fun B hB => of_decide_eq_true (List.all_eq_true.mp hp B hB))
    (fun σ hσ B j hj => frac_ge_lbc hT hx σ hσ B j hj)

/-- Integer weak-duality check for the total-cycle constraint. `lam/s` is
an upper bound for every loss coefficient, and `C/v` bounds the total cycles.
Per-type capacity multipliers are zero for these witnesses. -/
def LossCert (N : Fin 4 → ℕ) (w : Fin 6 → ℕ) (C v target s lam : ℕ) : Prop :=
  0 < s ∧ 0 < v ∧
  (∀ j : Fin 4, s * w (j.castLE (by decide)) ≤ lam * N j) ∧
  v * s * target + lam * C < v * s * ∑ j, w j

instance (N w C v target s lam) : Decidable (LossCert N w C v target s lam) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

lemma loss_upper {N : Fin 4 → ℕ} {w : Fin 6 → ℕ} {s lam : ℕ} {y : Fin 4 → ℕ}
    (h : ∀ j : Fin 4, s * w (j.castLE (by decide)) ≤ lam * N j) :
    (s : ℚ) * (∑ j : Fin 4, (w (j.castLE (by decide)) : ℚ) * (y j / (N j : ℚ))) ≤
      lam * ∑ j : Fin 4, (y j : ℚ) := by
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hz : N j = 0
  · simp only [hz, Nat.cast_zero, div_zero, mul_zero]
    positivity
  · have hp : (0 : ℚ) < N j := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hq : (s : ℚ) * w (j.castLE (by decide)) ≤ lam * N j := by exact_mod_cast h j
    rw [← mul_assoc, ← mul_div_assoc, div_le_iff₀ hp]
    simpa only [mul_right_comm (lam : ℚ)] using mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (y j))

lemma lossCert_sound {N : Fin 4 → ℕ} {w : Fin 6 → ℕ} {C v target s lam : ℕ}
    {y : Fin 4 → ℕ} (h : LossCert N w C v target s lam)
    (hy : (v : ℚ) * ∑ j, (y j : ℚ) ≤ C) :
    (target : ℚ) < (∑ j, (w j : ℚ)) - ∑ j : Fin 4, (w (j.castLE (by decide)) : ℚ) * (y j / (N j : ℚ)) := by
  obtain ⟨_, _, hr, hm⟩ := h
  have hm' : (v : ℚ) * s * target + lam * C < v * s * ∑ j, (w j : ℚ) := by exact_mod_cast hm
  have h1 := mul_le_mul_of_nonneg_left (loss_upper (y := y) hr) (Nat.cast_nonneg v : (0 : ℚ) ≤ v)
  have h2 := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg lam : (0 : ℚ) ≤ lam)
  apply lt_of_mul_lt_mul_left _ (show (0 : ℚ) ≤ (v : ℚ)*s by positivity)
  linear_combination h1 + h2 + hm'

lemma weighted_sub_loss {adj : Fin n → Fin n → Prop} (x : Fin n) (a : ℕ) (w : Fin 6 → ℕ) :
    (∑ j, (w j : ℚ) * lbc adj x n a j) = (∑ j, (w j : ℚ)) -
      ∑ j : Fin 4, (w (j.castLE (by decide)) : ℚ) * (yA adj x j / (NA n a j : ℚ)) := by
  simp [Fin.sum_univ_succ, lbc, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.castLE]
  ring

end

end Tuza32.Finite
