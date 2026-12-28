module

public import FixedProof.Exchange.FieldProjection
public import FixedProof.Exchange.LayerTails

@[expose] public section

/-! Summing the terminal transposition estimates over the cutoff layers. -/

open Finset
open scoped BigOperators Classical
open Last.Sc

namespace Exchange

noncomputable def layerConstant (r : ℕ) : ℝ := 2 / (1 / (4 * (r : ℝ))) ^ 4

set_option maxHeartbeats 1200000 in
theorem terminal_bounds {m N r L : ℕ} {K E : ℤ} {h D : ℝ} {f : Test m N}
    (geom : Geometry r m N L K E h) (nest : Nested ((r - 1) * L) L f) (hD : 1 ≤ D)
    (mom : EE (fun w => |(cutoff ((r - 1) * L) L K E f w : ℝ)| ^ 12) ≤ D ^ 12) :
    let B := (r - 1) * L
    let F := valueAt (partner r B L K E f) (K + L) (E + B)
    norm₂ (swapDir (inLabel m N) F) ≤ 32 * r * layerConstant r * D / m ∧
      norm₂ (swapGam (inLabel m N) F) ≤ 6144 * (r : ℝ) ^ 2 * layerConstant r * D ^ 2 / m := by
  intro B F
  let J : Finset ℤ := Ioc (-(B : ℤ)) L
  let a := K + (L : ℤ)
  let b := E + (B : ℤ)
  let p : ℝ := 1 / (4 * (r : ℝ))
  let k : ℝ := layerConstant r / m
  let g := fun l : ℤ => valueAt (partnerAverage B L K E
    (fun w => layer f l (inside K l w) (outside E l w))) a b
  let z := fun l : ℤ => √(√(EE (fun w => layer f l (inside K l w) (outside E l w) ^ 2)))
  have r3 : 3 ≤ r := geom.r_ge
  have r0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have m0 : 0 < m := (by have := geom.L_pos; positivity : 0 < 12 * r ^ 3 * L) |>.trans_le geom.room
  have pm : 0 < p := by dsimp [p]; positivity
  have k0 : 0 ≤ k := by dsimp [k, layerConstant]; positivity
  have B0 : (0 : ℤ) ≤ B := by positivity
  have s1 : (m : ℝ) ≤ 4 * r * (a : ℝ) ∧ (a : ℝ) ≤ 9 * m / 20 ∧
      (N : ℝ) ≤ 4 * r * (b : ℝ) ∧ (b : ℝ) ≤ 9 * N / 20 :=
    geom.rectangle_sizes (a := a) (b := b) (by dsimp [a]; omega) le_rfl
      (by dsimp [b]; omega) le_rfl
  have n0 : (0 : ℝ) < N := by
    have mr : (0 : ℝ) < m := by exact_mod_cast m0
    linarith [geom.outside_ge]
  have abounds : 0 ≤ a ∧ a ≤ m := by
    have ma : (0 : ℝ) ≤ a := by
      by_contra! hneg
      have h := mul_neg_of_pos_of_neg (show (0 : ℝ) < 4 * r by positivity) hneg
      have := Nat.cast_nonneg (α := ℝ) m
      linarith [s1.1]
    have am : (a : ℝ) ≤ m := by linarith [s1.2.1, Nat.cast_nonneg (α := ℝ) m]
    exact ⟨by exact_mod_cast ma, by exact_mod_cast am⟩
  have bbounds : 0 ≤ b ∧ b ≤ N := by
    have nb : (0 : ℝ) ≤ b := by
      by_contra! hneg
      have hh := mul_neg_of_pos_of_neg (show (0 : ℝ) < 4 * r by positivity) hneg
      linarith [s1.2.2.1]
    have bn : (b : ℝ) ≤ N := by linarith [s1.2.2.2]
    exact ⟨by exact_mod_cast nb, by exact_mod_cast bn⟩
  have hA := card_orderPrefix (1 : Equiv.Perm (Fin m)) abounds.1 abounds.2
  have hB := card_orderPrefix (1 : Equiv.Perm (Fin N)) bbounds.1 bbounds.2
  have layerNorm (l : ℤ) (hl : l ∈ J) : norm₂ (swapDir (inLabel m N) (g l)) ≤ k * (z l)^2 := by
    obtain ⟨hl₁, hl₂⟩ := mem_Ioc.1 hl
    have hs := geom.rectangle_sizes (a := K + l) (b := E - l)
      (by dsimp [B] at hl₁; omega) (by omega) (by omega) (by dsimp [B] at hl₁; omega)
    have q0 : (0 : ℝ) ≤ (K + l : ℤ) := by
      by_contra! hneg
      have hh := mul_neg_of_pos_of_neg (show (0 : ℝ) < 4 * r by positivity) hneg
      linarith [hs.1, Nat.cast_nonneg (α := ℝ) m]
    have qb : ((K + l : ℤ) : ℝ) ≤ m := by
      linarith [hs.2.1, Nat.cast_nonneg (α := ℝ) m]
    have hQ := card_orderPrefix (1 : Equiv.Perm (Fin m)) (by exact_mod_cast q0) (by exact_mod_cast qb)
    have reshape {c : ℤ} {d : ℕ} (e : (d : ℤ) = c) : (d : ℝ) = (c : ℝ) := by exact_mod_cast e
    have Ra := reshape hA
    have Rb := reshape hB
    have Rq := reshape hQ
    have hA' : p * m ≤ (orderPrefix 1 (K + L) : Finset (Fin m)).card := by
      change p * m ≤ (orderPrefix 1 a : Finset (Fin m)).card
      rw [Ra]
      dsimp [p]
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith [s1.1]
    have hQ' : p * m ≤ (orderPrefix 1 (K + l) : Finset (Fin m)).card := by
      rw [Rq]
      dsimp [p]
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith [hs.1]
    have psmall : p ≤ 1 / 10 := by
      dsimp [p]
      rw [div_le_iff₀ (by positivity)]
      have rr : (3 : ℝ) ≤ r := by exact_mod_cast r3
      linarith
    have hsum : ((orderPrefix 1 (K + L) : Finset (Fin m)).card : ℝ) +
        (orderPrefix 1 (K + l) : Finset (Fin m)).card + p * m ≤ m := by
      change ((orderPrefix 1 a : Finset (Fin m)).card : ℝ) + _ + _ ≤ _
      rw [Ra, Rq]
      linarith [s1.2.1, hs.2.1, mul_le_mul_of_nonneg_right psmall (Nat.cast_nonneg (α := ℝ) m)]
    have rm : 2 * (orderPrefix 1 (K + L) : Finset (Fin m)).card ≤ m := by
      change 2 * (orderPrefix 1 a : Finset (Fin m)).card ≤ m
      exact_mod_cast (show 2 * ((orderPrefix 1 a : Finset (Fin m)).card : ℝ) ≤ m by rw [Ra]; linarith [s1.2.1, Nat.cast_nonneg (α := ℝ) m])
    have rn : 2 * (orderPrefix 1 (E + B) : Finset (Fin N)).card ≤ N := by
      change 2 * (orderPrefix 1 b : Finset (Fin N)).card ≤ N
      exact_mod_cast (show 2 * ((orderPrefix 1 b : Finset (Fin N)).card : ℝ) ≤ N by rw [Rb]; linarith [s1.2.2.2])
    have t := terminal_layer_l2 (B := B) (L := L) (K := K) (E := E) pm hl₁.le hl₂ (layer f l) m0 hA' hQ' hsum rm rn
    have ke : 2 / (p ^ 4 * m) = k := by dsimp [k, layerConstant, p]; ring
    rw [ke] at t
    have zsq : (z l) ^ 2 = √(EE (fun w => layer f l (inside K l w) (outside E l w) ^ 2)) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    rw [zsq, norm₂]
    have t' : EE (fun w => swapDir (inLabel m N) (g l) w ^ 2) ≤
        k ^ 2 * EE (fun w => layer f l (inside K l w) (outside E l w) ^ 2) := by
      have eg : g l = fun w : Orders m N => partnerAverage B L K E
          (fun v => layer f l (inside K l v) (outside E l v))
          (orderPrefix w.1 (K + L)) (orderPrefix w.2 (E + B)) := rfl
      rw [eg]
      simpa only [inside, outside, sub_neg_eq_add] using t
    exact (Real.sqrt_le_sqrt t').trans_eq (by rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq k0])
  have gl (l : ℤ) (hl : l ∈ J) : ∀ w, |g l w| ≤ 1 := by
    intro w
    have ha : 2 * a < m := by exact_mod_cast (show 2 * (a : ℝ) < m by
      have : (0 : ℝ) < m := by exact_mod_cast m0
      linarith [s1.2.1])
    have hb : 2 * b < N := by exact_mod_cast (show 2 * (b : ℝ) < N by linarith [s1.2.2.2])
    have room := rectangle_room (B := B) (L := L) (K := K) (E := E) w abounds.1 bbounds.1 le_rfl le_rfl ha hb
    have ne := admissible_nonempty room.1.le room.2.le
    change |𝔼 v ∈ admissibleOrders B L K E (orderPrefix w.1 a) (orderPrefix w.2 b),
      layer f l (inside K l v) (outside E l v)| ≤ 1
    exact (abs_expect_le _ _).trans ((expect_le_expect fun _ _ => abs_layer_le _ _ _ _).trans_eq
      (expect_const ne 1))
  have swapne : (distinctSwaps (Fin m)).Nonempty := by
    have m2 : 1 < m := by
      have h : 0 < r ^ 3 * L := by have := geom.L_pos; positivity
      have x := geom.room
      rw [mul_assoc] at x
      omega
    let x : Fin m := ⟨0, by omega⟩
    let y : Fin m := ⟨1, m2⟩
    exact ⟨Equiv.swap x y, mem_filter.2 ⟨mem_univ _, ⟨x, y, by intro he; exact Nat.zero_ne_one (congrArg Fin.val he), rfl⟩⟩⟩
  have gamNorm (l : ℤ) (hl : l ∈ J) :
      √(norm₂ (swapGam (inLabel m N) (g l))) ≤ √(6 * k) * z l := by
    have h := swap_energy (inLabel m N) (inLabel_inj m N) (gl l hl) swapne
    have q : norm₂ (swapGam (inLabel m N) (g l)) ≤ 6 * norm₂ (swapDir (inLabel m N) (g l)) := by
      rw [norm₂, norm₂]
      refine (Real.sqrt_le_sqrt h).trans_eq ?_
      rw [show 36 * (1 : ℝ) ^ 2 = 6 ^ 2 by norm_num, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
    have e : 6 * (k * (z l) ^ 2) = (6 * k) * (z l) ^ 2 := by ring
    have qq := q.trans (mul_le_mul_of_nonneg_left (layerNorm l hl) (by norm_num : (0 : ℝ) ≤ 6))
    exact (Real.sqrt_le_sqrt qq).trans_eq
      (by rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.sqrt_nonneg _)])
  have z0 (l : ℤ) : 0 ≤ z l := Real.sqrt_nonneg _
  have z1 (l : ℤ) : z l ≤ 1 := by
    apply Real.sqrt_le_one.2
    apply Real.sqrt_le_one.2
    rw [← EE_const (Ω := Orders m N) 1]
    exact EE_mono fun w => by
      rw [← sq_abs]
      have h := pow_le_pow_left₀ (abs_nonneg _) (abs_layer_le f l (inside K l w) (outside E l w)) 2
      norm_num at h ⊢
      exact h
  have tail : ∑ l ∈ J, z l ≤ 32 * D :=
    layer_quarter_sum hD nest (fun j hj hl => geom.valid (j := j) (by omega) hl) mom
  let G := fun w => ∑ l ∈ J, g l w
  let c : ℝ := -(B : ℝ) + ∑ l ∈ J, if l ≤ 0 then (1 : ℝ) else 0
  have decomp (w : Orders m N) : F w = -((r : ℝ) - 1) * (c + G w) := by
    change partner r B L K E f (orderPrefix w.1 a) (orderPrefix w.2 b) = _
    rw [partner_eq_average, partnerAverage, ← mul_expect]
    change -( (r : ℝ) - 1) * (𝔼 v ∈ admissibleOrders B L K E (orderPrefix w.1 a)
      (orderPrefix w.2 b), (cutoff B L K E f v : ℝ)) = _
    simp_rw [cutoff_layer_sum]
    have ha : 2 * a < m := by exact_mod_cast (show 2 * (a : ℝ) < m by
      have : (0 : ℝ) < m := by exact_mod_cast m0
      linarith [s1.2.1])
    have hb : 2 * b < N := by exact_mod_cast (show 2 * (b : ℝ) < N by linarith [s1.2.2.2])
    have room := rectangle_room (B := B) (L := L) w abounds.1 bbounds.1 le_rfl le_rfl ha hb
    have ne := admissible_nonempty room.1.le room.2.le
    rw [expect_add_distrib, expect_const ne, expect_sum_comm]
    rfl
  have normDir : norm₂ (swapDir (inLabel m N) G) ≤ k * (32 * D) := by
    change norm₂ (fun w => swapDir (inLabel m N) (fun v => ∑ l ∈ J, g l v) w) ≤ _
    simp_rw [swapDir_sum]
    refine (norm₂_sum J _).trans ?_
    calc
      _ ≤ ∑ l ∈ J, k * (z l)^2 := sum_le_sum fun l hl => layerNorm l hl
      _ ≤ ∑ l ∈ J, k * z l := sum_le_sum fun l _ => by
        exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (z0 l) (sub_nonneg.2 (z1 l))]) k0
      _ ≤ _ := by rw [← mul_sum]; gcongr
  have normGam : norm₂ (swapGam (inLabel m N) G) ≤ 6144 * k * D ^ 2 := by
    have : Nonempty (Fin m) := ⟨⟨0, m0⟩⟩
    have q : √(norm₂ (swapGam (inLabel m N) G)) ≤ √(6 * k) * (32 * D) := calc
      _ ≤ ∑ l ∈ J, √(norm₂ (swapGam (inLabel m N) (g l))) := gam_norm_sum (inLabel m N) J g
      _ ≤ ∑ l ∈ J, √(6 * k) * z l := sum_le_sum fun l hl => gamNorm l hl
      _ ≤ _ := by rw [← mul_sum]; gcongr
    have a := pow_le_pow_left₀ (Real.sqrt_nonneg _) q 2
    rw [Real.sq_sqrt (norm₂_nonneg _), mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 6 * k)] at a
    exact a.trans_eq (by ring)
  have rr : (3 : ℝ) ≤ r := by exact_mod_cast r3
  have ra : |(-((r : ℝ) - 1))| ≤ r := by
    rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ (r : ℝ) - 1)]
    linarith
  constructor
  · rw [show F = fun w => -((r : ℝ) - 1) * (c + G w) from funext decomp]
    rw [show swapDir (inLabel m N) (fun w => -((r : ℝ) - 1) * (c + G w)) =
      (fun w => -((r : ℝ) - 1) * swapDir (inLabel m N) G w) from
      funext fun w => by rw [swapDir_scale, shift_dir], norm₂_scale]
    have := mul_le_mul ra normDir (norm₂_nonneg _) r0.le
    exact this.trans_eq (by dsimp [k]; ring)
  · rw [show F = fun w => -((r : ℝ) - 1) * (c + G w) from funext decomp]
    rw [show swapGam (inLabel m N) (fun w => -((r : ℝ) - 1) * (c + G w)) =
      (fun w => (-((r : ℝ) - 1)) ^ 2 * swapGam (inLabel m N) G w) from
      funext fun w => by rw [swapGam_scale, shift_gam], norm₂_scale, abs_of_nonneg (sq_nonneg _)]
    have := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ra 2) normGam (norm₂_nonneg _) (sq_nonneg _)
    rw [sq_abs] at this
    exact this.trans_eq (by dsimp [k]; ring)

end Exchange
