module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Joined.Window.Statements

@[expose] public section

universe u v w

open Finset Function
open scoped BigOperators

namespace WindowMerge

private def support {M k : ℕ} (a : Fin k → Fin M) : Finset (Fin M) :=
  univ.image a

private noncomputable def weight {M k : ℕ} (Y : Window.Row M) (a : Fin k → Fin M) : ℝ :=
  if support a ⊆ Y then
    1 / ((M - (support a).card).choose (k - (support a).card) : ℝ)
  else 0

private theorem support_card {M k : ℕ} (a : Fin k → Fin M) :
    (support a).card ≤ k :=
  Finset.card_image_le.trans_eq (Fintype.card_fin k)

private theorem support_map {M k : ℕ} (e : Equiv.Perm (Fin M)) (a : Fin k → Fin M) :
    support (e ∘ a) = (support a).map e.toEmbedding := by
  rw [support, Finset.map_eq_image, support, Finset.image_image]
  rfl

private theorem weight_map {M k : ℕ} (e : Equiv.Perm (Fin M)) (Y : Window.Row M)
    (a : Fin k → Fin M) :
    weight (Y.map e.toEmbedding) (e ∘ a) = weight Y a := by
  unfold weight
  simp only [support_map, card_map, map_subset_map]

private def rename {M k : ℕ} (e : Equiv.Perm (Fin M)) :
    Equiv.Perm (Fin k → Fin M) where
  toFun a := e ∘ a
  invFun a := e.symm ∘ a
  left_inv a := funext fun i => e.symm_apply_apply (a i)
  right_inv a := funext fun i => e.apply_symm_apply (a i)

private theorem weight_nonneg {M k : ℕ} (Y : Window.Row M) (a : Fin k → Fin M) :
    0 ≤ weight Y a := by
  unfold weight
  split_ifs <;> positivity

private theorem sum_weight {M k : ℕ} (hk : k ≤ M) (a : Fin k → Fin M) :
    ∑ Y ∈ Window.slice M k, weight Y a = 1 := by
  have hcard := support_card a
  unfold weight Window.slice
  rw [← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul,
    Finset.card_filter_powersetCard_subset _ _ _ (subset_univ _) hcard,
    Finset.card_univ, Fintype.card_fin]
  have hpos : 0 < (M - (support a).card).choose (k - (support a).card) :=
    Nat.choose_pos (by omega)
  field_simp

private noncomputable def mass {M k : ℕ} (Y : Window.Row M) : ℝ :=
  ∑ a : Fin k → Fin M, weight Y a

private theorem mass_map {M k : ℕ} (e : Equiv.Perm (Fin M)) (Y : Window.Row M) :
    mass (k := k) (Y.map e.toEmbedding) = mass (k := k) Y := by
  unfold mass
  exact Fintype.sum_equiv (rename e).symm _ _ fun a => by
    change weight (Y.map e.toEmbedding) a = weight Y (e.symm ∘ a)
    rw [← weight_map e Y (e.symm ∘ a)]
    congr 1
    funext i
    exact (e.apply_symm_apply (a i)).symm

private theorem mass_eq {M k : ℕ} (hk : k ≤ M) {Y : Window.Row M}
    (hY : Y ∈ Window.slice M k) :
    mass (k := k) Y = (Fintype.card (Fin k → Fin M) : ℝ) / (Window.slice M k).card := by
  have hS : 0 < (Window.slice M k).card :=
    card_pos.mpr (powersetCard_nonempty.mpr (by simpa using hk))
  have heq (Z : Window.Row M) (hZ : Z ∈ Window.slice M k) :
      mass (k := k) Z = mass (k := k) Y := by
    obtain ⟨e, he⟩ := Equiv.Perm.exists_map_finset_eq Y Z (show Y.card = Z.card from
      (mem_powersetCard.mp hY).2.trans (mem_powersetCard.mp hZ).2.symm)
    rw [← he, mass_map]
  have ht : ∑ Z ∈ Window.slice M k, mass (k := k) Z =
      (Fintype.card (Fin k → Fin M) : ℝ) := by
    simp only [mass]
    rw [Finset.sum_comm]
    simp [sum_weight hk]
  rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul] at ht
  apply (eq_div_iff (by exact_mod_cast hS.ne')).2
  linarith only [ht]

private theorem coordinate_moment {M k N : ℕ} {Y : Window.Row M} (hY : Y.card = k)
    (i : Fin k) (x : Fin M → Fin N → ℝ) :
    ∑ a : Fin k → Fin M, weight Y a • x (a i) =
      (mass (k := k) Y / k) • ∑ y ∈ Y, x y := by
  classical
  let atom (y : Fin M) : ℝ :=
    ∑ a : Fin k → Fin M, if a i = y then weight Y a else 0
  have hzero (a : Fin k → Fin M) (ha : a i ∉ Y) : weight Y a = 0 := by
    exact ite_eq_right (fun h => ha (h (mem_image_of_mem a (mem_univ i))))
  have hconst (y z : Fin M) (hy : y ∈ Y) (hz : z ∈ Y) : atom y = atom z := by
    let e := Equiv.swap y z
    have he : Y.map e.toEmbedding = Y := by
      apply Finset.eq_of_subset_of_card_le ?_ (by simp)
      intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
      by_cases huy : u = y
      · subst u
        simpa [e] using hz
      by_cases huz : u = z
      · subst u
        simpa [e] using hy
      simpa [e, Equiv.swap_apply_of_ne_of_ne huy huz] using hu
    unfold atom
    apply Fintype.sum_equiv (rename (k := k) e)
    intro a
    have hit : (e ∘ a) i = z ↔ a i = y := by
      change e (a i) = z ↔ _
      rw [← Equiv.swap_apply_left y z, e.injective.eq_iff]
    have hw : weight Y a = weight Y (e ∘ a) := by
      rw [← weight_map e Y a, he]
    change (if a i = y then weight Y a else 0) =
      (if (e ∘ a) i = z then weight Y (e ∘ a) else 0)
    simp only [hit, hw]
  have hsplit {D : ℕ} (f : Fin M → Fin D → ℝ) :
      ∑ a : Fin k → Fin M, weight Y a • f (a i) = ∑ y ∈ Y, atom y • f y := by
    simp only [atom, sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a i ∈ Y
    · rw [Finset.sum_eq_single_of_mem (a i) ha]
      · simp
      · intro y _ hy
        simp [Ne.symm hy]
    · rw [hzero a ha, zero_smul]
      exact (Finset.sum_eq_zero fun y hy => by
        have : a i ≠ y := fun h => ha (by rwa [h])
        simp [this]).symm
  obtain ⟨y, hy⟩ : Y.Nonempty := card_pos.mp (by rw [hY]; exact Nat.zero_lt_of_lt i.isLt)
  have hatom : atom y = mass (k := k) Y / k := by
    have hh := congrFun (hsplit (D := 1) (fun _ _ => 1)) (0 : Fin 1)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_one] at hh
    change mass Y = _ at hh
    rw [sum_congr rfl (fun z hz => hconst z y hz hy), sum_const, nsmul_eq_mul, hY] at hh
    apply (eq_div_iff (by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne')).2
    linarith only [hh]
  rw [hsplit, Finset.sum_congr rfl (fun z hz =>
    congrArg (fun t : ℝ => t • x z) ((hconst z y hz hy).trans hatom))]
  exact Finset.smul_sum.symm

/-- Paper 0.4. Complete the distinct labels of a word to a uniform subset, then apply Jensen. -/
private theorem pool_convex_sampling : Window.Stmt_0_4 := by
  classical
  intro M k N hk x φ hφ
  by_cases hk0 : k = 0
  · subst k
    simp [Window.expectation, Window.slice, Finset.powersetCard_zero]
  have hM : 0 < M := by omega
  let : Nonempty (Fin k → Fin M) := ⟨fun _ => ⟨0, hM⟩⟩
  let S := Window.slice M k
  let T : Finset (Fin k → Fin M) := Finset.univ
  have hS : (0 : ℝ) < S.card := by
    exact_mod_cast card_pos.mpr (powersetCard_nonempty.mpr (by simpa using hk))
  have hT : (0 : ℝ) < T.card := by simpa [T] using (Nat.cast_pos.mpr Fintype.card_pos :
    (0 : ℝ) < Fintype.card (Fin k → Fin M))
  have hJ (Y : Window.Row M) (hY : Y ∈ S) :
      (T.card : ℝ) / S.card * φ (∑ y ∈ Y, x y) ≤
        ∑ a ∈ T, weight Y a * φ (∑ i, x (a i)) := by
    let c := mass (k := k) Y
    have hc : c = (T.card : ℝ) / S.card := by simpa [c, T] using mass_eq hk hY
    have hc0 : 0 < c := by rw [hc]; exact div_pos hT hS
    have hnorm (a : Fin k → Fin M) : 0 ≤ weight Y a / c :=
      div_nonneg (weight_nonneg Y a) hc0.le
    have hsum : ∑ a ∈ T, weight Y a / c = 1 := by
      rw [← sum_div]; exact div_self hc0.ne'
    have hmean : ∑ a ∈ T, (weight Y a / c) • (∑ i, x (a i)) = ∑ y ∈ Y, x y := by
      calc
        _ = ∑ a ∈ T, c⁻¹ • ∑ i, weight Y a • x (a i) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [div_eq_mul_inv, mul_comm, mul_smul, smul_sum]
        _ = c⁻¹ • ∑ i : Fin k, ∑ a : Fin k → Fin M, weight Y a • x (a i) := by
          rw [← smul_sum, Finset.sum_comm]
        _ = _ := by
          simp_rw [coordinate_moment (mem_powersetCard.mp hY).2]
          rw [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
            smul_smul, smul_smul]
          have hn : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
          have hscalar : c⁻¹ * (k : ℝ) * (mass (k := k) Y / k) = 1 := by
            change c⁻¹ * (k : ℝ) * (c / k) = 1
            field_simp [hc0.ne', hn]
          rw [hscalar, one_smul]
    have h := hφ.map_sum_le (t := T) (p := fun a => ∑ i, x (a i)) (fun a _ => hnorm a) hsum (fun _ _ => Set.mem_univ _)
    rw [hmean] at h
    simp only [smul_eq_mul] at h
    simp_rw [div_mul_eq_mul_div] at h
    rw [← sum_div] at h
    rw [le_div_iff₀ hc0, mul_comm, hc] at h
    exact h
  have hright : (∑ Y ∈ S, ∑ a ∈ T, weight Y a * φ (∑ i, x (a i))) =
      ∑ a ∈ T, φ (∑ i, x (a i)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_mul, sum_weight hk, one_mul]
  have ht := Finset.sum_le_sum hJ
  rw [← mul_sum, hright] at ht
  change (∑ Y ∈ S, _) / (S.card : ℝ) ≤ (∑ a ∈ T, _) / (T.card : ℝ)
  apply (le_div_iff₀ hT).2
  convert ht using 1
  ring


private theorem exp_chord_seven_fourths {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Real.exp x ≤ 1 + (7/4)*x := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hx') hx (sub_add_cancel 1 x)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at h
  have hexp : Real.exp 1 ≤ 11/4 := (Real.exp_one_lt_d9.trans (by norm_num)).le
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hexp hx])

/-- Hoeffding's sampling comparison for a single exponential statistic. -/
theorem pool_sample_exp (M k : ℕ) (hk : k ≤ M) (w : Fin M → ℝ) :
    Window.expectation (Window.slice M k) (fun U => Real.exp (∑ j ∈ U, w j)) ≤
      ((∑ j, Real.exp (w j)) / (M : ℝ))^k := by
  let x (j : Fin M) (_ : Fin 1) := w j
  let φ (f : Fin 1 → ℝ) := Real.exp (f 0)
  have hφ : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, ?_⟩
    intro a _ b _ u v hu hv huv
    simpa [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      convexOn_exp.2 (Set.mem_univ (a 0)) (Set.mem_univ (b 0)) hu hv huv
  have h := pool_convex_sampling M k 1 hk x φ hφ
  simp only [x, φ, Finset.sum_apply] at h
  refine h.trans_eq ?_
  change (∑ a : Fin k → Fin M, Real.exp (∑ i, w (a i))) /
    (Fintype.card (Fin k → Fin M) : ℝ) = _
  simp_rw [Real.exp_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (j : Fin M) => Real.exp (w j)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, div_pow]

/-- A strict exponential chord coefficient gives decay at the twice-mean
threshold for the uniform squared-score statistic. -/
theorem pool_sample_exp_seven_fourths (M k : ℕ) (hM : 0 < M) (hk : k ≤ M)
    (w : Fin M → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) :
    (∑ U ∈ (Finset.univ : Finset (Fin M)).powersetCard k, Real.exp (∑ j ∈ U, w j)) /
      (((Finset.univ : Finset (Fin M)).powersetCard k).card : ℝ) ≤
      Real.exp ((7/4) * k * ((∑ j, w j) / M)) := by
  let μ := (∑ j, w j) / (M : ℝ)
  have hm : 0 ≤ μ := div_nonneg (Finset.sum_nonneg (fun j _ => (hw j).1)) (Nat.cast_nonneg M)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have he : (∑ j, Real.exp (w j)) / (M : ℝ) ≤ 1+(7/4)*μ := by
    apply (div_le_iff₀ hM0).2
    calc
      _ ≤ ∑ j, (1+(7/4)*w j) :=
        Finset.sum_le_sum fun j _ => exp_chord_seven_fourths (hw j).1 (hw j).2
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, μ]
        field_simp
  refine (pool_sample_exp M k hk w).trans ?_
  calc
    _ ≤ (1+(7/4)*μ)^k :=
      pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) (Nat.cast_nonneg _)) he _
    _ ≤ (Real.exp ((7/4)*μ))^k := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ((7/4)*μ)]) _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; dsimp [μ]; ring

/-- Under uniform sampling, exceedance of twice the normalized
squared-score mean has exponential decay. -/
theorem uniform_squared_score_tail (M k : ℕ) (hM : 0 < M) (hk : k ≤ M)
    (v : Fin M → ℝ) (a d τ : ℝ) (hd : 0 < d) (hτ : 0 < τ)
    (ha : (k : ℝ) = a*d) (hv : ∀ i, |v i| ≤ τ)
    (hnorm : d*∑ i, (v i)^2 = (M : ℝ)-1) :
    (∑ U ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
      if 2*a < ∑ i ∈ U, (v i)^2 then (1 : ℝ) else 0) /
      (((Finset.univ : Finset (Fin M)).powersetCard k).card : ℝ) ≤
      Real.exp (-a/(4*τ^2)) := by
  let rate := 1/τ^2
  let F (j : Fin M) := rate*(v j)^2
  let slice := (Finset.univ : Finset (Fin M)).powersetCard k
  have hrate : 0 < rate := by dsimp [rate]; positivity
  have hF (j : Fin M) : 0 ≤ F j ∧ F j ≤ 1 := by
    refine ⟨mul_nonneg hrate.le (sq_nonneg _), ?_⟩
    unfold F rate
    rw [one_div, ← div_eq_inv_mul]
    exact (div_le_one (by positivity : 0 < τ^2)).mpr
      (sq_le_sq.mpr (by simpa only [abs_of_pos hτ] using hv j))
  have hExp := pool_sample_exp_seven_fourths M k hM hk F hF
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hμ : (∑ j, (v j)^2)/(M : ℝ) ≤ 1/d := by
    apply (div_le_iff₀ hM0).2
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hd, mul_comm, hnorm]
    linarith
  have hE : (∑ U ∈ slice, Real.exp (rate*(∑ j ∈ U, (v j)^2))) / (slice.card : ℝ) ≤
      Real.exp ((7/4)*a*rate) := by
    unfold F at hExp
    simp only [← Finset.mul_sum] at hExp
    refine hExp.trans (Real.exp_le_exp.mpr ?_)
    have h1 := mul_le_mul_of_nonneg_left hμ
      (show 0 ≤ (7/4)*(k : ℝ)*rate by positivity)
    convert h1 using 1
    · ring
    · rw [ha]
      field_simp [hd.ne']
  have hind (U : Finset (Fin M)) :
      (if 2*a < ∑ i ∈ U, (v i)^2 then (1 : ℝ) else 0) ≤
      Real.exp (-2*a*rate) * Real.exp (rate*(∑ j ∈ U, (v j)^2)) := by
    split_ifs with h
    · rw [← Real.exp_add, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left h.le hrate.le])
    · positivity
  change _ / (slice.card : ℝ) ≤ _
  calc
    _ ≤ (∑ U ∈ slice, Real.exp (-2*a*rate)*Real.exp (rate*(∑ j ∈ U, (v j)^2))) /
      (slice.card : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun U _ => hind U) (Nat.cast_nonneg _)
    _ ≤ Real.exp (-2*a*rate)*Real.exp ((7/4)*a*rate) := by
      rw [← Finset.mul_sum, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hE (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [rate]; ring

/-- Exponential moment bound with the coarser coefficient used in the
pool density second-moment comparison. -/
theorem pool_sample_exp_bound (M k : ℕ) (hM : 0 < M) (hk : k ≤ M)
    (w : Fin M → ℝ) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1) :
    (∑ U ∈ (Finset.univ : Finset (Fin M)).powersetCard k, Real.exp (∑ j ∈ U, w j)) /
      (((Finset.univ : Finset (Fin M)).powersetCard k).card : ℝ) ≤
      Real.exp (2 * k * ((∑ j, w j) / M)) := by
  have hμ : 0 ≤ (∑ j, w j)/(M : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun j _ => (hw j).1) (Nat.cast_nonneg _)
  apply (pool_sample_exp_seven_fourths M k hM hk w hw).trans
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (7/4 : ℝ) ≤ 2) (Nat.cast_nonneg _)) hμ

end WindowMerge
