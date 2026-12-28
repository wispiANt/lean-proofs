module

public import Mathlib.Tactic
public import Joined.Inclusion

@[expose] public section

open Finset Last.Lev WindowSlices
open scoped BigOperators InnerProductSpace

namespace WindowTree

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A function has one degree on every section in each coordinate. -/
def sectionalDegree (I : Finset α) (J : Finset β) (k l i j : ℕ)
    (f : Finset α → Finset β → ℝ) : Prop :=
  (∀ Y ∈ J.powersetCard l, Last.Level I k i (fun X => f X Y)) ∧
  ∀ X ∈ I.powersetCard k, Last.Level J l j (f X)

/-- Squared norm with normalized counting measures on both slices. -/
noncomputable def poolSquareMean (I : Finset α) (J : Finset β) (k l : ℕ)
    (f : Finset α → Finset β → ℝ) : ℝ := by
  letI : CharZero ℝ := averagingCharZero
  exact 𝔼 X ∈ I.powersetCard k, 𝔼 Y ∈ J.powersetCard l, (f X Y)^2

noncomputable def includeBoth (k l : ℕ) (f : Finset α → Finset β → ℝ)
    (U : Finset α) (V : Finset β) : ℝ :=
  inclusionMean l (fun Y => inclusionMean k (fun X => f X Y) U) V

noncomputable def inclusionWeight (m k K i : ℕ) : ℝ :=
  (k.descFactorial i : ℝ) * (m - K).descFactorial i /
    ((K.descFactorial i : ℝ) * (m - k).descFactorial i)

theorem level_of_res {I : Finset α} {k i : ℕ} {f : Finset α → ℝ}
    (h : res I k f ∈ L I k i) : Last.Level I k i f := by
  have ht := mem_level h
  constructor
  · obtain ⟨w, hw⟩ := ht.1
    exact ⟨w, fun X hX => (ext_res f hX).symm.trans (hw X hX)⟩
  · intro W hW hi
    exact (sum_congr rfl fun X hX => (ext_res f (mem_filter.mp hX).1).symm).trans (ht.2 W hW hi)

private theorem level_mean {I : Finset α} {k i : ℕ}
    {Ω : Type*} (S : Finset Ω) (f : Ω → Finset α → ℝ)
    (h : ∀ x ∈ S, Last.Level I k i (f x)) :
    Last.Level I k i (fun Y => 𝔼 x ∈ S, f x Y) := by
  apply level_of_res
  have he : res I k (fun Y => 𝔼 x ∈ S, f x Y) =
      ((S.card : ℝ)⁻¹) • (∑ x ∈ S, res I k (f x)) := by
    ext Y
    rw [res_apply, expect_eq_sum_div_card, PiLp.smul_apply, WithLp.ofLp_sum]
    change (∑ x ∈ S, f x Y.val) / (S.card : ℝ) =
      ((S.card : ℝ)⁻¹) * ((∑ x ∈ S, (res I k (f x)).ofLp) Y)
    rw [Finset.sum_apply]
    simp [div_eq_inv_mul]
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x hx => level_mem (h x hx))

omit [DecidableEq α] [DecidableEq β] in
private theorem includeBoth_swap (k l : ℕ) (f : Finset α → Finset β → ℝ) (U : Finset α)
    (V : Finset β) :
    includeBoth k l f U V =
      inclusionMean k (fun X => inclusionMean l (f X) V) U := by
  exact expect_comm _ _ _

/-- The product inclusion operator in §25.1 preserves bidegrees. -/
theorem pool_inclusion_preserves_bidegree {I : Finset α} {J : Finset β}
    {k l K L i j : ℕ} (hk : k ≤ K) (hK : K ≤ I.card) (hl : l ≤ L) (hL : L ≤ J.card)
    {f : Finset α → Finset β → ℝ} (hf : sectionalDegree I J k l i j f) :
    sectionalDegree I J K L i j (includeBoth k l f) := by
  constructor
  · intro V hV
    have hsub : V.powersetCard l ⊆ J.powersetCard l :=
      powersetCard_mono (mem_powersetCard.mp hV).1
    have h : Last.Level I K i (fun U => 𝔼 Y ∈ V.powersetCard l, inclusionMean k (fun X => f X Y) U) :=
      level_mean _ _ (fun Y hY =>
        level_of_res (inclusion_preserves_degree hk hK (hf.1 Y (hsub hY))))
    exact h
  · intro U hU
    have hsub : U.powersetCard k ⊆ I.powersetCard k :=
      powersetCard_mono (mem_powersetCard.mp hU).1
    have h : Last.Level J L j (fun V => 𝔼 X ∈ U.powersetCard k, inclusionMean l (f X) V) :=
      level_mean _ _ (fun X hX =>
        level_of_res (inclusion_preserves_degree hl hL (hf.2 X (hsub hX))))
    have he : includeBoth k l f U =
        (fun V => 𝔼 X ∈ U.powersetCard k, inclusionMean l (f X) V) :=
      funext (includeBoth_swap k l f U)
    rwa [he]

/-- The squared multiplier on one bidegree is the product of the two
single-part squared multipliers from §2.4(b). -/
theorem pool_inclusion_bidegree_energy {I : Finset α} {J : Finset β}
    {k l K L i j : ℕ} (hk : k ≤ K) (hK : K ≤ I.card) (hl : l ≤ L) (hL : L ≤ J.card)
    {f : Finset α → Finset β → ℝ} (hf : sectionalDegree I J k l i j f) :
    poolSquareMean I J K L (includeBoth k l f) =
      inclusionWeight I.card k K i * inclusionWeight J.card l L j *
        poolSquareMean I J k l f := by
  let g (U : Finset α) (Y : Finset β) := inclusionMean k (fun X => f X Y) U
  have hInner (U : Finset α) (hU : U ∈ I.powersetCard K) :
      Last.Level J l j (g U) :=
    level_mean _ _ (fun X hX => hf.2 X (powersetCard_mono (mem_powersetCard.mp hU).1 hX))
  have hJpart (U : Finset α) (hU : U ∈ I.powersetCard K) :
      (𝔼 V ∈ J.powersetCard L, (includeBoth k l f U V)^2) =
        inclusionWeight J.card l L j * (𝔼 Y ∈ J.powersetCard l, (g U Y)^2) :=
    inclusion_multiplier hl hL (hInner U hU)
  have hIpart (Y : Finset β) (hY : Y ∈ J.powersetCard l) :
      (𝔼 U ∈ I.powersetCard K, (g U Y)^2) =
        inclusionWeight I.card k K i * (𝔼 X ∈ I.powersetCard k, (f X Y)^2) :=
    inclusion_multiplier hk hK (hf.1 Y hY)
  unfold poolSquareMean
  rw [expect_congr rfl hJpart, ← mul_expect, expect_comm,
    expect_congr rfl hIpart, ← mul_expect, expect_comm]
  ring

/-- A nonconstant bidegree of total degree d loses at least the factor
b^-d in the normalized squared norm when averaging to a b-row pool. -/
theorem pool_inclusion_weight_le {m n b k l i j : ℕ} (hb : 0 < b)
    (hm : b * k ≤ m) (hn : b * l ≤ n) :
    inclusionWeight m k (b*k) i * inclusionWeight n l (b*l) j ≤
      ((b : ℝ)⁻¹)^(i + j) := by
  have hk : k ≤ b * k := by simpa using Nat.mul_le_mul_right k (show 1 ≤ b by omega)
  have hl : l ≤ b * l := by simpa using Nat.mul_le_mul_right l (show 1 ≤ b by omega)
  have hratio (d : ℕ) : (d : ℝ) / ((b * d : ℕ) : ℝ) ≤ (b : ℝ)⁻¹ := by
    by_cases h : d = 0
    · simp [h]
    · have hd : (d : ℝ) ≠ 0 := by exact_mod_cast h
      have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
      rw [Nat.cast_mul]
      apply le_of_eq
      field_simp
  have hi : inclusionWeight m k (b*k) i ≤ ((b : ℝ)⁻¹)^i :=
    (inclusion_multiplier_le hk hm).trans (pow_le_pow_left₀ (by positivity) (hratio k) i)
  have hj : inclusionWeight n l (b*l) j ≤ ((b : ℝ)⁻¹)^j :=
    (inclusion_multiplier_le hl hn).trans (pow_le_pow_left₀ (by positivity) (hratio l) j)
  rw [pow_add]
  exact mul_le_mul hi hj (by unfold inclusionWeight; positivity) (by positivity)

end WindowTree
