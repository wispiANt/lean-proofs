module

public import Joined.FiniteEnergyIncrease
public import Joined.FiniteNodeLoss
public import Joined.PairConvexCentered
public import Joined.TripleSignedCap

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem finite_node_cap {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (G S J : Ω → ℤ)
    (l u : ℤ) (hl : l ≤ u) (hw : ∀ x, 0 ≤ w x) (hu : ∑ x, w x = 1)
    (hJ : ∀ x, J x ∈ Icc l u) (hS : ∀ x, S x ∈ Icc l u)
    (hG : ∀ x, S x ≤ G x ∧ G x ≤ u)
    (M h c left right : ℝ) (hM : 0 < M) (hwidth : (u:ℝ)-l ≤ M)
    (hh : 2 ≤ h) (hc : 0 ≤ c) (hc' : c ≤ 1/45)
    (hg : finiteEnergy univ w (fun x => (G x:ℝ)) h c ≤ (13/10 : ℝ)*(left+right)) :
    let bottom := ∑ x, w x*((G x:ℝ)-S x)
    let rank := ∑ i ∈ Ioc l u, ∑ x, if J x < i ∧ i ≤ S x then w x else 0
    ∃ k ∈ Icc l u, ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      let mass (o : Ω × Bool) := w o.1 * (if o.2 then θ else 1-θ)
      let cap (o : Ω × Bool) := min (J o.1) (k + if o.2 then 1 else 0)
      (∀ o, 0 ≤ mass o ∧ cap o ∈ Icc l u ∧ cap o ≤ J o.1) ∧ (∑ o, mass o) = 1 ∧
      (∑ o, mass o * (cap o : ℝ)) = (∑ x, w x * (G x:ℝ)) - (bottom + rank) ∧
      finiteEnergy univ mass (fun o => (cap o:ℝ)) h c ≤ (3/2 : ℝ)*(left+right) +
        (92/3 : ℝ)*(M^(h-1)*(bottom+rank))^(2/h) := by
  intro bottom rank
  let V (x) := min (S x) (J x)
  have hv (x) : V x ∈ Icc l u := by
    obtain ⟨_,_⟩ := mem_Icc.mp (hJ x)
    obtain ⟨_,_⟩ := mem_Icc.mp (hS x)
    unfold V
    rw [mem_Icc]
    omega
  have hd (i) (_ : i ∈ Ioc l u) : (∑ x, w x*(if i ≤ V x then 1 else 0)) ≤
      ∑ x, w x*(if i ≤ J x then 1 else 0) := by
    apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (hw x)
    unfold V
    split_ifs <;> first | omega | norm_num
  obtain ⟨k,hk,θ,hθ,hm,hu',hme,hconv⟩ :=
    triple_signed_cap w w J V l u hw hw hl hu hu hJ hv hd
  let mass (o : Ω × Bool) := w o.1 * (if o.2 then θ else 1-θ)
  let cap (o : Ω × Bool) := min (J o.1) (k + if o.2 then 1 else 0)
  have he : (∑ x, w x*((G x:ℝ)-(V x:ℝ))) = bottom+rank :=
    finite_node_loss w G S J l u hJ hS
  refine ⟨k,hk,θ,hθ,hm,hu',hme.trans ?_,?_⟩
  · rw [← he]
    simp only [mul_sub,sum_sub_distrib,sub_sub_cancel]
  have hbound (x) (_ : x ∈ univ) : 0 ≤ (G x:ℝ)-V x ∧ (G x:ℝ)-V x ≤ M := by
    have h₁ := (min_le_left (S x) (J x)).trans (hG x).1
    exact ⟨sub_nonneg.mpr (by exact_mod_cast h₁),le_trans
      (sub_le_sub (Int.cast_le.mpr (hG x).2) (Int.cast_le.mpr (mem_Icc.mp (hv x)).1)) hwidth⟩
  have ht := finite_energy_increase univ w (fun x => (G x:ℝ)) (fun x => (V x:ℝ))
    M h c left right (fun x _ => hw x) hu hh hM hc hc' hbound hg
  dsimp only at ht
  rw [he] at ht
  have hnorm (p : ℝ) (hp : 1 ≤ p) :
      centeredPowerNorm univ mass p (fun o => (cap o:ℝ)) ^ 2 ≤
        centeredPowerNorm univ w p (fun x => (V x:ℝ)) ^ 2 := by
    let m := ∑ x, w x*(V x:ℝ)
    unfold centeredPowerNorm weightedPowerNorm
    change ((∑ o, mass o * |(cap o:ℝ)-(∑ y, mass y*(cap y:ℝ))|^p)^(1/p)) ^ 2 ≤ _
    have hm' : (∑ y, mass y*(cap y:ℝ)) = m := hme
    rw [hm']
    have hn : 0 ≤ ∑ o, mass o * |(cap o:ℝ)-m|^p :=
      sum_nonneg fun o _ => mul_nonneg (hm o).1 (by positivity)
    have hp' : 0 < p := by linarith
    exact pow_le_pow_left₀ (Real.rpow_nonneg hn _) (Real.rpow_le_rpow hn
      (hconv (fun i => |(i:ℝ)-m|^p) (pair_convex_centered m p hp)) (by positivity)) _
  exact (add_le_add (hnorm _ (by norm_num))
    (mul_le_mul_of_nonneg_left (hnorm h (by linarith)) hc)).trans ht

end Window.Pairs
