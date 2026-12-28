module

public import Joined.PairConvexPower
public import Joined.TripleSignedCap

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem pair_cap_distribution {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (J : Ω → ℤ)
    (μ : ℤ → ℝ) (a b : ℤ) (hab : a ≤ b) (hw : ∀ o, 0 ≤ w o) (hu : ∑ o, w o = 1)
    (hJ : ∀ o, J o ∈ Icc a b) (hμ : ∀ i ∈ Icc a b, 0 ≤ μ i)
    (hu' : ∑ i ∈ Icc a b, μ i = 1)
    (hdom : ∀ i ∈ Ioc a b, (∑ j ∈ Icc i b, μ j) ≤ ∑ o, w o * (if i ≤ J o then 1 else 0)) :
    ∃ k ∈ Icc a b, ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      let mass (o : Ω × Bool) := w o.1 * (if o.2 then θ else 1-θ)
      let cap (o : Ω × Bool) := min (J o.1) (k + if o.2 then 1 else 0)
      (∀ o, 0 ≤ mass o ∧ cap o ∈ Icc a b ∧ cap o ≤ J o.1) ∧
      (∑ o, mass o) = 1 ∧
      (∑ o, mass o * (cap o : ℝ)) = (∑ i ∈ Icc a b, (i:ℝ) * μ i) ∧
      ∀ h : ℝ, 1 ≤ h → (∑ o, mass o * |(cap o:ℝ)|^h) ≤ ∑ i ∈ Icc a b, μ i * |(i:ℝ)|^h := by
  let I := Icc a b
  have he (f : ℤ → ℝ) : (∑ i : ↥I, f i) = ∑ i ∈ I, f i := sum_attach I f
  have hd (i : ℤ) (hi : i ∈ Ioc a b) :
      (∑ j : ↥I, μ j * (if i ≤ j.val then 1 else 0)) ≤
        ∑ o, w o * (if i ≤ J o then 1 else 0) := by
    have hf : I.filter (fun j => i ≤ j) = Icc i b := by
      ext j
      simp only [I,mem_filter,mem_Icc]
      obtain ⟨_,_⟩ := mem_Ioc.mp hi
      omega
    refine (he (fun j => μ j * (if i ≤ j then 1 else 0))).trans_le ?_
    simp only [mul_ite,mul_one,mul_zero,← sum_filter,hf]
    simpa only [mul_ite,mul_one,mul_zero,← sum_filter] using hdom i hi
  obtain ⟨k,hk,θ,hθ,hp,hs,hm,hc⟩ := triple_signed_cap w (fun i : ↥I => μ i) J
    (fun i => i.val) a b hw (fun i => hμ i i.property) hab hu ((he μ).trans hu') hJ
    (fun i => i.property) hd
  refine ⟨k,hk,θ,hθ,hp,hs,hm.trans ((he (fun i => μ i * (i:ℝ))).trans ?_),?_⟩
  · exact sum_congr rfl fun i _ => mul_comm _ _
  · intro h hh
    exact (hc (fun i => |(i:ℝ)|^h) (pair_convex_power h hh)).trans_eq
      (he (fun i => μ i * |(i:ℝ)|^h))

end Window.Pairs
