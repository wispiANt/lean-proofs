module

public import TangentCosts

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded.Block

theorem tang_sound {r : ℕ} {a b d w v x : ℝ} {P : Data r a b d w} {B : Block}
    {A : Anchor} {X : Span} {U : Decay} {o : Offer} {c : Costs}
    (e : B.Fits P) (g : Anchored A P) (hx : X.Has x) (he : Data.coord r a b v = -x)
    (hv : v ∈ Ioo (0:ℝ) 1) (hl : v ≤ d) (hz : P.z ≤ v)
    (ok : B.tangCheck A X U o c) : c.Covers P (Large.price P.clock) v := by
  simp only [tangCheck,Bool.and_eq_true,Fr.vle] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb,hy⟩,ht⟩,hprice⟩,heta⟩,hone⟩,hr⟩,hs⟩,hT⟩,hden⟩,hp⟩,hh⟩,hlate⟩ := ok
  have ha := hl.trans P.da.le
  have hA := a_bound e hb hx he hv (y_mem e g hb hx he hl hy)
  have hη : eta P.clock v ∈ Icc c.lo.val c.hi.val :=
    (eta_mem e hb hx he hv ha).widen (b := ⟨c.lo,c.hi⟩) heta
  rw [Fr.vnat,Nat.cast_one] at hone
  have hy' : decayCheck A X U := by simp only [yCheck,Bool.and_eq_true] at hy; exact hy.1.1
  have tau := (tau_mem g hx he hl hy').2.trans ht
  have hN : 0 < (B.t.hi.mul (Fr.nat (B.h-1))).val := by
    have : 0 < B.h-1 := by have := e.rank.2; have := P.rank; omega
    have ht : 0 < B.t.hi.val := by linarith [P.lo,e.odds.2]
    rw [Fr.vmul,Fr.vnat]
    positivity
  have hp' := priceQ_ok hv (P.scale_left e.odds.2 e.rank.2 ha) hN tau hprice
  refine ⟨hη.1,hη.2,hone,?_,?_,(tang_pref e g hb hx he hv hl hT hden).trans hp,?_⟩
  · rw [Fr.vmul,Fr.vsub,Fr.vnat,Nat.cast_one] at hr
    rw [(P.left ha).2,sub_zero]
    exact (mul_le_mul hA ((sub_le_sub_left hη.1 1).trans (le_max_right _ _))
      (sub_nonneg.mpr (hη.2.trans hone)) (Fr.nn _)).trans hr
  · rw [Fr.vadd,Fr.vadd] at hs
    exact (tang_sign e g hb hx he hv hl hz hT hA).trans (by linarith only [hs])
  · rw [Fr.vmul,Fr.vmul,Fr.vdiv] at hlate
    exact (mul_le_mul (mul_le_mul hA hp' (Large.price_nn _ hv) (Fr.nn _))
      (div_le_div₀ c.hi.nn hη.2 (Span.positive_ok hh) (height_mem e hb ha).1)
      (div_nonneg (P.en hv) (P.clock.hpos (Ioo_subset_Icc_self hv)).le)
      (mul_nonneg (Fr.nn _) o.price.nn)).trans hlate

end AllColours.Bounded.Block
