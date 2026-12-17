module
public import FiskMinors.Cone
public import FiskMinors.Weighted
public import FiskMinors.Fractions
public section
open Polynomial
namespace Fisk

theorem Good.nonpos {p : P} (h : Good p) : p.IsNonposRealRooted := by
  have hl : 0 < p.leadingCoeff := h.1 _ le_rfl
  have hn : p ≠ 0 := by intro e; simp [e] at hl
  refine ⟨⟨splits_of_aeval_complex_ne_zero hn (fun z hz he => hz.ne' (h.2 z he).1), hl⟩, ?_⟩
  intro r hr
  exact (h.2 r (by rw [real_val, (mem_roots'.mp hr).2, Complex.ofReal_zero])).2.le

theorem good_prod (c : ℝ) (hc : 0 < c) (s : Multiset ℝ) (hs : ∀ x ∈ s, x < 0) :
    Good (C c * (s.map fun x => X - C x).prod) := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one]
    constructor
    · simpa [coeff_C] using hc
    · intro z hz
      simp [val, hc.ne'] at hz
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, sub_eq_add_neg, ← map_neg]
    exact (ih (fun x hx => hs x (by simp [hx]))).X_add_C_mul (neg_pos.mpr (hs a (by simp)))

theorem good_of_nonpos {p : P} (h : p.IsNonposRealRooted) (hz : 0 < p.coeff 0) :
    Good p := by
  have hn (x : ℝ) (hx : x ∈ p.roots) : x < 0 := by
    apply lt_of_le_of_ne (h.2 x hx)
    rintro rfl
    exact hz.ne' (by simpa [IsRoot, coeff_zero_eq_eval_zero] using (mem_roots'.mp hx).2)
  rw [h.1.1.eq_prod_roots]
  exact good_prod _ h.1.2 _ hn

theorem cert_pencil {p q : P} (h : Cert p q)
    (hp : p.IsNonposRealRooted) (hq : Good q) : Pencil q p :=
  hq.pencil_iff.mpr ((brandenInterlaces_iff_im_div_nonpos hp.1 hq.nonpos.1).mp
    (h.interlace hp hq.nonpos))

theorem repr_prod {p : P} (h : p.IsNonposRealRooted) :
    ∃ s : Multiset ℝ, (∀ a ∈ s, 0 ≤ a) ∧ s.card = p.natDegree ∧
      p = C p.leadingCoeff * (s.map fun a => X + C a).prod := by
  refine ⟨p.roots.map Neg.neg, ?_, by rw [Multiset.card_map, splits_iff_card_roots.mp h.1.1], ?_⟩
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp ha
    exact neg_nonneg.mpr (h.2 x hx)
  · simpa [Multiset.map_map, Function.comp_def, sub_eq_add_neg] using h.1.1.eq_prod_roots

theorem del_props {p f : P} {x : ℝ} (hf : f.IsNonposRealRooted) (he : f = (X-C x)*p) :
    0 ≤ -x ∧ p.IsNonposRealRooted ∧ p.natDegree+1 = f.natDegree := by
  have hn : f ≠ 0 := by
    intro e
    have := hf.1.2
    simp [e] at this
  have hp : p ≠ 0 := fun e => hn (by simp [he,e])
  have hd : p ∣ f := ⟨_, by rw [he,mul_comm]⟩
  refine ⟨neg_nonneg.mpr (hf.2 _ ((mem_roots hn).mpr (by simp [IsRoot,he]))),
    hf.of_dvd hd ?_, ?_⟩
  · have := hf.1.2
    simpa [he, leadingCoeff_mul] using this
  · rw [he, natDegree_mul (X_sub_C_ne_zero x) hp, natDegree_X_sub_C, add_comm]
end Fisk
