module

public import TreeSwitchZero.ExchangeFlatRatio
public import TreeSwitchZero.ParamDet
public import TreeSwitchZero.StartList

@[expose] public section


/-! Wu and Yang, Lemma 3.2, for the paired arrangement. The reference
form is outside all proper labelled spans. Thus a basis containing b
has a nonzero determinant after replacing b by q. Conversely, every
nonzero determinant used at the end gives a basis containing h. -/
namespace TreeSwitchZero.Residue.Forms.Flat
open Finset Substitution Submodule
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
    (A : Paired I) (ha : ∀ i b, A i (i,b) ≠ 0) (r : Col I) (q : Pol (Col I))
    (hq : Generic (Lin (Col I) ℝ) univ (arrangement A) q)
    (l : List (Label I)) (hl : l.length = Fintype.card (Directions r))

include hq

lemma entries_lin (i : Slot r) : entries A r q l hl i ∈ Lin (Col I) ℝ := by
  cases i with
  | inl => exact hq.1
  | inr => exact arrangement_lin _ _

lemma entries_det : linDet r (entries A r q l hl) ≠ 0 ↔
    Lin (Col I) ℝ ≤ span ℝ (insert q (arrangement A '' {i | i ∈ l})) := by
  rw [linDet_iff _ _ (entries_lin A r q hq l hl), entries_range]

lemma entries_nodup (hn : linDet r (entries A r q l hl) ≠ 0) : l.Nodup := by
  have hi := (linMatrix_independent _ _ (entries_lin A r q hq l hl)).mp
    (Matrix.linearIndependent_rows_of_det_ne_zero hn)
  apply List.nodup_iff_injective_get.mpr
  intro m n he
  obtain ⟨i,rfl⟩ := (index l hl).surjective m
  obtain ⟨j,rfl⟩ := (index l hl).surjective n
  have h : (Sum.inr i : Slot r) = .inr j := hi.injective (congrArg (arrangement A) he)
  rw [Sum.inr.inj h]

lemma covered_basis (h : Label I) (ho : arrangement A h ∉ space (arrangement A) l)
    (hn : linDet r (entries A r q l hl) ≠ 0) :
    basisValue A (insert h l.toFinset) ∈ Forms.space A := by
  have hd := entries_nodup A r q hq l hl hn
  have hs := (entries_det A r q hq l hl).mp hn
  refine subset_span ⟨insert h l.toFinset,?_,?_,rfl⟩
  · have hm : h ∉ l.toFinset := fun e => ho (member (List.mem_toFinset.mp e))
    have eq := Fintype.card_congr (columnEquiv r)
    change Fintype.card (Unit ⊕ Directions r) = _ at eq
    rw [Fintype.card_sum,Fintype.card_unit] at eq
    rw [card_insert_of_notMem hm,List.card_toFinset,List.dedup_eq_self.mpr hd,hl,add_comm,eq]
  · rw [coe_insert,Set.image_insert_eq,show (l.toFinset : Set (Label I)) = {i | i ∈ l}
      by ext; simp]
    apply hs.trans
    apply span_le.mpr
    rintro z (rfl | hz)
    · exact mem_span_insert_exchange (hs (arrangement_lin A h)) ho
    exact subset_span (Set.mem_insert_of_mem _ hz)

include ha

include hl in
lemma finish (h : Label I) (ho : arrangement A h ∉ space (arrangement A) l) :
    Covered (Subtype.val : Directions r → Col I) (arrangement A) q (Forms.space A) h l := by
  by_cases hn : linDet r (entries A r q l hl) = 0
  · have eq := evaluated A ha r q hq l hl
    have hu := inc_ne (ref_ne A q hq r)
    have hp : (∏ i, inc (arrangement A (lab l hl i))) ≠ 0 :=
      prod_ne_zero_iff.mpr fun _ _ => inc_ne (arrangement_ne A ha _)
    rw [hn,scalar,map_zero,map_zero,zero_mul] at eq
    refine ⟨0,zero_mem _,?_⟩
    rw [mul_zero]
    exact (mul_eq_zero.mp eq).resolve_left (mul_ne_zero hu hp)
  have hd := entries_nodup A r q hq l hl hn
  have hm := covered_basis A r q hq l hl h ho hn
  exact ⟨_,(Forms.space A).smul_mem (linDet r (entries A r q l hl)) hm,by
    rw [ratio_formula A ha r q hq l hl h hd ho,mul_smul_comm]⟩

lemma start (b : Label I) (t : RatFun (Col I)) (ht : t ∈ Forms.space A) :
    inc (arrangement A b) / inc q * t ∈
      span ℝ (Starts (Subtype.val : Directions r → Col I) (arrangement A) q b) := by
  have hs := exchange_span A ha b ht
  clear ht
  induction hs using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨B,hc,hB,hb,rfl⟩ := hz
    obtain ⟨l,hl,hd,rfl,ho,hlin⟩ := start_list A B b r q hq hc hB hb
    have hn := (entries_det A r q hq l hl).mpr hlin
    have hm : value (Subtype.val : Directions r → Col I) (arrangement A) q l ∈
        span ℝ (Starts (Subtype.val : Directions r → Col I) (arrangement A) q b) :=
      subset_span ⟨l,hl,ho,rfl⟩
    rw [ratio_formula A ha r q hq l hl b hd ho] at hm
    simpa only [inv_smul_smul₀ hn] using
      Submodule.smul_mem _ (linDet r (entries A r q l hl))⁻¹ hm
  | zero => simp
  | add _ _ _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c _ _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

theorem paired_step :
    ExchangeStep (Subtype.val : Directions r → Col I) (arrangement A) q (Forms.space A) :=
  step _ _ _ _ (arrangement_ne A ha) (start A ha r q hq)
    (fun h j hj => finish A ha r q hq j hj h)

end
end TreeSwitchZero.Residue.Forms.Flat
