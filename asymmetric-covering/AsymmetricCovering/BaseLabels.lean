module
public import AsymmetricCovering.Modulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A deterministic base labeling using distinct columns with nonzero first entry. -/
@[expose] public section
namespace AsymmetricCovering.Labeling
open Finset
noncomputable section

def distinctUp {n Q L : ℕ} (f : Word n → Fin Q × Fin L) (x : Word n) :=
  (upLabels f x).filter (fun y => y.1 ≠ (f x).1)

def Attains (Q n L : ℕ) (u : ℝ) :=
  ∃ f : Word n → Fin Q × Fin L, u * 2^n ≤ ∑ x, ((distinctUp f x).card : ℝ)

theorem mean_zeros (b : ℕ) :
    ∑ x : Word (2*b), (((univ \ x).card):ℝ) = b * 2^(2*b) := by
  let g := fun x : Word (2*b) => (x.card:ℝ)
  have he : (∑ x : Word (2*b), (((univ \ x).card):ℝ)) = ∑ x, g x := by
    let e : Equiv.Perm (Word (2*b)) := ⟨fun x => xᶜ,fun x => xᶜ,compl_compl,compl_compl⟩
    have h (x : Word (2*b)) : g (e x) = (((univ \ x).card):ℝ) := by
      change ((xᶜ.card):ℝ) = _
      rw [compl_eq_univ_sdiff]
    simpa only [h] using Equiv.sum_comp e g
  have hs : (∑ x : Word (2*b), (((univ \ x).card):ℝ)) + ∑ x, g x =
      2^(2*b) * (2*(b:ℝ)) := by
    rw [← sum_add_distrib]
    have h (x : Word (2*b)) : (((univ \ x).card):ℝ) + g x = 2*b := by
      unfold g
      exact_mod_cast (card_sdiff_add_card_eq_card (subset_univ x)).trans
        (card_univ.trans (Fintype.card_fin _))
    simp only [h,sum_const,nsmul_eq_mul,card_univ,Word,Fintype.card_finset,Fintype.card_fin]
    push_cast
    rfl
  linarith

theorem base {Q b : ℕ} (hq : 3 ≤ Q) (hb : 0 < b) :
    Attains Q (2*b) b b := by
  let : NeZero Q := ⟨by omega⟩
  let : NeZero b := ⟨hb.ne'⟩
  let A := {i : ZMod Q // i ≠ 0}
  have ha : Fintype.card A = Q-1 := by simp [A,Fintype.card_subtype_compl,ZMod.card]
  have hc : Fintype.card (Fin (2*b)) ≤ Fintype.card (A × ZMod b) := by
    rw [Fintype.card_fin,Fintype.card_prod,ha,ZMod.card]
    exact Nat.mul_le_mul_right b (by omega)
  let e := Function.Embedding.nonempty_of_card_le hc |>.some
  let v : Fin (2*b) → ZMod Q × ZMod b := fun i => ((e i).1.val,(e i).2)
  let E := Equiv.prodCongr (Fintype.equivFinOfCardEq (ZMod.card Q))
    (Fintype.equivFinOfCardEq (ZMod.card b))
  let f : Word (2*b) → Fin Q × Fin b := fun x => E (∑ i ∈ x, v i)
  refine ⟨f,?_⟩
  rw [← mean_zeros]
  refine sum_le_sum fun x _ => Nat.cast_le.mpr ?_
  have he (i) (hi : i ∈ univ \ x) :
      f (insert i x) = E (v i + ∑ j ∈ x, v j) := by
    simp only [f,sum_insert (mem_sdiff.mp hi).2]
  have hsub : upLabels f x ⊆ distinctUp f x := by
    intro y hy
    refine mem_filter.mpr ⟨hy,?_⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    rw [he i hi]
    intro eq
    have h := (Fintype.equivFinOfCardEq (ZMod.card Q)).injective eq
    exact (e i).1.property (add_right_cancel (h.trans (zero_add _).symm))
  refine le_trans ?_ (card_le_card hsub)
  unfold upLabels
  rw [card_image_of_injOn]
  intro i hi j hj h
  change f (insert i x) = f (insert j x) at h
  rw [he i hi,he j hj] at h
  have h' : v i = v j := add_right_cancel (E.injective h)
  exact e.injective (Prod.ext (Subtype.ext (congrArg Prod.fst h')) (congrArg (fun p : ZMod Q × ZMod b => p.2) h'))

end
end AsymmetricCovering.Labeling
