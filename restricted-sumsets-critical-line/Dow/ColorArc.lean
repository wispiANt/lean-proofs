module

public import Dow.Arc
public import Dow.TransportMatching

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-! An almost invariant proper set with at most one exit is a single arc. -/
open Finset
namespace Dow
variable {p : ℕ} [Fact p.Prime]

lemma step_full {A : Finset (ZMod p)} {t : ZMod p} (ht : t ≠ 0)
    (ha : A.Nonempty) (hc : ∀ x ∈ A, x + t ∈ A) : A = univ := by
  by_contra hn
  have hp := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, hn⟩)
  rw [card_univ, ZMod.card] at hp
  obtain ⟨x,hx⟩ := card_pos.mp (prime_loss_pos _ ha hp ht)
  exact (mem_filter.mp hx).2 (hc _ (mem_filter.mp hx).1)

lemma one_loss_arc {S : Finset (ZMod p)} {t : ZMod p} (ht : t ≠ 0)
    (hs : S.Nonempty) (hn : S ≠ univ) (hb : loss S t ≤ 1) :
    ∃ x l, l ≤ p ∧ S = arc x t l := by
  have hp := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, hn⟩)
  rw [card_univ, ZMod.card] at hp
  obtain ⟨x,hx⟩ := card_pos.mp (prime_loss_pos _ hs hp (neg_ne_zero.mpr ht))
  rw [← loss_neg] at hb
  have hstep (n : ℕ) (hl : n+1 < p) (hm : x + ((n+1 : ℕ) : ZMod p)*t ∈ S) :
      x + (n : ZMod p)*t ∈ S := by
    by_contra h
    have hh : x + ((n+1 : ℕ) : ZMod p)*t + -t ∉ S := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, add_neg_cancel_right]
      exact h
    have he := card_le_one.mp hb _ hx _ (mem_filter.mpr ⟨hm,hh⟩)
    have hz := (mul_eq_zero.mp (left_eq_add.mp he)).resolve_right ht
    have hval := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt hl, ZMod.val_zero] at hval
    omega
  have hdown (n : ℕ) (hl : n < p) (hm : x + (n : ZMod p)*t ∈ S) :
      ∀ i ≤ n, x + (i : ZMod p)*t ∈ S := by
    induction n with
    | zero => simpa using hm
    | succ n ih =>
      intro i hi
      rcases hi.eq_or_lt with rfl | hi
      · exact hm
      · exact ih (by omega) (hstep _ hl hm) _ (by omega)
  obtain ⟨a,ha,hmax⟩ := exists_max_image S (fun y => ((y-x)/t).val) hs
  let n := ((a-x)/t).val
  have hlt : n < p := ZMod.val_lt _
  refine ⟨x,n+1,hlt,?_⟩
  apply Subset.antisymm
  · exact fun y hy => (mem_arc_iff_val ht hlt).mpr (Nat.lt_succ_of_le (hmax y hy))
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp hy
    apply hdown n hlt _ i (Nat.le_of_lt_succ hi)
    unfold n
    rwa [ZMod.natCast_zmod_val,div_mul_cancel₀ _ ht,add_sub_cancel]

end Dow
