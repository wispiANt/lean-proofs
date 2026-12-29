module

public import GeneralPosition.RealPrice
public import GeneralPosition.Plan

@[expose] public section

open Finset
namespace Cascade.Failure
open Scalar
noncomputable section
variable {d r k c j : ℕ} {f : Failure d r k}
    {m n a b p : ℝ}

def Credit (f : Failure d r k) (c : ℕ) (t m R : ℝ) :=
  ∀ {J Y L}, f.Lists J Y L → Y ⊆ f.X → f.Floor J Y c →
    t ≤ (J.card:ℝ) → c*J.card ≤ transverse f.X f.x →
    m ≤ ((spare J Y L).card:ℝ) → R ≤ ((f.strict J Y).card:ℝ)

theorem raw (f : Failure d r k) (c : ℕ) (t : ℝ) (h : a ≤ m) : f.Credit c t m a := by
  intro J Y L hl _ _ _ _ hm
  exact (h.trans hm).trans (Nat.cast_le.mpr (card_le_card hl.spare_strict))

def Paid (f : Failure d r k) (c : ℕ) (t m z : ℝ) :=
  ∀ {J Y L}, f.Lists J Y L → Y ⊆ f.X → f.Floor J Y c →
    t ≤ (J.card:ℝ) → c*J.card ≤ transverse f.X f.x →
    m ≤ ((spare J Y L).card:ℝ) → ∀ i ∈ J, ∀ S, Edge f.X f.x (L i) S →
      z ≤ ((S ∩ f.strict J Y).card:ℝ) ∧ z < transverse f.X f.x

theorem Credit.spend (h : f.Credit c n m a) (hc : 1 ≤ c)
    (hp : 0 ≤ p) (hcost : Price (transverse f.X f.x) c j a p)
    (hb : b^2 ≤ (j:ℝ)*↑(j-1)*a) : f.Paid c (n+1) (m+p) b := by
  intro J Y L hl hg hf hn hJ hm i hi S he
  obtain ⟨W⟩ := hl.receiver hg hf hi he
  obtain ⟨q,hq⟩ := W.start he (hl.sub i hi) (hl.remove hi)
  apply Receiver.priced hc hcost _ hq (by rw [(he.anchor f.gp).1,W.row.supp.rank]) hb
  intro P u hP hsize
  obtain ⟨_,L',hl'⟩ := hP.1
  let Z := Y \ (S ∪ P)
  have hf' : f.Floor (J.erase i) Z c := by
    intro B hB hs l hj
    have hw := hB.add W.sub (sdiff_subset_sdiff Subset.rfl subset_union_left)
    have heq := hf _ hw (by
      intro t ht
      by_cases han : t = i
      · simpa [han] using W.row.supp
      rw [Function.update_of_ne han]
      exact hs t (mem_erase.mpr ⟨han,ht⟩)) l (mem_erase.mp hj).2
    rwa [Function.update_of_ne (mem_erase.mp hj).1] at heq
  change ⌈a⌉₊ ≤ (f.strict (J.erase i) Z).card
  apply Nat.ceil_le.mpr
  apply h hl' (sdiff_subset.trans hg) hf'
  · rw [← card_erase_add_one hi,Nat.cast_add,Nat.cast_one] at hn
    linarith
  · exact (Nat.mul_le_mul_left _ (card_le_card (erase_subset _ _))).trans hJ
  have hs := hl.remaining hi hl' le_rfl W.row.size hsize
  have hv : (↑(spare J Y L).card : ℝ) ≤ (↑(spare (J.erase i) Z L').card : ℝ) + ⌊p⌋₊ :=
    by exact_mod_cast Nat.sub_le_iff_le_add.mp hs
  linarith [Nat.floor_le hp]

theorem Paid.earn (h : f.Paid c n m b) (hb : 0 ≤ b) {t : ℝ} (ht : t ≤ n) :
    f.Credit c n m (t*b) := by
  intro J Y L hl hg hf hn hJ hm
  have hs : ∀ i ∈ J, ⌈b⌉₊ ≤ (L i ∩ f.strict J Y).card := by
    intro i hi
    obtain ⟨S,he⟩ := hl.edge i hi
    exact (Nat.ceil_le.mpr (h hl hg hf hn hJ hm i hi S he).1).trans
      (card_le_card (inter_subset_inter_right he.subset))
  have hh := hl.release_count _ hs
  have hu : J.card*⌈b⌉₊ ≤ (f.strict J Y).card := by omega
  exact (mul_le_mul (ht.trans hn) (Nat.le_ceil _) hb (Nat.cast_nonneg _)).trans
    (by exact_mod_cast hu)

end
end Cascade.Failure
