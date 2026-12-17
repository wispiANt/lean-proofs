module
public import Biclique.Counting
@[expose] public section
namespace Biclique
open Finset
open scoped Classical
variable {B I C Γ : Type} [Fintype B] [Fintype I] [Fintype C] [Fintype Γ]
  {X Y : Family B} {r s n d k : ℕ}
  {site : I → B} {menu : I → Finset C} {g : C → Γ}

def MatchData (Y : Family B) (site : I → B) (menu : I → Finset C) (g : C → Γ)
    (r s k : ℕ) :=
  ∀ y, Y y → ∃ E m, Rows.Distribution g (fun j : ↥(over site y) => menu j.val)
    k (Fintype.card Γ) r s E m ∧
    ∀ v ∈ y, ∀ c, 3*k ≤ 8*r*s*(univ.filter fun j : ↥(over site y) =>
      site j.val = v ∧ c ∈ menu j.val).card

theorem right_support (h : Loom X Y r s n d) (hs : 0 < s)
    (data : MatchData Y site menu g r s k) (i : I) (c : C) (m : c ∈ menu i) :
    ∃ q, Right Y site menu q ∧ q c = i := by
  obtain ⟨y,hy,iy⟩ := h.right.support (site i)
  obtain ⟨_,_,dist,freq⟩ := data y hy
  let j : ↥(over site y) := ⟨i,mem_filter.mpr ⟨mem_univ _,iy⟩⟩
  obtain ⟨e,ej,ok⟩ := Rows.extend dist hs (univ.filter fun a => site a.val = site i)
    (by simpa only [filter_filter] using freq _ iy) j c m
  exact ⟨_,right_of_match hy e ok,by simp [← ej,j]⟩

omit [Fintype B] in
theorem hall_touches (data : MatchData Y site menu g r s k)
    {S : Finset (I × C)} (bl : Blocks (Right Y site menu) S) (b : S.card ≤ 2*k)
    (y : Finset B) (hy : Y y)
    (one : ∀ i ∈ thick menu S r, site i ∈ y →
      ∀ j ∈ thick menu S r, site j ∈ y → i = j)
    (free : ∀ i ∈ thick menu S r, site i ∈ y → ¬ menu i ⊆ fiber S i)
    (v : B) (vy : v ∈ y) :
    k ≤ 4*r*s*number site (touches S) v := by
  obtain ⟨_,_,dist,freq⟩ := data y hy
  let J := over site y
  have mem (i : ↥J) : site i.val ∈ y := (mem_filter.mp i.property).2
  have pay : ∑ i : ↥J, (fiber S i.val).card ≤ 2*k := by
    rw [← sum_subtype J (fun _ => Iff.rfl) (fun i => (fiber S i).card)]
    exact (sum_le_sum_of_subset (subset_univ _)).trans ((fiber_card S).le.trans b)
  have t := Rows.right_hall dist (fun i => fiber S i.val) pay (by
    apply card_le_one.mpr
    intro i hi j hj
    exact Subtype.ext (one _ (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩) (mem i)
      _ (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩) (mem j))) (by
    intro i
    by_contra! h
    exact free _ (mem_filter.mpr ⟨mem_univ _,by omega⟩) (mem i)
      (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))) (by
    intro e
    by_contra! fail
    obtain ⟨c,hc⟩ := bl _ (right_of_match hy e fun j => (fail j).1)
    exact (fail (e.symm c)).2 (by simpa using hc))
    (univ.filter fun j => site j.val = v) (by simpa only [filter_filter] using freq v vy)
  apply t.trans
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro i hi
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,
    (mem_filter.mp (mem_filter.mp hi).1).2⟩
end Biclique
