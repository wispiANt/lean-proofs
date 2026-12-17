module
public import Biclique.SeedDefs
@[expose] public section
namespace Biclique.Seed
open Finset
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
theorem pt_len : ∀ t ∈ pairs, (pts t).card = 2 := by decide +kernel
theorem pr_len : ∀ t ∈ priv, (pts t).card = 1 := by decide +kernel
theorem st_size : ∀ i, (star i).card = 8 := by decide +kernel
theorem st_pr : ∀ i, (star i ∩ priv).card = 2 := by decide +kernel
theorem st_p : ∀ i, (star i ∩ pairs).card = 6 := by decide +kernel
theorem common : ∀ i j, i ≠ j → (star i ∩ star j).card = 1 := by decide +kernel
theorem outside : ∀ i, ∀ t ∈ pairs, i ∉ pts t →
    ((star i ∩ pairs).filter fun u => ¬apart t u).card ≤ 2 := by decide +kernel
@[simp] theorem mem_star {i t} : t ∈ star i ↔ i ∈ pts t := by simp [star]
@[simp] theorem mem_col {a t} : a ∈ col t ↔ t ∈ word a := by simp [col]
theorem splitT (S : Finset T) : S = (S ∩ pairs) ∪ (S ∩ priv) := by
  ext t
  simp [pairs, priv]
  grind
theorem dp : Disjoint pairs priv := by
  rw [disjoint_left]
  simp [pairs, priv]
theorem sumT (S : Finset T) (f : T → ℕ) :
    ∑ t ∈ S, f t = (∑ t ∈ S ∩ pairs, f t) + ∑ t ∈ S ∩ priv, f t := by
  conv => lhs; rw [splitT S, sum_union (dp.mono (inter_subset_right) (inter_subset_right))]
theorem cardT (S : Finset T) : S.card = (S ∩ pairs).card + (S ∩ priv).card := by
  simpa using sumT S (fun _ => 1)
def expand (S : Finset T) : Finset V := S.sigma fun _ => univ
@[simp] theorem mem_expand {S v} : v ∈ expand S ↔ v.1 ∈ S := by simp [expand]
theorem cardE (S : Finset T) :
    (expand S).card = (S ∩ pairs).card*3 + (S ∩ priv).card*2 := by
  simp only [expand, card_sigma, card_univ, Fintype.card_fin]
  rw [sumT S]
  congr 1
  · rw [sum_congr (s₂ := S ∩ pairs) (g := fun _ => 3) rfl (by
      intro x h; simp [wt, (mem_filter.mp (mem_inter.mp h).2).2])]
    simp
  · rw [sum_congr (s₂ := S ∩ priv) (g := fun _ => 2) rfl (by
      intro x h; simp [wt, not_lt.mpr (mem_filter.mp (mem_inter.mp h).2).2])]
    simp
theorem inc {α β : Type} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → Finset β) (g : β → Finset α)
    (h : ∀ a b, b ∈ f a ↔ a ∈ g b) :
    ∑ a ∈ s, (f a ∩ t).card = ∑ b ∈ t, (g b ∩ s).card := by
  have aux {γ : Type} [DecidableEq γ] (x y : Finset γ) :
      (x ∩ y).card = ∑ i ∈ y, if i ∈ x then 1 else (0:ℕ) := by
    rw [sum_ite_mem, inter_comm]; simp
  simp only [aux]
  rw [sum_comm]
  simp [h]
theorem sizeX : ∀ x, X x → x.card = 11 := by
  rintro x ⟨s, ⟨h,g,_⟩,e⟩
  have : x = expand s := by ext; simp [e]
  rw [this, cardE, h, g]
theorem sizeY : ∀ y, Y y → y.card = 8 := by
  rintro y ⟨i,h,e⟩
  rw [← card_image_iff.mpr h, e, st_size]
theorem ortho : ∀ x y, X x → Y y → ∃! v, v ∈ x ∧ v ∈ y := by
  rintro x y ⟨s,⟨_,_,h⟩,e⟩ ⟨i,inj,eq⟩
  obtain ⟨t,ht⟩ := card_eq_one.mp (h i)
  have m := mem_inter.mp (show t ∈ s ∩ star i by simp [ht])
  obtain ⟨v,hv,rfl⟩ := mem_image.mp (eq.symm ▸ m.2 : t ∈ y.image Sigma.fst)
  refine ⟨v,⟨(e v).mpr m.1,hv⟩,?_⟩
  rintro w ⟨hw,g⟩
  apply inj g hv
  apply mem_singleton.mp
  rw [← ht]
  exact mem_inter.mpr ⟨(e w).mp hw, eq ▸ mem_image_of_mem _ g⟩
end Biclique.Seed
