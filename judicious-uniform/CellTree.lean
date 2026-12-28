module

public import ZeroLate

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded

inductive Tree (α : Type) where
  | leaf : α → Tree α
  | fork : Fr → Tree α → Tree α → Tree α

namespace Tree
variable {α : Type} {x y : Fr} {t : Tree α}

def all (f : Fr → Fr → α → Bool) (x y : Fr) : Tree α → Bool
  | .leaf c => x.le y && f x y c
  | .fork z l r => x.le z && z.le y && all f x z l && all f z y r

def items : Tree α → List α
  | .leaf c => [c]
  | .fork _ l r => l.items ++ r.items

variable {f : Fr → Fr → α → Bool}

lemma pick {s : ℝ} (ok : t.all f x y) (h : s ∈ Icc x.val y.val) :
    ∃ c ∈ t.items, ∃ i j, f i j c ∧ s ∈ Icc i.val j.val := by
  induction t generalizing x y with
  | leaf c => exact ⟨c,by simp [items],x,y,(Bool.and_eq_true_iff.mp ok).2,h⟩
  | fork z l r il ir =>
    simp only [all,Bool.and_eq_true] at ok
    rcases le_total s z.val with h'|h'
    · obtain ⟨c,hc,g⟩ := il ok.1.2 ⟨h.1,h'⟩
      exact ⟨c,List.mem_append_left _ hc,g⟩
    · obtain ⟨c,hc,g⟩ := ir ok.2 ⟨h',h.2⟩
      exact ⟨c,List.mem_append_right _ hc,g⟩

lemma ordered {s u : ℝ} (ok : t.all f x y) (hs : x.val ≤ s) (h : s ≤ u) (hu : u ≤ y.val) :
    ∃ xs c ys, t.items = xs ++ c :: ys ∧
      (∃ i j, f i j c ∧ s ∈ Icc i.val j.val) ∧
      ∃ d ∈ c::ys, ∃ i j, f i j d ∧ u ∈ Icc i.val j.val := by
  induction t generalizing x y with
  | leaf c =>
    have hc := (Bool.and_eq_true_iff.mp ok).2
    exact ⟨[],c,[],rfl,⟨x,y,hc,hs,h.trans hu⟩,c,by simp,x,y,hc,hs.trans h,hu⟩
  | fork z l r il ir =>
    simp only [all,Bool.and_eq_true] at ok
    rw [items]
    rcases le_total u z.val with hz|hz
    · obtain ⟨xs,c,ys,he,g,d,hd,k⟩ := il ok.1.2 hs hz
      exact ⟨xs,c,ys ++ r.items,by simp [he],g,d,List.mem_append_left _ hd,k⟩
    rcases le_total z.val s with ht|ht
    · obtain ⟨xs,c,ys,he,g,k⟩ := ir ok.2 ht hu
      exact ⟨l.items ++ xs,c,ys,by simp [he],g,k⟩
    obtain ⟨c,hc,g⟩ := pick ok.1.2 (show s ∈ Icc x.val z.val from ⟨hs,ht⟩)
    obtain ⟨xs,ys,he⟩ := List.append_of_mem hc
    obtain ⟨d,hd,k⟩ := pick ok.2 (show u ∈ Icc z.val y.val from ⟨hz,hu⟩)
    exact ⟨xs,c,ys ++ r.items,by simp [he],g,d,List.mem_append_right (c::ys) hd,k⟩

end Tree
end AllColours.Bounded
