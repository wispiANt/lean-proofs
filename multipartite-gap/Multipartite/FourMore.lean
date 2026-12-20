module
public import Multipartite.Basic
@[expose] public section
namespace Gap.Four
open Finset
variable {k m r : ℕ}

def merge (G : Graph k r) (f : Fin k → Fin m) (hf : Function.Surjective f) :
    Graph m r where
  V := G.V
  part := f ∘ G.part
  onto := hf.comp G.onto
  color := G.color
  symm := G.symm

theorem merge_cost (G : Graph k r) (f : Fin k → Fin m) (hf : Function.Surjective f)
    (hr : 2 ≤ r) : G.cost ≤ (merge G f hf).cost := by
  obtain ⟨S,hS,hs⟩ := (merge G f hf).exists_min hr
  rw [← hs]
  apply G.cost_le (S := S)
  intro y
  obtain ⟨p,hp,h⟩ := hS y
  refine ⟨p,hp,?_⟩
  clear hS
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih ⟨fun eq => e.1 (congrArg f eq),e.2⟩

theorem extend_bound {b : ℕ} (hm : 0 < m) (h : m ≤ k) (hr : 2 ≤ r)
    (H : ∀ G : Graph m r, G.cost ≤ b) (G : Graph k r) : G.cost ≤ b := by
  let f : Fin k → Fin m := fun i => ⟨i.val % m, Nat.mod_lt _ hm⟩
  have hf : Function.Surjective f := fun j =>
    ⟨j.castLE h, Fin.ext (Nat.mod_eq_of_lt j.isLt)⟩
  exact (merge_cost G f hf hr).trans (H _)

variable [NeZero k] [NeZero r]

def starColor (x y : Fin k × Fin r) : Fin r :=
  if x.1 = 0 then (if y.1 = 0 then 0 else x.2)
  else (if y.1 = 0 then y.2 else 0)

def stars (k r : ℕ) [NeZero k] [NeZero r] : Graph k r where
  V := Fin k × Fin r
  part := Prod.fst
  onto := fun i => ⟨(i,0),rfl⟩
  color := starColor
  symm := by
    intro x y
    by_cases hx : x.1 = 0 <;> by_cases hy : y.1 = 0 <;> simp [starColor,hx,hy]

def label (c : Fin r) (x : Fin k × Fin r) : Fin r :=
  if x.1 = 0 then x.2 else c

theorem invariant {c : Fin r} {x y : Fin k × Fin r} (h : (stars k r).Reach c x y) :
    label c x = label c y := by
  induction h with
  | refl => rfl
  | @tail a b _ e ih =>
    apply ih.trans
    change a.1 ≠ b.1 ∧ starColor a b = c at e
    rw [← e.2]
    by_cases ha : a.1 = 0
    · have hb : b.1 ≠ 0 := fun h => e.1 (ha.trans h.symm)
      simp [label,starColor,ha,hb]
    · by_cases hb : b.1 = 0 <;> simp [label,starColor,ha,hb]

theorem star_cost (k r : ℕ) [NeZero k] [NeZero r] (hr : 2 ≤ r) :
    (stars k r).cost = r := by
  apply le_antisymm
  · let S := univ.image (fun c : Fin r => (c,((0 : Fin k),c)))
    have hs : S.card ≤ r := card_image_le.trans (by simp)
    apply le_trans _ hs
    apply (stars k r).cost_le (S := S)
    rintro ⟨i,c⟩
    refine ⟨(c,(0,c)),?_,?_⟩
    · exact (show (c,((0 : Fin k),c)) ∈ S from mem_image.mpr ⟨c,mem_univ _,rfl⟩)
    by_cases hi : i = 0
    · subst i; exact .refl
    · exact .single ⟨Ne.symm hi,show starColor ((0 : Fin k),c) (i,c) = c by simp [starColor,hi]⟩
  · obtain ⟨S,hS,hs⟩ := (stars k r).exists_min hr
    let f : Fin r × (Fin k × Fin r) → Fin r := fun p => label p.1 p.2
    have he : S.image f = univ := by
      apply eq_univ_of_forall
      intro i
      obtain ⟨p,hp,h⟩ := hS (0,i)
      exact mem_image.mpr ⟨p,hp,(invariant h).trans (by simp [label])⟩
    rw [← hs]
    have hle : (S.image f).card ≤ S.card := card_image_le
    rw [he,card_univ,Fintype.card_fin] at hle
    exact hle

theorem many_lower (k : ℕ) (hk : 4 ≤ k) : ∃ G : Graph k 4, G.cost = 4 := by
  let : NeZero k := ⟨by omega⟩
  exact ⟨stars k 4,star_cost k 4 (by decide)⟩
end Gap.Four
