module

public import EH26.ExtractExperiments

/-! Finite mixtures and independent offspring on the same rational laws
used by the extraction. Support membership is occurrence. -/

@[expose] public section
namespace EH26.Registers
open Erdos838.Core Erdos838.Extraction EH25.Geo

variable {X Y Z : Type}

def Occurs (L : Law X) (x : X) := ∃ w, (x,w) ∈ L.atoms

theorem mono (L : Law X) {f g : X → Rat} (h : ∀ x, Occurs L x → f x ≤ g x) :
    L.mean f ≤ L.mean g := by
  unfold Law.mean
  rw [sum_total,sum_total]
  apply total_le
  intro x hx
  exact Rat.mul_le_mul_of_nonneg_left (h x.1 ⟨x.2,hx⟩) (Rat.le_of_lt (L.positive x hx))

theorem congr_mean (L : Law X) {f g : X → Rat} (h : ∀ x, Occurs L x → f x = g x) :
    L.mean f = L.mean g :=
  Rat.le_antisymm (mono L fun x hx => by rw [h x hx]; exact Rat.le_refl)
    (mono L fun x hx => by rw [h x hx]; exact Rat.le_refl)

theorem sum_mean (L : Law X) (ys : List Y) (f : X → Y → Rat) :
    L.mean (fun x => total ys (f x)) = total ys (fun y => L.mean (fun x => f x y)) := by
  induction ys with
  | nil => exact L.constant _
  | cons y ys ih => simp only [total,L.add,ih]

theorem exchange (L : Law X) (M : Law Y) (f : X → Y → Rat) :
    L.mean (fun x => M.mean (f x)) = M.mean (fun y => L.mean (fun x => f x y)) := by
  simp only [Law.mean,sum_total,← total_mul]
  rw [total_swap]
  apply total_eq
  intro y _
  exact total_eq _ _ _ (fun _ _ => by grind)

theorem normal (L : Law X) : total L.atoms Prod.snd = 1 := (sum_total ..).symm.trans L.normal

theorem mapped (xs : List X) (g : X → Y) (f : Y → Rat) :
    total (xs.map g) f = total xs (fun x => f (g x)) := by
  induction xs <;> simp_all [total]

def point (x : X) : Law X where
  atoms := [(x,1)]
  positive := by simp; decide
  normal := by simp [sumOn,Rat.add_zero]

@[simp] theorem point_mean (x : X) (f : X → Rat) : (point x).mean f = f x := by
  simp [point,Law.mean,sumOn,Rat.add_zero]

def independent (L : Law X) (M : Law Y) (g : X → Y → Z) : Law Z where
  atoms := grid L.atoms M.atoms fun x y => (g x.1 y.1,x.2*y.2)
  positive := by
    intro z hz
    obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp hz
    obtain ⟨y,hy₀,rfl⟩ := List.mem_map.mp hy
    exact Rat.mul_pos (L.positive x hx) (M.positive y hy₀)
  normal := by
    rw [sum_total,grid_sum]
    simp only [total_mul,normal,Rat.mul_one]

@[simp] theorem independent_mean (L : Law X) (M : Law Y) (g : X → Y → Z) (f : Z → Rat) :
    (independent L M g).mean f = L.mean (fun x => M.mean (fun y => f (g x y))) := by
  simp only [Law.mean,independent,sum_total,grid_sum,← total_mul,Rat.mul_assoc]

theorem independent_occurs (L : Law X) (M : Law Y) (g : X → Y → Z) {z : Z} :
    Occurs (independent L M g) z ↔ ∃ x, Occurs L x ∧ ∃ y, Occurs M y ∧ g x y = z := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp hw
    obtain ⟨y,hy,e⟩ := List.mem_map.mp hy
    exact ⟨_,⟨_,hx⟩,_,⟨_,hy⟩,congrArg Prod.fst e⟩
  · rintro ⟨x,⟨a,ha⟩,y,⟨b,hb⟩,rfl⟩
    exact ⟨a*b,List.mem_flatMap.mpr ⟨_,ha,List.mem_map.mpr ⟨_,hb,rfl⟩⟩⟩

structure Coin where
  p : Rat
  q : Rat
  left : 0 < p
  right : 0 < q
  sum : p + q = 1

namespace Coin
variable (c : Coin)

def mix (L M : Law X) : Law X where
  atoms := (L.atoms.map fun x => (x.1,c.p*x.2)) ++ (M.atoms.map fun y => (y.1,c.q*y.2))
  positive := by
    intro z hz
    rcases List.mem_append.mp hz with h|h
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact Rat.mul_pos c.left (L.positive x hx)
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact Rat.mul_pos c.right (M.positive x hx)
  normal := by
    rw [sum_total,total_append,mapped,mapped]
    simp only [total_mul,normal,Rat.mul_one,c.sum]

@[simp] theorem mix_mean (L M : Law X) (f : X → Rat) :
    (c.mix L M).mean f = c.p*L.mean f + c.q*M.mean f := by
  simp only [Law.mean,mix,sum_total,total_append,mapped,← total_mul,Rat.mul_assoc]

theorem mix_occurs {L M : Law X} {x : X} :
    Occurs (c.mix L M) x ↔ Occurs L x ∨ Occurs M x := by
  constructor
  · rintro ⟨w,hw⟩
    rcases List.mem_append.mp hw with h|h
    · obtain ⟨⟨y,v⟩,hy,e⟩ := List.mem_map.mp h
      cases e
      exact .inl ⟨v,hy⟩
    · obtain ⟨⟨y,v⟩,hy,e⟩ := List.mem_map.mp h
      cases e
      exact .inr ⟨v,hy⟩
  · rintro (⟨w,hw⟩|⟨w,hw⟩)
    · exact ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨_,hw,rfl⟩)⟩
    · exact ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨_,hw,rfl⟩)⟩

theorem bound {u v b : Rat} (hu : u ≤ b) (hv : v ≤ b) : c.p*u + c.q*v ≤ b := by
  have := Rat.mul_le_mul_of_nonneg_left hu (Rat.le_of_lt c.left)
  have := Rat.mul_le_mul_of_nonneg_left hv (Rat.le_of_lt c.right)
  have := congrArg (· * b) c.sum
  grind

end Coin

end EH26.Registers
