module

public import EH25.GeoObservation
public import EH26.ObserveChannel

/-! Finite answer coding, deterministic channels, and conditional chain laws. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}

theorem lookup {α : Type} {a : α} {l : List α} (h : a ∈ l) :
    l[l.idxOf a]? = some a := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    by_cases e : b = a
    · subst b; simp
    · rw [List.idxOf_cons]
      simp [cond_eq_if,beq_iff_eq,e,ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))]

theorem delta {a : X} {l : List X} (nd : l.Nodup) (h : a ∈ l) (f : X → Rat) :
    total l (fun x => bit (a = x)*f x) = f a := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨no,n⟩ := List.nodup_cons.mp nd
    rw [total]
    rcases List.mem_cons.mp h with rfl|q
    · have z : total xs (fun y => bit (a = y)*f y) = total xs (fun _ => 0) :=
        total_eq _ _ _ fun y hy => by
          rw [bit_no (show a ≠ y from fun e => no (e.symm ▸ hy)),Rat.zero_mul]
      rw [z,total_const,bit_yes rfl,Rat.mul_zero,Rat.one_mul,Rat.add_zero]
    · rw [bit_no (show a ≠ x from fun e => no (e ▸ q)),Rat.zero_mul,Rat.zero_add,ih n q]

theorem single {a : X} {l : List X} (nd : l.Nodup) (h : a ∈ l) :
    total l (fun x => bit (a = x)) = 1 := by
  simpa only [Rat.mul_one] using delta nd h (fun _ => 1)

def ask (P : Posterior F) (f : Point → X) : Channel P X where
  options := (Cutting.dedup (P.xs.map f)).choose
  base _ := 1
  nonneg _ _ := by decide
  sees x a := f x = a
  width _ := 1
  pos _ _ := by decide
  unit _ _ := Rat.le_refl
  covers := by
    intro x hx
    obtain ⟨_,nd,h⟩ := (Cutting.dedup (P.xs.map f)).choose_spec
    simp only [Rat.one_mul]
    exact single nd (h _ (List.mem_map_of_mem hx))
  thin := by
    intro a _
    rw [← P.normal]
    apply total_le
    intro x hx
    split
    · have h := Rat.div_mul_cancel (a:=P.μ x) (show (1:Rat) ≠ 0 by decide); rw [Rat.mul_one] at h; rw [P.normal,h]; exact Rat.le_refl
    exact Rat.le_of_lt (P.pos _ hx)

theorem response (P : Posterior F) (f : Point → X) (g : X → Rat) :
    (ask P f).publicLaw.mean g = P.avg (fun x => g (f x)) := by
  rw [← (ask P f).marginal (fun x => g (f x))]
  apply congr_mean
  intro a ha
  let Q := (ask P f).update a
  rw [← Q.const (g a)]
  unfold Posterior.avg
  apply total_eq
  intro x hx
  have e : f x = a := (((ask P f).mem ha).mp hx).2
  dsimp only [Q]; rw [e]

def image (L : Law X) (f : X → Y) := bind L fun x => point (f x)

theorem mean_image (L : Law X) (f : X → Y) (g : Y → Rat) :
    (image L f).mean g = L.mean (fun x => g (f x)) := by simp only [image,integrals,point_mean]

theorem in_image (L : Law X) (f : X → Y) {y : Y} :
    Occurs (image L f) y ↔ ∃ x, Occurs L x ∧ f x = y := by
  rw [image,occurs]
  simp [Occurs,point,eq_comm]

def chance (L : Law X) (b : X → Prop) := L.mean fun x => bit (b x)

def given (L : Law X) (b : X → Prop) : Law X :=
  if h : 0 < chance L b then
    image (law L.atoms (fun a => (chance L b)⁻¹*(a.2 * bit (b a.1))) (by
      intro a ha
      exact Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr h))
        (Rat.mul_nonneg (Rat.le_of_lt (L.positive _ ha)) (bit_nn _))) (by
      rw [total_mul]
      have e : total L.atoms (fun a => a.2 * bit (b a.1)) = chance L b :=
        (sum_total ..).symm
      rw [e,Rat.inv_mul_cancel _ (Rat.ne_of_gt h)])) Prod.fst
  else L

theorem conditional {L : Law X} {b : X → Prop} (h : 0 < chance L b) (f : X → Rat) :
    chance L b * (given L b).mean f = L.mean (fun x => bit (b x)*f x) := by
  rw [given,dif_pos h,mean_image,mean_law,Law.mean,sum_total]
  simp only [Rat.mul_assoc]
  rw [total_mul,← Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt h),Rat.one_mul]

theorem in_given {L : Law X} {b : X → Prop} (h : 0 < chance L b) {x : X}
    (m : Occurs (given L b) x) : Occurs L x ∧ b x := by
  rw [given,dif_pos h,in_image] at m
  obtain ⟨⟨y,w⟩,ha,rfl⟩ := m
  obtain ⟨u,v⟩ := in_law.mp ha
  refine ⟨⟨_,u⟩,?_⟩
  apply Classical.byContradiction
  intro e
  dsimp only at v e
  rw [bit_no e,Rat.mul_zero,Rat.mul_zero] at v
  contradiction

end EH26.Observe
