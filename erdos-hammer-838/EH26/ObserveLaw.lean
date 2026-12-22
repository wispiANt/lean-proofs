module

public import EH26.BandObservation
public import EH26.BandProcess
public import EH26.BandSource
public import EH26.RegisterEnumerate

/-! Rational kernels for the ordinary posterior process. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d}

def bind (L : Law X) (M : X → Law Y) : Law Y where
  atoms := L.atoms.flatMap fun a => (M a.1).atoms.map fun b => (b.1,a.2*b.2)
  positive := by
    intro z hz
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact Rat.mul_pos (L.positive _ hx) ((M x.1).positive _ hy)
  normal := by
    rw [sum_total]
    suffices ∀ l : List (X × Rat), total (l.flatMap fun a =>
        (M a.1).atoms.map fun b => (b.1,a.2*b.2)) Prod.snd = total l Prod.snd from
      (this _).trans (normal L)
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons,total_append,mapped,total,ih,total_mul,normal,Rat.mul_one]

theorem integrals (L : Law X) (M : X → Law Y) (f : Y → Rat) :
    (bind L M).mean f = L.mean (fun x => (M x).mean f) := by
  simp only [bind,Law.mean,sum_total]
  induction L.atoms with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,total_append,mapped,total,ih]
    simp only [Rat.mul_assoc,total_mul]

theorem occurs (L : Law X) (M : X → Law Y) {y : Y} :
    Occurs (bind L M) y ↔ ∃ x, Occurs L x ∧ Occurs (M x) y := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hw
    obtain ⟨b,hb,e⟩ := List.mem_map.mp h
    cases e
    exact ⟨_,⟨_,ha⟩,_,hb⟩
  · rintro ⟨x,⟨u,hu⟩,v,hv⟩
    exact ⟨u*v,List.mem_flatMap.mpr ⟨_,hu,List.mem_map.mpr ⟨_,hv,rfl⟩⟩⟩

def sumLaw (xs : List X) (p : X → Rat) (pos : ∀ x ∈ xs, 0 < p x) (unit : total xs p = 1) :
    Law X where
  atoms := xs.map (fun x => (x,p x))
  positive := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact pos _ hx
  normal := by rw [sum_total,mapped]; exact unit

theorem mean_sumLaw {xs : List X} {p : X → Rat} {pos unit} (f : X → Rat) :
    (sumLaw xs p pos unit).mean f = total xs (fun x => p x * f x) := by
  simp only [sumLaw,Law.mean,sum_total,mapped]

theorem in_sumLaw {xs : List X} {p : X → Rat} {pos unit} {x : X} :
    Occurs (sumLaw xs p pos unit) x ↔ x ∈ xs := by
  simp [Occurs,sumLaw]
  exact ⟨fun ⟨_,a,h,e,_⟩ => e ▸ h,fun h => ⟨_,x,h,rfl,rfl⟩⟩

theorem remove_zero (l : List X) (p f : X → Rat) (nn : ∀ x ∈ l, 0 ≤ p x) :
    total (l.filter fun x => decide (0 < p x)) (fun x => p x * f x) =
    total l (fun x => p x * f x) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have h := nn x (by simp)
    specialize ih (fun y hy => nn y (by simp [hy]))
    rw [List.filter_cons,total]
    split
    · rw [total,ih]
    · rename_i e
      simp only [decide_eq_true_eq] at e
      rw [ih,show p x = 0 by grind,Rat.zero_mul,Rat.zero_add]

def law (xs : List X) (p : X → Rat) (nn : ∀ x ∈ xs, 0 ≤ p x) (unit : total xs p = 1) :
    Law X :=
  sumLaw (xs.filter fun x => decide (0 < p x)) p
    (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2) (by
      simpa only [Rat.mul_one,unit] using remove_zero xs p (fun _ => 1) nn)

theorem mean_law {xs : List X} {p : X → Rat} {nn unit} (f : X → Rat) :
    (law xs p nn unit).mean f = total xs (fun x => p x * f x) :=
  (mean_sumLaw f).trans (remove_zero xs p f nn)

theorem in_law {xs : List X} {p : X → Rat} {nn unit} {x : X} :
    Occurs (law xs p nn unit) x ↔ x ∈ xs ∧ 0 < p x := by
  simp only [law,in_sumLaw,List.mem_filter,decide_eq_true_eq]

def draw (P : Posterior F) := sumLaw P.xs P.μ P.pos P.normal

theorem in_draw {P : Posterior F} {x : Point} : Occurs (draw P) x ↔ x ∈ P.xs := in_sumLaw

theorem mean_draw (P : Posterior F) (f : Point → Rat) : (draw P).mean f = P.avg f :=
  mean_sumLaw f

theorem has_label (P : Posterior F) : ∃ x, x ∈ P.xs := by
  apply List.exists_mem_of_ne_nil
  intro h
  have e := P.normal
  rw [h,total] at e
  contradiction

theorem unit_atom (P : Posterior F) {x} (hx : x ∈ P.xs) : P.μ x ≤ 1 :=
  Rat.le_trans (Cutting.item_le (w:=P.μ) (fun y hy => Rat.le_of_lt (P.pos y hy)) hx)
    (by rw [P.normal]; exact Rat.le_refl)

end EH26.Observe
