module

public import EH26.RegisterReady

/-! Draw every auxiliary chain on a common rational probability space.
Only histories and cells of the ordinary path govern these draws. -/

@[expose] public section
namespace EH26.Laws
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers
variable {X Y : Type}

def bind (L : Law X) (M : X → Law Y) : Law (X × Y) where
  atoms := L.atoms.flatMap fun a => (M a.1).atoms.map fun b => ((a.1,b.1),a.2*b.2)
  positive := by
    intro z hz
    obtain ⟨a,ha,u⟩ := List.mem_flatMap.mp hz
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp u
    exact Rat.mul_pos (L.positive a ha) ((M a.1).positive b hb)
  normal := by
    rw [sum_total,← normal L]
    generalize L.atoms = as
    induction as with
    | nil => rfl
    | cons a as ih =>
      rw [List.flatMap_cons,total_append,mapped,ih,total]
      simp only [total_mul,normal,Rat.mul_one]

theorem bind_mean (L : Law X) (M : X → Law Y) (f : X × Y → Rat) :
    (bind L M).mean f = L.mean fun x => (M x).mean fun y => f (x,y) := by
  simp only [Law.mean,bind,sum_total]
  generalize L.atoms = as
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons,total_append,mapped,ih,total]
    simp only [Rat.mul_assoc,total_mul]

abbrev Aux := Nat → Nat
abbrev Path (X : Type) := X × Aux

def draws (m : Nat → Law Nat) : List Nat → Law Aux
  | [] => point (fun _ => 0)
  | i::is => independent (m i) (draws m is) fun v g j => if j = i then v else g j

theorem draws_mem {m : Nat → Law Nat} {is : List Nat} {g : Aux}
    (hg : Occurs (draws m is) g) (i : Nat) (hi : i ∈ is) : Occurs (m i) (g i) := by
  induction is generalizing g with
  | nil => contradiction
  | cons j js ih =>
    rw [draws,independent_occurs] at hg
    obtain ⟨v,hv,f,hf,rfl⟩ := hg
    by_cases e : i = j
    · simpa [e] using hv
    · simpa [e] using ih hf (List.mem_cons.mp hi |>.resolve_left e)

def agrees (is : List Nat) (g f : Aux) : Rat := if is.map g = is.map f then 1 else 0
def atom (L : Law Nat) (n : Nat) := L.mean fun k => if k = n then 1 else 0

theorem draws_mean (m : Nat → Law Nat) (is : List Nat) (nd : is.Nodup)
    {js : List Nat} (sub : js.Sublist is) (g : Aux) :
    (draws m is).mean (fun f => agrees js f g) = prod js (fun j => atom (m j) (g j)) := by
  induction sub with
  | slnil => simp [draws,agrees,prod]
  | @cons js is i h ih =>
    obtain ⟨ne,u⟩ := List.nodup_cons.mp nd
    have e (v : Nat) (f : Aux) :
        js.map (fun j => if j = i then v else f j) = js.map f :=
      List.map_congr_left (fun j hj => if_neg (fun (eq : j = i) => ne (eq ▸ h.subset hj)))
    rw [draws,independent_mean]
    simp only [agrees,e,Law.constant]
    exact ih u
  | @cons_cons js is i h ih =>
    obtain ⟨ne,u⟩ := List.nodup_cons.mp nd
    have e (v : Nat) (f : Aux) :
        js.map (fun j => if j = i then v else f j) = js.map f :=
      List.map_congr_left (fun j hj => if_neg (fun (eq : j = i) => ne (eq ▸ h.subset hj)))
    have t (v : Nat) (f : Aux) :
        agrees (i::js) (fun j => if j = i then v else f j) g =
          agrees js f g * (if v = g i then 1 else 0) := by
      by_cases p : v = g i <;> simp [agrees,e,p]
    rw [draws,independent_mean,prod,Rat.mul_comm]
    simp only [t]
    have r (v : Nat) : (draws m is).mean (fun f =>
        agrees js f g * (if v = g i then 1 else 0)) =
        (prod js (fun j => atom (m j) (g j))) * (if v = g i then 1 else 0) := by
      rw [← ih u]
      simp only [Law.mean,sum_total,← Rat.mul_assoc,total_right]
    simp only [r,Law.scale,atom]

structure Census (L : Law X) (m : X → Nat → Law Nat) (is : List Nat) where
  xs : List (Path X)
  pos : 0 < xs.length
  support : ∀ z ∈ xs, Occurs L z.1 ∧ ∀ i ∈ is, Occurs (m z.1 i) (z.2 i)
  mean : ∀ f, (empirical xs pos).mean f =
    L.mean fun x => (draws (m x) is).mean (fun g => f (x,g))

theorem census (L : Law X) (m : X → Nat → Law Nat) (is : List Nat) :
    Nonempty (Census L m is) := by
  obtain ⟨xs,h,s,r⟩ := empirical_law (bind L fun x => draws (m x) is)
  refine ⟨xs,h,?_,fun f => (r f).trans (bind_mean ..)⟩
  intro z hz
  obtain ⟨_,hw⟩ := s z hz
  obtain ⟨a,ha,u⟩ := List.mem_flatMap.mp hw
  obtain ⟨b,hb,e⟩ := List.mem_map.mp u
  cases e
  exact ⟨⟨_,ha⟩,draws_mem ⟨_,hb⟩⟩

end EH26.Laws
