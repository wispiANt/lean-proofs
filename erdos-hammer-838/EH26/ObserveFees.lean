module

public import EH26.ObserveControl
public import EH26.ObserveCost

/-! Dyadic expected fees on the posterior supplement channel. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}

open Potential

def fee (S : Stage P) := S.law.mean fun a => value (S.extra a)

theorem charge_as_cost (S : Stage P) :
    fee S = total S.C.options (fun a => S.C.base a * cost (S.C.mass a)) := by
  rw [fee,Stage.law,mean_image]
  have h : S.C.publicLaw.mean (fun x => value (S.extra (S.name x))) =
      S.C.publicLaw.mean (fun x => value (S.C.mass x)) := by
    apply congr_mean
    intro a ha
    rw [Stage.extra,S.decode ha]
  rw [h,Channel.publicLaw,mean_law]
  simp only [cost,Rat.mul_assoc]

theorem tail_zero {x : Rat} (h : 0 ≤ x) (u : x ≤ 1) (n : Nat) :
    cost x ≤ n*x+(1/2:Rat)^n := by
  by_cases e : x = 0
  · rw [e,cost,Rat.zero_mul,Rat.mul_zero,Rat.zero_add]
    exact Rat.pow_nonneg (by decide +kernel)
  exact tail (by grind) u n

theorem free_zero {x : Rat} (h : 0 ≤ x) (u : x ≤ 1) : cost x ≤ 2*(1-x) := by
  by_cases e : x = 0
  · rw [e,cost,Rat.zero_mul]; grind
  exact free (by grind) u

theorem fee_bound (S : Stage P) (n : Nat) :
    fee S ≤ n + total S.C.options S.C.base * (1/2:Rat)^n := by
  have e := total_le S.C.options (fun a => S.C.base a * cost (S.C.mass a))
    (fun a => n*(S.C.base a*S.C.mass a) + S.C.base a*(1/2:Rat)^n) (by
      intro a ha
      have u : S.C.mass a ≤ 1 := S.C.thin a ha
      have := Rat.mul_le_mul_of_nonneg_left (tail_zero (S.C.mass_nn a) u n)
        (S.C.nonneg _ ha)
      grind)
  rw [total_add,total_mul,S.C.sum,Rat.mul_one,total_right] at e
  rw [charge_as_cost]
  exact e

theorem alphabet (P : Posterior F) (f : Point → X) (l : List X)
    (all : ∀ x ∈ P.xs, f x ∈ l) (n : Nat) (size : l.length ≤ 2^n) :
    fee (Stage.plain P f) ≤ (n:Rat)+1 := by
  let C := ask P f
  have le : C.options.length ≤ l.length := by
    obtain ⟨s,nd,_⟩ := (Cutting.dedup (P.xs.map f)).choose_spec
    apply Geo.cover nd
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (s.subset hy)
    exact all _ hx
  have u := Rat.natCast_le_natCast.mpr (Nat.le_trans le size)
  rw [Rat.natCast_pow,Rat.natCast_ofNat] at u
  have q := Rat.mul_le_mul_of_nonneg_right u (Rat.pow_nonneg (n:=n)
    (show (0:Rat) ≤ 1/2 by decide +kernel))
  rw [← pow_mul,show (2:Rat)*(1/2)=1 by decide +kernel,one_pow] at q
  apply Rat.le_trans (fee_bound _ n)
  change (n:Rat) + total C.options (fun _ => 1) * (1/2:Rat)^n ≤ _
  rw [total_const,Rat.mul_one]
  grind

theorem no_fee (P : Posterior F) (f : Point → X) (g : ∀ x ∈ P.xs, ∀ y ∈ P.xs, f x = f y) :
    fee (Stage.plain P f) = 0 := by
  rw [fee,← ((Stage.plain P f).law).constant 0]
  apply congr_mean
  intro i hi
  obtain ⟨a,m,rfl⟩ := (in_image ..).mp hi
  rw [Stage.extra,Stage.decode _ m]
  change value ((ask P f).mass a) = 0
  obtain ⟨x,hx,e⟩ := List.mem_map.mp
    ((Cutting.dedup (P.xs.map f)).choose_spec.1.subset ((Channel.valid _ m).1))
  have eq : (ask P f).mass a = total P.xs P.μ := by
    apply total_eq
    intro y hy
    erw [Channel.rate,if_pos (show (ask P f).sees y a from (g y hy x hx).trans e)]
    have b := Rat.div_mul_cancel (a:=P.μ y) (show (1:Rat) ≠ 0 by decide)
    rw [Rat.mul_one] at b
    exact b
  rw [eq,P.normal,short (by decide) Rat.le_refl (by grind)]
  grind

end EH26.Observe
