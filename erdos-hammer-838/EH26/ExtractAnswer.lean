module

public import EH26.ExtractSelect
public import EH26.GeoPositive

/-! Suffix bounds give a pointwise majorant on all
charged edges. The uniform tail estimate converts the resulting finite
inequalities to strict power cuts for the exact objective. -/

@[expose] public section
namespace EH26.Extract
open Erdos838.Core EH25.Opt Geo.Words.Game

private theorem runs {V W : Nat → Rat} {b : Rat} (hb : 0 ≤ b) (es : List (List Nat))
    (le : ∀ e ∈ es, ∀ j ∈ e, V j ≤ b * W j) :
    longest V es ≤ b * longest W es := by
  induction es with
  | nil => simp [longest]
  | cons e es ih =>
    have a := total_le e V (fun j => b * W j) (le e (by simp))
    rw [total_mul] at a
    have c := ih (fun t ht => le t (by simp [ht]))
    have mx (x y : Rat) : max x y = if x ≤ y then y else x := rfl
    have f (x y : Rat) : b*x ≤ b*max x y ∧ b*y ≤ b*max x y := by
      rw [mx]; split
      · next h => exact ⟨Rat.mul_le_mul_of_nonneg_left h hb,Rat.le_refl⟩
      · next h => exact ⟨Rat.le_refl,Rat.mul_le_mul_of_nonneg_left (by grind) hb⟩
    have := f (total e W) (longest W es)
    rw [longest,longest,mx (total e V)]
    split <;> grind

theorem cost {k : Nat} {u : Family} (hu : u ∈ Family.all k) (hk : 8 ≤ k)
    {p : Point} (hp : u.menu.Domain p) (m : Nat)
    (charges : ∀ j, 1 ≤ j → j < k → u.menu.d.charge (atom m) p j ≤ price k j + 2*eta k) :
    (u.menu.d.sample (atom m) p).N ≤ amp k * bill u p := by
  obtain ⟨rfl,sub,_⟩ := (Family.all_iff _ _).mp hu
  unfold bill weighted
  rw [← total_mul]
  apply total_le
  intro i hi
  let a := u.entry i
  have legal : a.Legal u.k (cap u.k) := ((Code.codes_iff ..).mp
    (sub.subset (u.entry_mem i (List.mem_range.mp hi)))).1
  let V := u.menu.d.charge (atom m) p
  have both (s : Bool) : longest V (a.runs s) ≤ amp u.k * longest (price u.k) (a.runs s) := by
    apply runs (slack hk).2.2.2
    intro e he j hj
    obtain ⟨l,r⟩ := a.charged_stages legal s e he j hj
    exact Rat.le_trans (charges j l r) (price_bound hk l)
  change p.w i * a.chains.cost V ≤ amp u.k * (p.w i * a.chains.cost (price u.k))
  rw [← Rat.mul_assoc,Rat.mul_comm (amp u.k), Rat.mul_assoc]
  apply Rat.mul_le_mul_of_nonneg_left _ (hp.1.1 i hi)
  have a1 := both true
  have a2 := both false
  unfold Chains.cost Code.chains
  dsimp only
  grind

theorem bill_nonneg {u : Family} {p : Point} (hp : u.menu.Domain p) :
    0 ≤ bill u p := by
  have h := total_le u.menu.d.entries (fun _ => 0)
    (fun i => p.w i * (u.entry i).chains.cost (price u.k))
    (fun i hi => Rat.mul_nonneg (hp.1.1 i hi) (tariff_nonneg u.k (readRow u.entry p i)))
  rw [total_const,Rat.mul_zero] at h
  exact h

theorem answer {k : Nat} {z : Rat} (hk : 8 ≤ k) (hz : 0 ≤ z) (s : Supply k z) :
    ∃ u ∈ Family.all k, Marked u ∧ ∃ p, u.menu.Domain p ∧
      (u.menu.exactS p).Lower (testS k) ∧
      (u.menu.exactN p).Upper ((z + 4/(k:Rat))*(testS k)^2) := by
  obtain ⟨u,hu,g,p,hp,m,pm,acc,size,stages,c⟩ := select hk s
  obtain ⟨a,b⟩ := Menu.exact_match (u.regular hu) hp
  have shift := fun n (hn : m ≤ n) => Menu.charge_cauchy (u.regular hu) hp pm hn
  refine ⟨u,hu,g,p,hp,(a.lower_iff _).mpr ?_,(b.upper_iff _).mpr ?_⟩
  · refine ⟨_,(slack hk).2.1,m,?_⟩
    intro n hn
    change target k - 2*eta k ≤ u.menu.d.charge (atom n) p 0
    have := (shift n hn 0).2
    grind
  · refine ⟨_,strict_loss hk hz (bill_nonneg hp) c,m,?_⟩
    intro n hn
    apply cost hu hk hp
    intro j hj lt
    have := (shift n hn j).1
    have := stages j hj lt
    grind

def Supplies := ∀ k, 8 ≤ k → ∀ z, Geo.tests.aboveInf z → Supply k z

end EH26.Extract
