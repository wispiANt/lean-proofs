module

public import EH26.Lower85.Rows

/-! Summation over the stages. The extraction gives W j ≤ j/k + η for all proper
suffixes and W (k-1) = S close to 1. Weights that increase with the stage can
only gain from entropy that sits higher than required, so partial summation
bounds the weighted charges below by the uniform case, up to one stage. -/

@[expose] public section
namespace Connect
open Erdos838.Core EH25.Opt EH25.Opt.Log EH26.Extract EH26.Geo.Words.Game

theorem total_succ (f : Nat → Rat) (m : Nat) :
    total (List.range (m+1)) f = total (List.range m) f + f m := by
  rw [List.range_succ,EH25.Geo.total_append]
  simp only [total]
  grind

theorem partial_summation {W G : Nat → Rat} {x e : Rat} {K : Nat} (he : 0 ≤ e)
    (nn : ∀ j, 0 ≤ G j) (mono : ∀ j, G j ≤ G (j+1))
    (small : ∀ j, 1 ≤ j → j < K → W j ≤ (j:Rat)*x + e) :
    ∀ m, m+1 ≤ K → x * total (List.range (m+1)) G + G m * (W (m+1) - ((m+1:Nat):Rat)*x - e) ≤
      total (List.range (m+1)) fun j => G j * inc W j := by
  intro m
  induction m with
  | zero =>
    intro _
    have := Rat.mul_nonneg (nn 0) he
    simp only [total_succ,List.range_zero,total,inc,if_pos]
    simp only [Nat.zero_add,Rat.natCast_ofNat]
    grind
  | succ m ih =>
    intro h
    have a := ih (by omega)
    have b := small (m+1) (by omega) (by omega)
    have c := Rat.mul_le_mul_of_nonneg_right (mono m)
      (show 0 ≤ ((m+1:Nat):Rat)*x + e - W (m+1) by grind)
    rw [total_succ,total_succ (fun j => G j * inc W j)]
    unfold inc at a ⊢
    rw [if_neg (Nat.succ_ne_zero m)]
    rw [show ((m+1+1:Nat):Rat) = ((m+1:Nat):Rat) + 1 by rw [Rat.natCast_add,Rat.natCast_ofNat]]
    grind

section
variable {k : Nat} {z : Rat} {u : Family} {p : Point}

/-- The top suffix is all of S. -/
theorem charge_top (hu : u ∈ Family.all k) (hp : u.menu.Domain p) {n : Nat} (hn : 0 < n) :
    u.menu.d.charge (atom n) p (k-1) = u.menu.d.charge (atom n) p 0 := by
  have eqk : u.k = k := ((Family.all_iff _ _).mp hu).1
  have ch (j : Nat) : u.menu.d.charge (atom n) p j =
      total u.menu.d.entries fun i => p.w i * stat k n j (readRow u.entry p i) := by
    rw [← eqk]; rfl
  rw [ch,ch]
  exact EH26.Compress.total_eq fun i hi => congrArg (p.w i * ·) (EH26.Extract.top (entry_valid hu hp i hi) hn)

theorem unit_mul (hk : 0 < k) : unit k * (k:Rat) = 1 :=
  Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hk))

/-- **Lower bound for the bill of an extracted family**, for any stage weights with
a counting statement. The loss is one top weight. -/
theorem bill_lower {G : Nat → Nat → Rat} {R : Nat} (c : Counts G R) (hk : 8 ≤ k)
    (hR : R ≤ k-1) (nn : ∀ j, 0 ≤ G R j) (mono : ∀ j, G R j ≤ G R (j+1)) (s : Supply k z) :
    ∃ b : Rat, unit k * unit k * (total (List.range (k-1)) (G R) - G R (k-2)) ≤ (R:Rat) * b ∧
      b * discount k ≤ z + 2 * eta k := by
  obtain ⟨u,hu,g,p,hp,m,pm,acc,size,stages,cost⟩ := select hk s
  refine ⟨bill u p,?_,?_⟩
  · have h := family_count c hu g hp hR (by omega)
    have low := h.limit m
      (unit k * unit k * (total (List.range (k-1)) (G R) - G R (k-2)) - (R:Rat) * bill u p) (by
      intro n hn
      have shift := Menu.charge_cauchy (u.regular hu) hp pm hn
      have e0 := Rat.le_of_lt (eta_pos hk)
      have a := partial_summation (W := fun i => u.menu.d.charge (atom n) p i) (G := G R)
        (x := unit k) (e := 2 * eta k) (K := k-1) (by grind) nn mono (by
          intro j h1 h2
          have := stages j h1 (by omega)
          have := (shift j).1
          unfold price at *
          grind) (k-2) (by omega)
      rw [show k-2+1 = k-1 by omega] at a
      rw [charge_top hu hp (by omega)] at a
      have b := (shift 0).2
      have um := unit_mul (k:=k) (by omega)
      have ub := unit_bounds hk
      have nat : ((k-1:Nat):Rat) * unit k = 1 - unit k := by
        have t : ((k-1:Nat):Rat) + 1 = k := by
          have := Rat.natCast_add (k-1) 1
          rw [show k-1+1 = k by omega,Rat.natCast_ofNat] at this
          exact this.symm
        have t := congrArg (fun y : Rat => y * unit k) t
        grind
      have small : 64 * eta k ≤ unit k := by
        have i := Rat.mul_le_mul_of_nonneg_left ub.2 (Rat.le_of_lt ub.1)
        have j := Rat.mul_le_mul_of_nonneg_left i (Rat.le_of_lt ub.1)
        unfold eta
        grind
      have tail : -unit k ≤
          u.menu.d.charge (atom n) p 0 - ((k-1:Nat):Rat)*unit k - 2*eta k := by
        have q := congrArg (fun y : Rat => y * unit k)
          (Rat.div_mul_cancel (a:=3) (b:=2) (by decide))
        rw [nat]
        unfold target at size
        grind
      have t := Rat.mul_le_mul_of_nonneg_left tail (nn (k-2))
      have final := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans
        (Rat.add_le_add_left.mpr t) a) (Rat.le_of_lt ub.1)
      grind)
    grind
  · have e : min z (1/2) ≤ z := by
      change (if z ≤ 1/2 then z else 1/2) ≤ z
      split <;> grind
    grind
end

end Connect
