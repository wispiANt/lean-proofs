module

public import EH25.OptObjective

/-! Strict rational tests on an exact code transfer to all sufficiently
fine evaluations. A truly zero S needs a separate argument because of the
implication at S = 0 in the older Plan interface. -/

@[expose] public section
namespace EH25.Opt.Log.Bit

def Lower (a : Bit) (z : Rat) :=
  ∃ p q : Nat, 0 < p ∧ z*(p:Rat)*a.d < q ∧ a.p^p ≤ (1/2:Rat)^q

def Upper (a : Bit) (z : Rat) :=
  ∃ p q : Nat, 0 < p ∧ (q:Rat) < z*(p:Rat)*a.d ∧ (1/2:Rat)^q ≤ a.p^p

variable {a : Bit} {f : Seq} {z : Rat}

private theorem strict {u v : Seq} (a : Below u v) (d : Rat) (hd : 0 < d) :
    ∃ N : Nat, 0 < N ∧ ∀ n ≥ N, u n - v n < d*norm n := by
  have hp : 0 < d/4 := (Rat.lt_div_iff (by decide)).mpr (by grind)
  obtain ⟨N,hN⟩ := a.eventual hp
  refine ⟨N+1,by omega,fun n hn => ?_⟩
  have e := Rat.mul_le_mul_of_nonneg_right (norm_twice n (by omega)) (Rat.le_of_lt hd)
  have u := hN n (by omega)
  have := Rat.div_mul_cancel (a:=d) (b:=4) (by decide)
  grind

theorem Match.lower (h : a.Match f) (l : a.Lower z) :
    ∃ N : Nat, 0 < N ∧ ∀ n ≥ N, z < f n := by
  obtain ⟨p,q,hp,e,t⟩ := l
  have c := (power_order h.pos h.unit (by decide +kernel) (by decide +kernel) t).trans
    (h.same.1.scale Rat.natCast_nonneg)
  obtain ⟨N,hN,u⟩ := strict c ((q:Rat) - z*p*a.d) ((Rat.lt_iff_sub_pos ..).mp e)
  refine ⟨N,hN,fun n hn => ?_⟩
  have v := u n hn
  change (q:Rat)*norm n - p*(a.d*f n*norm n) < _ at v
  apply Rat.lt_of_mul_lt_mul_right _
    (Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos (Rat.natCast_pos.mpr hp) (Rat.natCast_pos.mpr h.den))
      (norm_pos n (by omega))))
  grind

theorem Match.upper (h : a.Match f) (l : a.Upper z) :
    ∃ N : Nat, 0 < N ∧ ∀ n ≥ N, f n < z := by
  obtain ⟨p,q,hp,e,t⟩ := l
  have c := (h.same.2.scale Rat.natCast_nonneg).trans
    (power_order (by decide +kernel) (by decide +kernel) h.pos h.unit t)
  obtain ⟨N,hN,u⟩ := strict c (z*p*a.d - q) ((Rat.lt_iff_sub_pos ..).mp e)
  refine ⟨N,hN,fun n hn => ?_⟩
  have v := u n hn
  change (p:Rat)*(a.d*f n*norm n) - q*norm n < _ at v
  apply Rat.lt_of_mul_lt_mul_right _
    (Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos (Rat.natCast_pos.mpr hp) (Rat.natCast_pos.mpr h.den))
      (norm_pos n (by omega))))
  grind

theorem Match.degenerate (h : a.Match f) (e : a.p = 1) (n : Nat) (hn : 0 < n)
    (monotone : ∀ m ≥ n, f n*norm n ≤ f m*norm m) : f n ≤ 0 := by
  have b := h.same.2
  rw [e,series_one] at b
  have t := b.limit n ((a.d:Rat)*f n*norm n) (by
    intro m hm
    have := Rat.mul_le_mul_of_nonneg_left (monotone m hm) (Rat.natCast_nonneg (a:=a.d))
    grind)
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos (Rat.natCast_pos.mpr h.den) (norm_pos n hn))
  grind

end EH25.Opt.Log.Bit

namespace EH25.Opt.Menu
open Erdos838.Core

variable {u : Menu} {p : Point} {B : Rat}

private theorem total_factor {α : Type} (is : List α) (f : α → Rat) (z : Rat) :
    total is f*z = total is (fun i => f i*z) := by
  induction is with
  | nil => rw [total,total,Rat.zero_mul]
  | cons i is ih => rw [total,total, Rat.add_mul,ih]

theorem rawS_mono (hp : u.Domain p) {n m : Nat} (hn : 0 < n) (hm : n ≤ m) :
    (u.d.sample (atom n) p).S * norm n ≤ (u.d.sample (atom m) p).S * norm m := by
  unfold Design.sample Design.charge weighted
  dsimp only
  rw [total_factor,total_factor]
  apply total_le
  intro i hi
  rw [Rat.mul_assoc, Rat.mul_assoc (p.w i) (u.d.suffixH (atom m) p 0 i)]
  apply Rat.mul_le_mul_of_nonneg_left _ (hp.1.1 i hi)
  have e : ∀ x : Rat, x - 0 = x := by intro x; grind
  simp only [Design.suffixH,Design.priorH,if_true,e,Design.finalH,partitionH,entropy]
  rw [total_factor,total_factor]
  apply total_le
  intro a _
  rw [atom_mul n hn,atom_mul m (by omega)]
  obtain ⟨hx,ht⟩ := (u.admissible hp).2.2 i hi
  have h := merge_range _ id _ (pad_nonneg _ _ hx ht) (by rw [pad_total]; exact Rat.le_refl) a
  exact (Rat.le_iff_sub_nonneg ..).mpr (tail _ h.1 h.2 hm).1

theorem degenerate (h : u.Regular B) (hp : u.Domain p) (e : (u.exactS p).p = 1)
    (n : Nat) (hn : 0 < n) : (u.d.sample (atom n) p).S ≤ 0 :=
  (exact_match h hp).1.degenerate e n hn (fun _ hm => rawS_mono hp hn hm)

end EH25.Opt.Menu
