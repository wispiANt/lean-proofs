module

public import EH26.GeoDouble

/-! Existence, monotonicity, geometric recurrence, and explicit finite estimates. -/

@[expose] public section
namespace EH26.Geo
open Erdos838.Geometry

theorem least {P : Nat → Prop} (e : ∃ k, P k) : ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  obtain ⟨k,h⟩ := e
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases b : ∃ j, j < k ∧ P j
    · obtain ⟨j,hj,p⟩ := b
      exact ih j hj p
    exact ⟨k,h,fun j p => Nat.le_of_not_gt fun lt => b ⟨j,lt,p⟩⟩

theorem single (p : Point) : Valid [p] := by
  constructor <;> simp [Ordered]

theorem valid_size (n : Nat) : ∃ xs, Valid xs ∧ xs.length = n := by
  induction n with
  | zero => exact ⟨[],⟨by simp [Ordered],by simp⟩,rfl⟩
  | succ n ih =>
    obtain ⟨xs,h,e⟩ := ih
    obtain ⟨ys,h',e',_⟩ := join h (single ⟨0,0⟩)
    exact ⟨ys,h',by simp [e',e]⟩

theorem g_spec (n : Nat) : Realized n (g n) ∧ ∀ j, Realized n j → g n ≤ j := by
  obtain ⟨xs,h,e⟩ := valid_size n
  have m := least (P:=Realized n) ⟨_,xs,h,e,rfl⟩
  rw [g,dif_pos m]
  exact m.choose_spec

theorem g_le {xs : List Point} (h : Valid xs) : g xs.length ≤ cost xs :=
  (g_spec _).2 _ ⟨xs,h,rfl,rfl⟩

theorem g_lower (n : Nat) : n^2 ≤ g n := by
  obtain ⟨xs,h,e,c⟩ := (g_spec n).1
  rw [← c,← e]
  exact cost_lower h.order

theorem g_pos {n : Nat} (hn : 0 < n) : 0 < g n :=
  Nat.lt_of_lt_of_le (Nat.pow_pos hn) (g_lower n)

theorem g_mono {m n : Nat} (h : m ≤ n) : g m ≤ g n := by
  obtain ⟨xs,v,e,c⟩ := (g_spec n).1
  have s := List.take_sublist m xs
  have t := Nat.le_trans (g_le (v.sub s)) (cost_mono v.order s)
  rwa [List.length_take,e,Nat.min_eq_left h,c] at t

theorem g_double (n : Nat) : g (n * 2) ≤ g n * (n + 2)^2 := by
  obtain ⟨xs,v,e,c⟩ := (g_spec n).1
  obtain ⟨zs,h,a,b⟩ := double v
  have t := Nat.le_trans (g_le h) b
  rwa [a,e,c] at t

theorem g_one : g 1 = 1 := by
  have t := g_le (single ⟨0,0⟩)
  simp only [List.length_cons,List.length_nil,cost,count_single,Nat.one_mul] at t
  change g 1 ≤ 1 at t
  have := g_pos (n:=1) (by decide)
  omega

theorem g_power (d : Nat) : g (2^d) ≤ 2^(d^2 + 3*d) := by
  induction d with
  | zero => simp [g_one]
  | succ d ih =>
    have hp : 0 < 2^d := Nat.pow_pos (by decide)
    have w : 2^d + 2 ≤ 2^(d+2) := by rw [Nat.pow_add]; omega
    have v := Nat.mul_le_mul ih (Nat.mul_le_mul w w)
    rw [← Nat.pow_two,← Nat.pow_two,← Nat.pow_mul,← Nat.pow_add] at v
    have eq : d^2 + 3*d + (d+2)*2 = (d+1)^2 + 3*(d+1) := by grind
    rw [eq] at v
    rw [Nat.pow_succ]
    exact Nat.le_trans (g_double _) v

theorem log_mono {m n : Nat} (h : m ≤ n) : m.log2 ≤ n.log2 := by
  by_cases hm : m = 0
  · subst m; exact Nat.zero_le _
  exact Nat.le_of_lt_succ ((Nat.log2_lt hm).mpr (Nat.lt_of_le_of_lt h Nat.lt_log2_self))

theorem log_power (d : Nat) : (g (2^d)).log2 ≤ d^2 + 3*d := by
  simpa only [Nat.log2_two_pow] using log_mono (g_power d)

theorem log_bound (n : Nat) (hn : 2 ≤ n) : (g n).log2 ≤ n.log2^2 + 9*n.log2 := by
  have l : 1 ≤ n.log2 := log_mono (m:=2) hn
  have t := Nat.le_trans (log_mono (g_mono (Nat.le_of_lt (Nat.lt_log2_self (n:=n)))))
    (log_power _)
  have ee : (n.log2 + 1)^2 = n.log2^2 + 2*n.log2 + 1 := by grind
  omega

end EH26.Geo
