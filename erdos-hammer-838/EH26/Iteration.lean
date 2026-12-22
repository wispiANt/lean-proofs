module

public import EH26.GeoConvex
public import EH26.Restore

/-!
Quantitative, fixed-tolerance version of the iteration.
The one-step geometric estimate is a hypothesis. Each active step reduces
the log product by a fixed fraction of d², d the initial binary order.
We use 10*k steps, avoiding a variable stopping scale.
-/

@[expose] public section
namespace EH26.Splice
open EH26.Geo Erdos838.Geometry

/-- A local tradeoff on a single set at a given scale. All logarithms
are rounded down. D may exceed the rounded convex count by at most the
tolerance, in which case keeping the whole set is allowed. -/
def Step (k d : Nat) : Prop :=
  ∀ xs : List Point, Valid xs → d ≤ 2*xs.length.log2 → xs.length.log2 ≤ d →
    (cost xs).log2 ≤ 5*d^2 →
    ∃ ys, ys.Sublist xs ∧
      10*k*k*(xs.length.log2-ys.length.log2) ≤ d ∧
      2*k*(cost ys).log2 ≤ k*(convexCount xs).log2 + k*(cost xs).log2 + d^2

def Local : Prop := ∀ k ≥ 2, ∃ D, ∀ d ≥ D, Step k d

/-- Either meet the required tolerance or keep track of a definite fall. -/
theorem descend {k d : Nat} (step : Step k d) (hk : 2 ≤ k)
    {xs : List Point} (v : Valid xs) (dx : xs.length.log2 = d)
    (bound : (cost xs).log2 ≤ 5*d^2) (i : Nat) (hi : i ≤ 10*k) :
    ∃ ys, ys.Sublist xs ∧ 10*k*k*(d-ys.length.log2) ≤ i*d ∧
      (k*(cost ys).log2 ≤ k*(convexCount xs).log2 + 2*d^2 ∨
       2*k*(cost ys).log2 + i*d^2 < 2*k*(cost xs).log2 ∨ i = 0) := by
  induction i with
  | zero => exact ⟨xs,List.Sublist.refl _,by simp [dx],by simp⟩
  | succ i ih =>
    obtain ⟨ys,sy,loss,alt⟩ := ih (by omega)
    by_cases done : k*(cost ys).log2 ≤ k*(convexCount xs).log2 + 2*d^2
    · exact ⟨ys,sy,by rw [Nat.succ_mul i d]; omega,Or.inl done⟩
    have lyd := log_mono sy.length_le
    have small : d ≤ 2*ys.length.log2 := by
      have w := Nat.mul_le_mul_right d (show i ≤ 10*k by omega)
      rw [Nat.mul_assoc] at loss
      have z := Nat.le_of_mul_le_mul_left (Nat.le_trans loss w) (show 0 < 10*k by omega)
      have b := Nat.mul_le_mul_right (d-ys.length.log2) hk
      omega
    have cy := Nat.le_trans (log_mono (cost_mono v.order sy)) bound
    obtain ⟨zs,sz,c,t⟩ := step ys (v.sub sy) small (by omega) cy
    refine ⟨zs,sz.trans sy,?_,Or.inr (Or.inl ?_)⟩
    · have lzy := log_mono sz.length_le
      rw [show d - zs.length.log2 = (d-ys.length.log2)+(ys.length.log2-zs.length.log2)
        by omega, Nat.mul_add,Nat.succ_mul i d]
      omega
    · have a := Nat.mul_le_mul_left k (log_mono (convex_mono v.order sy))
      have b := Nat.mul_le_mul_left (2*k) (log_mono (cost_mono v.order sy))
      rw [Nat.succ_mul i (d^2)]
      rcases alt with h|h|rfl
      · contradiction
      · grind
      · simp
        grind


theorem square_bits (a : Nat) : (a^2).log2 ≤ 2*a.log2+2 := by
  have u := Nat.le_of_lt (Nat.lt_log2_self (n:=a))
  have m := log_mono (Nat.mul_le_mul u u)
  rw [← Nat.pow_add,Nat.log2_two_pow] at m
  rw [Nat.pow_two]
  omega

theorem initial {n : Nat} (hn : 2 ≤ n) (hd : 9 ≤ n.log2)
    {xs : List Point} (v : Valid xs) (e : convexCount xs = f n) :
    (cost xs).log2 ≤ 5*n.log2^2 := by
  have u := cost_convex v
  rw [e] at u
  have b := Nat.le_trans (log_mono u) (square_bits _)
  have t := Nat.le_trans (log_mono (f_le_g n)) (log_bound n hn)
  have m := Nat.mul_le_mul_right n.log2 hd
  have j := Nat.mul_le_mul hd hd
  rw [← Nat.pow_two] at m j
  omega

theorem discrete {n k : Nat} (hk : 2 ≤ k) (dk : k ≤ n.log2)
    (hn : 2 ≤ n) (hd : 9 ≤ n.log2) (step : Step k n.log2) :
    k*(g n).log2 ≤ k*(f n).log2 + 16*n.log2^2 := by
  obtain ⟨xs,v,sz,e⟩ := (f_spec n).1
  have u := initial hn hd v e
  obtain ⟨ys,sy,w,t⟩ := descend step hk v (congrArg Nat.log2 sz) u (10*k) (Nat.le_refl _)
  rw [Nat.mul_assoc] at w
  have loss := Nat.le_of_mul_le_mul_left w (show 0 < 10*k by omega)
  have p : 0 < ys.length := by
    have := Nat.mul_le_mul_right (n.log2-ys.length.log2) hk
    cases hy : ys.length with
    | zero => rw [hy,show Nat.log2 0 = 0 by decide] at this loss; omega
    | succ => omega
  have r := restore (m:=ys.length) (by rw [← sz]; exact sy.length_le) p hn dk loss
  have b := Nat.mul_le_mul_left k (log_mono (g_le (v.sub sy)))
  have l := Nat.mul_le_mul_left (2*k) u
  rw [e] at t
  rcases t with h|h|h
  · omega
  · grind
  · omega

end EH26.Splice
