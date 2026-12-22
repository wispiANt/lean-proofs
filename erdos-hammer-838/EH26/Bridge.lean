module

public import EH26.Eligible

/-! Isolate just the two-chain geometric bridge count.
The incoming sets have small simultaneous gaps, proved by common. -/

@[expose] public section
namespace EH26.Splice
open Erdos838.Geometry EH26.Geo

def first (xs : List Point) := xs.headD ⟨0,0⟩
def last (xs : List Point) := first xs.reverse

theorem first_rule : EndRule first := by
  intro xs h
  cases xs <;> simp_all [first]

theorem last_rule : EndRule last := by
  intro xs h
  simpa [last] using first_rule xs.reverse (by simpa using h)

/-- Remaining local geometric inequality. For one pair of roots we
need only a bound on the product of four rooted counts. -/
def Bridge : Prop :=
  ∀ xs : List Point, Valid xs → ∀ a b : List Point, (a++b).Sublist xs →
    ∀ s ≥ 1, ClosePairs (heights xs .cup) (heights xs .cap) s (a++b) →
    ∀ p ∈ a, ∀ q ∈ b, bill a first p + bill b last q ≤
      (convexCount xs).log2 + (cost xs).log2 + 2*s + 8

theorem profile_loss {d k x y : Nat} (hk : 2 ≤ k) (hd : 1 ≤ d)
    (h : x ≤ ((5*d^2+1)^(40*k)*(5*d^2+1)^(40*k))*y) :
    x.log2 ≤ y.log2+1000*k*(d.log2+1) := by
  have b := Nat.le_trans (log_mono h) (log_product _ _)
  have t : 1 ≤ d^2 := Nat.pow_pos hd
  have u := log_mono (show 5*d^2+1 ≤ 6*d^2 by omega)
  have v := log_product 6 (d^2)
  rw [show Nat.log2 6 = 2 by decide] at v
  have j := square_bits d
  have l := Nat.le_of_lt (Nat.lt_log2_self (n:=5*d^2+1))
  have r := Nat.pow_le_pow_left l (40*k)
  have m := log_mono (Nat.mul_le_mul r r)
  conv at m => rhs; rw [← Nat.pow_mul,← Nat.pow_add,Nat.log2_two_pow]
  have w := Nat.mul_le_mul_right k
    (show (5*d^2+1).log2 + 1 ≤ 2*d.log2+8 by omega)
  have g := Nat.zero_le (d.log2*k)
  grind

theorem split_by_gap (b : Bridge) {k d : Nat} (hk : 2 ≤ k) (hd : 40*k ≤ d)
    (short : 2000*k*(d.log2+1) ≤ d/2 - 2)
    (xs : List Point) (v : Valid xs) (h : d ≤ 2*xs.length.log2)
    (_ : xs.length.log2 ≤ d) (c : (cost xs).log2 ≤ 5*d^2) : Split k d xs := by
  let s := d^2/(8*k)+1
  have w : 5*d^2 < 40*k*s := by
    have u := Nat.lt_mul_div_succ (d^2) (show 0 < 8*k by omega)
    unfold s
    grind
  have p : 0 < xs.length := by
    cases a : xs.length with
    | zero => rw [a,show Nat.log2 0 = 0 by decide] at h; omega
    | succ => omega
  have z (dir : Dir) : Bounded (heights xs dir) (5*d^2) :=
    fun a t => Nat.le_trans (heights_le v p _ a t) c
  obtain ⟨ys,e,l,g⟩ := common (heights_mono v .cup) (heights_mono v .cap)
    (z .cup) (z .cap) (Nat.succ_pos _) w xs p
    (fun _ hu _ hv uv => ⟨rise v hu hv uv .cup,rise v hu hv uv .cap⟩)
  have loss := profile_loss hk (show 1 ≤ d by omega) l
  have q : 2 ≤ ys.length.log2 := by
    have m := Nat.mul_le_mul_right (d.log2+1) (show 1000*k ≤ 2000*k by omega)
    omega
  have two : 2 ≤ ys.length := by
    have := Nat.log2_self_le (n:=ys.length) (by
      intro eq; rw [eq,show Nat.log2 0 = 0 by decide] at q; omega)
    have := Nat.pow_le_pow_right (n:=2) (by decide) q
    omega
  have side (zs : List Point) (sub : zs.Sublist ys) (big : ys.length ≤ 3*zs.length) :
      Side xs k d zs := by
    have a := Nat.le_trans (log_mono big) (log_product _ _)
    rw [show Nat.log2 3 = 1 by decide] at a
    have t := Nat.mul_le_mul_left k (show 1 ≤ d.log2+1 by omega)
    refine ⟨sub.trans e,by omega,?_⟩
    grind
  let i := ys.length/2
  have a : Side xs k d (ys.take i) :=
    side _ (List.take_sublist ..) (by rw [List.length_take]; unfold i; omega)
  have r : Side xs k d (ys.drop i) :=
    side _ (List.drop_sublist ..) (by rw [List.length_drop]; unfold i; omega)
  have ub : 2*s+8 ≤ d^2/(2*k) := by
    have m := Nat.mul_div_le (d^2) (8*k)
    have t := Nat.mul_le_mul_left d hd
    have u := Nat.mul_le_mul_left k (show 1 ≤ d by omega)
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*k)).mpr
    unfold s
    grind
  refine ⟨_,_,_,_,a,r,first_rule,last_rule,?_⟩
  intro p hp q hq
  have t := b xs v (ys.take i) (ys.drop i) (by simpa) s (Nat.succ_pos _)
    (by simpa using g) p hp q hq
  omega

theorem local_of_bridge (b : Bridge) : Local := by
  intro k hk
  let C := 10*k*k*(2000*k+9)
  refine ⟨2^(2*C+5) + 40*k,fun d hd => ?_⟩
  have small := slow C d (by omega)
  have lower : 40*k ≤ d := Nat.le_trans (Nat.le_add_left _ _) hd
  refine of_split (d:=d) hk (by omega) small (split_by_gap (d:=d) b hk (by omega) ?_)
  have t : 4000*k+4 ≤ C := by
    have h := Nat.mul_le_mul_left k hk
    have j := Nat.mul_le_mul_left (k*k) hk
    unfold C
    grind
  have u := Nat.mul_le_mul_right (d.log2+1) t
  grind

end EH26.Splice
