module

public import OrdinaryDiversity.Density
public import OrdinaryDiversity.Machine
public import OrdinaryDiversity.Leaf

@[expose] public section

open Finset
namespace FranklWang.Replay
variable {n t x : ℕ} {F : Family n}

theorem cutoff_encl (hk : 4 ≤ t) (hn : 2*t < n) :
    Encl (cutoff n t) (delThreshold n t) := by
  unfold cutoff delThreshold
  convert Encl.ofFrac _ _ using 1
  unfold f4 f3 f2
  rw [Nat.cast_mul,Nat.cast_sub (by omega : 7 ≤ 4*n-3*t),
      Nat.cast_sub (by omega : 3*t ≤ 4*n)]
  simp only [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_sub (by omega : 2 ≤ t),
    Nat.cast_sub (by omega : 1 ≤ n-1),Nat.cast_sub (by omega : 2 ≤ n-1),
    Nat.cast_sub (by omega : 3 ≤ n-1),Nat.cast_sub (by omega : 1 ≤ n),
    Nat.cast_one,Nat.cast_ofNat]
  ring

theorem threshold_encl (hk : 4 ≤ t) (hn : 2*t < n) :
    Encl (threshold n t) (secThreshold n t) := by
  unfold threshold secThreshold
  convert Encl.ofFrac _ _ using 1
  unfold f3 f2
  rw [Nat.cast_mul,Nat.cast_sub (by omega : 6 ≤ 3*n-2*t),
      Nat.cast_sub (by omega : 2*t ≤ 3*n)]
  simp only [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_sub (by omega : 1 ≤ t-1),
    Nat.cast_sub (by omega : 1 ≤ n-2),Nat.cast_sub (by omega : 2 ≤ n-2),
    Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_one,Nat.cast_ofNat]
  ring

theorem deletion_limit (hk : 4 ≤ t) (hn : 2*t < n)
    (hu : uniform F t) (hf : intersecting F) (hl : large F t)
    (hfk : CommonPoint n t) (hno : ¬∃ T, #T = 3 ∧ upper F T)
    (hm : ∀ i, normTick x ≤ delDen F t i)
    (hd : lt (cutoff n t) (dot x) = true) :
    lt (threshold n t) (dot x) = false := by
  have g := del_threshold_limit hk hn hu hf hl hfk hno
    ((cutoff_encl hk hn).strict (Encl.ofDot x) hd) hm
  by_contra! h
  exact (not_lt_of_ge g) ((threshold_encl hk hn).strict (Encl.ofDot x) (by simpa using h))

theorem deletion_encl (hk : 4 ≤ t) (hn : 2*t < n) (x : ℕ) :
    Encl ((threshold n t - dot x)*frac (n-1) (n-1-t))
      ((secThreshold n t - normTick x)/(1-(t:ℝ)/(n-1))) := by
  have h : (t:ℝ) < n-1 := by
    rw [lt_sub_iff_add_lt]; exact_mod_cast (show t+1 < n by omega)
  have p := (Nat.cast_nonneg _).trans_lt h
  have q := sub_pos.mpr h
  convert ((threshold_encl hk hn).sub (Encl.ofDot x)).mul (Encl.ofFrac (n-1) (n-1-t)) using 1
  rw [Nat.cast_sub (by omega : t ≤ n-1),Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,
    show 1-(t:ℝ)/(n-1) = ((n:ℝ)-1-t)/(n-1) by rw [sub_div,div_self p.ne']]
  field_simp
