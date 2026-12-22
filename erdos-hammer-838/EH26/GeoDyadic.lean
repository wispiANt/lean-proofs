module

public import EH26.GeoCap

/-! The same cut predicates result if we restrict to powers of two.
The proof only needs the finite doubling bound, not convergence. -/

@[expose] public section
namespace EH26.Geo

theorem power_growth (d : Nat) : d < 2^d := by
  induction d with
  | zero => decide
  | succ d ih => rw [Nat.pow_succ]; omega

theorem dyadic_log (n : Nat) (hn : 2 ≤ n) :
    (g (2^n.log2)).log2 ≤ (g n).log2 ∧
    (g n).log2 ≤ (g (2^n.log2)).log2 + 7*n.log2 := by
  let d := n.log2
  have hd : 1 ≤ d := log_large (d:=1) hn
  have lo := Nat.log2_self_le (n:=n) (by omega)
  have hi : n ≤ 2^d * 2 := Nat.le_of_lt (by
    rw [← Nat.pow_succ]
    exact Nat.lt_log2_self)
  have w := Nat.le_trans (g_mono hi) (g_double _)
  have p := Nat.pow_pos (n:=d) (show 0 < 2 by decide)
  have a : 2^d + 2 ≤ 2^(d+2) := by rw [Nat.pow_add]; omega
  rw [Nat.pow_two] at w
  have b := Nat.le_trans w (Nat.mul_le_mul_left _ (Nat.mul_le_mul a a))
  have c := Nat.mul_le_mul_right (2^(d+2) * 2^(d+2))
    (Nat.le_of_lt (Nat.lt_log2_self (n:=g (2^d))))
  have u := Nat.le_trans b c
  rw [← Nat.pow_add,← Nat.pow_add] at u
  have v := log_mono u
  rw [Nat.log2_two_pow] at v
  refine ⟨log_mono (g_mono lo),?_⟩
  change (g n).log2 ≤ (g (2^d)).log2 + 7*d
  omega

theorem dyadic_scale {e : Rat} (he : 0 < e) :
    ∃ N : Nat, ∀ n ≥ N, scale (2^n.log2) ≤ scale n ∧ scale n ≤ scale (2^n.log2) + e := by
  obtain ⟨N,hN,h⟩ := slack (C:=7) he
  refine ⟨N,?_⟩
  intro n hn
  have hn' := Nat.le_trans hN hn
  have p := Rat.pow_pos (n:=2) (log_pos hn')
  obtain ⟨a,b⟩ := dyadic_log n hn'
  have u := Rat.natCast_le_natCast.mpr a
  have v := Rat.natCast_le_natCast.mpr b
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at v
  specialize h n hn
  simp only [scale,Nat.log2_two_pow]
  constructor
  · apply div_upper p
    rwa [Rat.div_mul_cancel (Rat.ne_of_gt p)]
  · apply div_upper p
    rw [Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt p)]
    grind

theorem dyadic_below (z : Rat) : tests.belowSup z ↔ dyadic.belowSup z := by
  constructor
  · rintro ⟨w,zw,h⟩
    have e : (w-z)/2 * 2 = w-z := Rat.div_mul_cancel (by decide)
    obtain ⟨N,hN⟩ := dyadic_scale (e:=(w-z)/2) (by grind)
    refine ⟨w-(w-z)/2,by grind,?_⟩
    intro D
    obtain ⟨n,hn,b⟩ := h (2^D + N)
    have u := (hN n (Nat.le_trans (Nat.le_add_left _ _) hn)).2
    exact ⟨n.log2,log_large (by omega),by clear hN; grind⟩
  · rintro ⟨w,zw,h⟩
    refine ⟨w,zw,?_⟩
    intro N
    obtain ⟨d,hd,a⟩ := h N
    exact ⟨2^d,Nat.le_trans hd (Nat.le_of_lt (power_growth d)),a⟩

theorem dyadic_above (z : Rat) : tests.aboveInf z ↔ dyadic.aboveInf z := by
  constructor
  · rintro ⟨w,wz,h⟩
    obtain ⟨N,hN⟩ := dyadic_scale (e:=1) (by decide)
    refine ⟨w,wz,?_⟩
    intro D
    obtain ⟨n,hn,b⟩ := h (2^D + N)
    exact ⟨n.log2,log_large (by omega),Rat.le_trans (hN n (Nat.le_trans (Nat.le_add_left _ _) hn)).1 b⟩
  · rintro ⟨w,wz,h⟩
    refine ⟨w,wz,?_⟩
    intro N
    obtain ⟨d,hd,a⟩ := h N
    exact ⟨2^d,Nat.le_trans hd (Nat.le_of_lt (power_growth d)),a⟩

end EH26.Geo
