module
public import CrossMany.Crossing
@[expose] public section
noncomputable section
open EF Finset Unequal EMC
namespace CrossMany
namespace Suffix
variable {m a k d L : ℕ} {X : PointSet m} {E : Family m}
local notation "K" => (L:ℝ)
def failure (m d : ℕ) := 1-(d:ℝ)/m
def slope (L m d : ℕ) := (1+1/(L:ℝ)^2)*failure m d
def level (L m d k : ℕ) := ⌈(1-slope L m d)*k⌉₊

structure Params (L m a d : ℕ) (E : Family m) : Prop where
  big : 3200 ≤ (L:ℝ)
  dim : (L:ℝ)^8 ≤ m
  size : d < m
  gap : (a:ℝ)+m/(L:ℝ) ≤ d
  right : Right E
  down : Downward E
  small : delta E a d ≤ 1/(L:ℝ)^10

structure Last (L d a : ℕ) (X : PointSet m) (k : ℕ) : Prop where
  pos : 0 < k
  lt : k < m
  tail : late a k (slope L m d) X
  eq : (X ∩ suffix m k).card + (a+1) = level L m d k+X.card

namespace Params
variable (h : Params L m a d E)
include h
local notation "ω₀" => failure m d
local notation "c" => slope L m d
local notation "z" => level L m d k
local notation "D" => delta E a d

theorem kp : 0 < K := by linarith [h.big]
theorem mp : 0 < (m:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt h.size
theorem op : 0 < ω₀ := sub_pos.mpr ((div_lt_one h.mp).mpr (by exact_mod_cast h.size))
set_option linter.unusedSectionVars false in
theorem ou : ω₀ ≤ 1 := sub_le_self _ (by positivity)
set_option linter.unusedSectionVars false in
theorem dn : 0 ≤ D := by
  unfold delta ThreeWise.bin; positivity
theorem tiny : (K^2+1)*D*(2*K) < 1 := by
  have k0 := h.kp
  have k1 : 1 ≤ K := by linarith [h.big]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.small (by positivity : 0 ≤ K^2+1)) (by positivity))
  rw [mul_one_div, div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith only [pow_le_pow_right₀ k1 (by decide : 4 ≤ 10),
    pow_le_pow_right₀ k1 (by decide : 1 ≤ 3),mul_le_mul_of_nonneg_right h.big
      (pow_pos k0 3).le,pow_pos k0 3]

theorem tiny' : (K^2+1)*D < 1 :=
  lt_of_le_of_lt (le_mul_of_one_le_right (mul_nonneg (by positivity) h.dn)
    (by linarith [h.big])) h.tiny

theorem slope_gap : (a:ℝ)/m + 1/(2*K) ≤ 1-c := by
  have k0 := h.kp
  have m0 := h.mp
  have g : (a:ℝ)/m + 1/K ≤ (d:ℝ)/m := by
    apply (le_div_iff₀ m0).mpr
    rw [add_mul,div_mul_cancel₀ _ m0.ne',div_mul_eq_mul_div,one_mul]
    exact h.gap
  have u : ω₀/K^2 ≤ 1/(2*K) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [h.ou,h.big]
  unfold slope
  rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]
  unfold failure at *
  have e : 1/K = 2*(1/(2*K)) := by field_simp
  linarith

theorem endpoint : ((a+1:ℕ):ℝ) < (1-c)*m := by
  have m0 := h.mp
  have k0 := h.kp
  have k1 : 1 ≤ K := by linarith [h.big]
  have g := mul_le_mul_of_nonneg_right h.slope_gap m0.le
  rw [add_mul,div_mul_cancel₀ _ m0.ne',div_mul_eq_mul_div,one_mul] at g
  have e : 1 < (m:ℝ)/(2*K) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [h.big,(pow_le_pow_right₀ k1 (by decide : 2 ≤ 8)).trans h.dim]
  push_cast
  linarith

theorem last (hx : X ∈ E) (ha : a < X.card) : ∃ k, Last L d a X k := by
  obtain ⟨b,u,v,l,e⟩ := crossing (Nat.zero_lt_of_lt h.size) h.size h.kp
    rfl h.right h.down hx ha h.tiny' h.endpoint
  exact ⟨b,u,v,l,e⟩

theorem interior (hx : X ∈ E) (ha : a < X.card) (l : Last L d a X k) :
    1 < z ∧ z < k := by
  have k0 := h.kp
  have b : 1/(2*K) ≤ 1-c := (le_add_of_nonneg_left (by positivity)).trans h.slope_gap
  have v := lt_of_lt_of_le (by positivity : 0 < 1/(2*K)) b
  have e := l.eq
  have u := crossing_bound (Nat.zero_lt_of_lt h.size) h.size h.kp rfl h.right h.down hx ha
    l.pos l.lt.le l.tail e
  have jk := card_le_card (inter_subset_right (s₁ := X) (s₂ := suffix m k))
  rw [card_suffix l.lt.le] at jk
  constructor
  · by_contra! bad
    have w := Nat.le_ceil ((1-c)*k)
    have y : (z:ℝ) ≤ 1 := by exact_mod_cast bad
    have kp' : 0 < (k:ℝ) := by exact_mod_cast l.pos
    have p : 0 < z := Nat.ceil_pos.mpr (mul_pos v kp')
    have x : (k:ℝ) ≤ 2*K := by
      have g := (mul_le_mul_of_nonneg_right b kp'.le).trans (w.trans y)
      rwa [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),one_mul] at g
    rw [show z = 1 by omega] at e
    have i := one_crossing (Nat.zero_lt_of_lt h.size) h.size h.kp rfl h.right h.down hx ha
      l.pos l.lt.le l.tail v e
    exact h.tiny.not_ge (i.trans (mul_le_mul_of_nonneg_left x (mul_nonneg (by positivity) h.dn)))
  by_contra! bad
  rw [show (X ∩ suffix m k).card = k by omega,Nat.choose_self,Nat.cast_one,mul_one] at u
  exact h.tiny'.not_ge u

theorem level_gap (hx : X ∈ E) (ha : a < X.card) (l : Last L d a X k) :
    1 ≤ c*k := by
  have u : (z:ℝ)+1 ≤ k := by exact_mod_cast (h.interior hx ha l).2
  have e : (1-c)*k ≤ (z:ℝ) := Nat.le_ceil _
  linarith

theorem long_failure (hx : X ∈ E) (ha : a < X.card) (l : Last L d a X k)
    (small : ω₀ ≤ 1/K^4) : L^3 ≤ k := by
  have k0 := h.kp
  have k1 : 1 ≤ K := by linarith [h.big]
  have e : 1+1/K^2 ≤ 2 := by
    linarith [(div_le_one (by positivity : 0 < K^2)).mpr (one_le_pow₀ k1)]
  have b : c ≤ 2*(1/K^4) := mul_le_mul e small h.op.le (by norm_num)
  have w := (h.level_gap hx ha l).trans (mul_le_mul_of_nonneg_right b (Nat.cast_nonneg k))
  rw [mul_one_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at w
  exact_mod_cast (show K^3 ≤ k by
    linarith [mul_le_mul_of_nonneg_right h.big (pow_pos k0 3).le,pow_pos k0 3])

theorem long_tiny (hx : X ∈ E) (ha : a < X.card) (l : Last L d a X k)
    (small : D ≤ 1/(2:ℝ)^(2*L^3)) : L^3 ≤ k := by
  have k0 := h.kp
  have k1 : 1 ≤ K := by linarith [h.big]
  have u := crossing_bound (Nat.zero_lt_of_lt h.size) h.size h.kp rfl h.right h.down hx ha
    l.pos l.lt.le l.tail l.eq
  by_contra! bad
  have b : (k.choose (X ∩ suffix m k).card:ℝ) < 2^(L^3) := by
    exact_mod_cast (Nat.choose_le_two_pow k _).trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) bad)
  have w : K^2+1 ≤ (2:ℝ)^(L^3) := by
    have q : K^2 ≤ K^3 := pow_le_pow_right₀ k1 (by decide)
    have z' : (L^3:ℕ) < 2^(L^3) := Nat.lt_two_pow_self
    exact_mod_cast (show L^2+1 ≤ 2^(L^3) from
      (Nat.succ_le_succ (by exact_mod_cast q : L^2 ≤ L^3)).trans z')
  have v := u.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul w small h.dn (by positivity)) (by positivity))
  rw [two_mul,pow_add,← mul_div_assoc,mul_one,div_mul_eq_mul_div,
      le_div_iff₀ (by positivity),one_mul] at v
  exact (mul_lt_mul_of_pos_left b (by positivity : (0:ℝ) < 2^(L^3))).not_ge v
end Params
end Suffix
end CrossMany
