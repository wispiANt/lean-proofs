module

public import CancellativeFive.Bridge
public import CancellativeFive.Analysis
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

/-! Real reading of the rank-five moment certificate.

With `s = (t+w)/t²` and `r = (t+3w+p)/t³`, the moment bound
reads `(1−3s+2r)(1/2−11s/2+20s²+5r) ≥ 600λ`. On an interval in `w` where `p`
is replaced by an affine upper bound, both factors are Bernstein polynomials
in the interval parameter and the integer test in `Replay.check` bounds
their product's cubic Bernstein coefficients. -/
namespace CancellativeFive.Replay

noncomputable section

def lin (s r : ℝ) : ℝ := 1 - 3*s + 2*r
def qd (s r : ℝ) : ℝ := 1/2 - 11*s/2 + 20*s^2 + 5*r
/-- Middle quadratic Bernstein coefficient. -/
def qm (s₀ s₁ r₀ r₁ : ℝ) : ℝ := 1/2 - 11*(s₀+s₁)/4 + 20*s₀*s₁ + 5*(r₀+r₁)/2

/-- Product of the two factors along a segment, bounded by cubic Bernstein coefficients. -/
theorem bern {s₀ s₁ r₀ r₁ τ M : ℝ} (τ0 : 0 ≤ τ) (τ1 : τ < 1)
    (h₀ : lin s₀ r₀ * qd s₀ r₀ < M)
    (h₁ : 2*lin s₀ r₀*qm s₀ s₁ r₀ r₁ + lin s₁ r₁*qd s₀ r₀ ≤ 3*M)
    (h₂ : lin s₀ r₀*qd s₁ r₁ + 2*lin s₁ r₁*qm s₀ s₁ r₀ r₁ ≤ 3*M)
    (h₃ : lin s₁ r₁*qd s₁ r₁ ≤ M) :
    lin ((1-τ)*s₀+τ*s₁) ((1-τ)*r₀+τ*r₁) * qd ((1-τ)*s₀+τ*s₁) ((1-τ)*r₀+τ*r₁) < M := by
  have e1 : lin ((1-τ)*s₀+τ*s₁) ((1-τ)*r₀+τ*r₁) = (1-τ)*lin s₀ r₀ + τ*lin s₁ r₁ := by
    unfold lin; ring
  have e2 : qd ((1-τ)*s₀+τ*s₁) ((1-τ)*r₀+τ*r₁) =
      (1-τ)^2*qd s₀ r₀ + 2*(1-τ)*τ*qm s₀ s₁ r₀ r₁ + τ^2*qd s₁ r₁ := by
    unfold qd qm; ring
  rw [e1, e2]
  exact cubicStrict τ0 τ1 h₀ h₁ h₂ h₃

/-- Closed version when the last coefficient is strict. -/
theorem bernClosed {s₀ s₁ r₀ r₁ τ M : ℝ} (τ0 : 0 ≤ τ) (τ1 : τ ≤ 1)
    (h₀ : lin s₀ r₀ * qd s₀ r₀ < M)
    (h₁ : 2*lin s₀ r₀*qm s₀ s₁ r₀ r₁ + lin s₁ r₁*qd s₀ r₀ ≤ 3*M)
    (h₂ : lin s₀ r₀*qd s₁ r₁ + 2*lin s₁ r₁*qm s₀ s₁ r₀ r₁ ≤ 3*M)
    (h₃ : lin s₁ r₁*qd s₁ r₁ < M) :
    lin ((1-τ)*s₀+τ*s₁) ((1-τ)*r₀+τ*r₁) * qd ((1-τ)*s₀+τ*s₁) ((1-τ)*r₀+τ*r₁) < M := by
  rcases eq_or_lt_of_le τ1 with e | lt
  · subst e; simp only [sub_self, zero_mul, one_mul, zero_add]; exact h₃
  · exact bern τ0 lt h₀ h₁ h₂ h₃.le

/-- Interval form: `s`, `r` affine in `w` on `[α, β]`. -/
theorem bernW {α β w M : ℝ} {s r : ℝ → ℝ} (lt : α < β) (hw : w ∈ Set.Icc α β)
    (hs : ∀ v, s v = s α + (v-α)/(β-α)*(s β - s α))
    (hr : ∀ v, r v = r α + (v-α)/(β-α)*(r β - r α))
    (h₀ : lin (s α) (r α) * qd (s α) (r α) < M)
    (h₁ : 2*lin (s α) (r α)*qm (s α) (s β) (r α) (r β) + lin (s β) (r β)*qd (s α) (r α) ≤ 3*M)
    (h₂ : lin (s α) (r α)*qd (s β) (r β) + 2*lin (s β) (r β)*qm (s α) (s β) (r α) (r β) ≤ 3*M)
    (h₃ : lin (s β) (r β)*qd (s β) (r β) ≤ M) (strict : w < β ∨ lin (s β) (r β)*qd (s β) (r β) < M) :
    lin (s w) (r w) * qd (s w) (r w) < M := by
  set τ := (w-α)/(β-α) with hτ
  have hd : 0 < β - α := sub_pos.mpr lt
  have τ0 : 0 ≤ τ := div_nonneg (sub_nonneg.mpr hw.1) hd.le
  have τ1 : τ ≤ 1 := (div_le_one hd).mpr (by linarith [hw.2])
  have es : s w = (1-τ)*s α + τ*s β := by rw [hs w]; ring
  have er : r w = (1-τ)*r α + τ*r β := by rw [hr w]; ring
  rw [es, er]
  rcases strict with h | h
  · exact bern τ0 ((div_lt_one hd).mpr (by linarith)) h₀ h₁ h₂ h₃
  · exact bernClosed τ0 τ1 h₀ h₁ h₂ h

/-- Raising `r` cannot lower a product that already reaches a positive level. -/
theorem mono_r {s r r' M : ℝ} (hM : 0 < M) (hr : r ≤ r') (hl : 0 ≤ lin s r)
    (hp : M ≤ lin s r * qd s r) : M ≤ lin s r' * qd s r' := by
  have hq : 0 < qd s r := by
    by_contra h; have h := not_lt.mp h; nlinarith [mul_nonneg hl (neg_nonneg.mpr h)]
  have hl' : 0 < lin s r := by
    by_contra h
    have : lin s r = 0 := le_antisymm (not_lt.mp h) hl
    rw [this] at hp; linarith
  have a : lin s r ≤ lin s r' := by unfold lin; linarith
  have b : qd s r ≤ qd s r' := by unfold qd; linarith
  calc M ≤ lin s r * qd s r := hp
    _ ≤ lin s r' * qd s r' := mul_le_mul a b hq.le (hl'.le.trans a)

theorem quad_cast {D A B X Y T : ℕ} (Dev : 2 ∣ D) (h11 : 11*(2*T) ≤ 2*D) (hab : A + B ≤ 2*T) :
    ((quad D A B X Y : ℕ):ℝ) = (D:ℝ)^2 + 40*A*B + 5*(X+Y)*D - 11*(A+B)*D/2 := by
  unfold quad
  obtain ⟨m,hm⟩ := Dev
  have e : 11*(A+B)*D/2 = 11*(A+B)*m := by
    rw [hm, show 11*(A+B)*(2*m) = 2*(11*(A+B)*m) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
  have le : 11*(A+B)*D/2 ≤ D^2 + 40*A*B + 5*(X+Y)*D := by
    rw [e]
    calc 11*(A+B)*m ≤ (2*D)*m := Nat.mul_le_mul_right _ (by omega)
      _ = D^2 := by rw [hm]; ring
      _ ≤ _ := by omega
  rw [Nat.cast_sub le, e]
  have mR : (m:ℝ) = D/2 := by
    have : (D:ℝ) = 2*m := by exact_mod_cast hm
    linarith
  push_cast; rw [mR]; ring

/-- Abstract decoding of the integer test with real ratios. -/
theorem check_core {D S T R U : ℕ} (Dp : 0 < D) (Dev : 2 ∣ D) (h3 : 3*T ≤ D)
    (h11 : 11*(2*T) ≤ 2*D) (ST : S ≤ T)
    (h0 : 125 * linear D S R * quad D S S R R < 48 * D^3)
    (h1 : 125 * (2 * linear D S R * quad D S T R U + linear D T U * quad D S S R R) < 3*(48*D^3))
    (h2 : 125 * (linear D S R * quad D T T U U + 2 * linear D T U * quad D S T R U) < 3*(48*D^3))
    (h3' : 125 * linear D T U * quad D T T U U < 48 * D^3) :
    let s₀ := (S:ℝ)/D
    let s₁ := (T:ℝ)/D
    let r₀ := (R:ℝ)/D
    let r₁ := (U:ℝ)/D
    lin s₀ r₀ * qd s₀ r₀ < 24/125 ∧
    2*lin s₀ r₀*qm s₀ s₁ r₀ r₁ + lin s₁ r₁*qd s₀ r₀ < 3*(24/125) ∧
    lin s₀ r₀*qd s₁ r₁ + 2*lin s₁ r₁*qm s₀ s₁ r₀ r₁ < 3*(24/125) ∧
    lin s₁ r₁*qd s₁ r₁ < 24/125 := by
  intro s₀ s₁ r₀ r₁
  have DR : (0:ℝ) < D := by exact_mod_cast Dp
  have eS : (S:ℝ) = D*s₀ := by simp only [s₀]; field_simp
  have eT : (T:ℝ) = D*s₁ := by simp only [s₁]; field_simp
  have eR : (R:ℝ) = D*r₀ := by simp only [r₀]; field_simp
  have eU : (U:ℝ) = D*r₁ := by simp only [r₁]; field_simp
  have la : 3*S ≤ D + 2*R := by omega
  have lb : 3*T ≤ D + 2*U := by omega
  have ea : ((linear D S R : ℕ):ℝ) = D*lin s₀ r₀ := by
    unfold linear; rw [Nat.cast_sub la]; push_cast; rw [eS, eR]; unfold lin; ring
  have eb : ((linear D T U : ℕ):ℝ) = D*lin s₁ r₁ := by
    unfold linear; rw [Nat.cast_sub lb]; push_cast; rw [eT, eU]; unfold lin; ring
  have ec : ((quad D S S R R : ℕ):ℝ) = 2*(D:ℝ)^2*qd s₀ r₀ := by
    rw [quad_cast Dev h11 (by omega), eS, eR]; unfold qd; ring
  have ed : ((quad D S T R U : ℕ):ℝ) = 2*(D:ℝ)^2*qm s₀ s₁ r₀ r₁ := by
    rw [quad_cast Dev h11 (by omega), eS, eT, eR, eU]; unfold qm; ring
  have ee : ((quad D T T U U : ℕ):ℝ) = 2*(D:ℝ)^2*qd s₁ r₁ := by
    rw [quad_cast Dev h11 (by omega), eT, eU]; unfold qd; ring
  have c0 := (Nat.cast_lt (α := ℝ)).mpr h0
  have c1 := (Nat.cast_lt (α := ℝ)).mpr h1
  have c2 := (Nat.cast_lt (α := ℝ)).mpr h2
  have c3 := (Nat.cast_lt (α := ℝ)).mpr h3'
  push_cast [ea, eb, ec, ed, ee] at c0 c1 c2 c3
  have D3 : (0:ℝ) < 250*(D:ℝ)^3 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Real reading of one integer hundredth test. Here `κ = k/10^6` bounds the
square root of the right end and `p` is replaced by `κ w`. -/
theorem check_real {t i k : ℕ} (ht : 0 < t)
    (h3 : 3*((100*t+i+1)*10^6*t) ≤ 10^8*t^3)
    (h11 : 11*(2*((100*t+i+1)*10^6*t)) ≤ 2*(10^8*t^3))
    (h : check t i k = true) :
    let s₀ : ℝ := (t + (i:ℝ)/100)/(t:ℝ)^2
    let s₁ : ℝ := (t + ((i:ℝ)+1)/100)/(t:ℝ)^2
    let κ : ℝ := (k:ℝ)/10^6
    let r₀ : ℝ := (t + 3*((i:ℝ)/100) + (i:ℝ)/100*κ)/(t:ℝ)^3
    let r₁ : ℝ := (t + 3*(((i:ℝ)+1)/100) + ((i:ℝ)+1)/100*κ)/(t:ℝ)^3
    ((i:ℝ)+1)/100 ≤ κ^2 ∧
    lin s₀ r₀ * qd s₀ r₀ < 24/125 ∧
    2*lin s₀ r₀*qm s₀ s₁ r₀ r₁ + lin s₁ r₁*qd s₀ r₀ < 3*(24/125) ∧
    lin s₀ r₀*qd s₁ r₁ + 2*lin s₁ r₁*qm s₀ s₁ r₀ r₁ < 3*(24/125) ∧
    lin s₁ r₁*qd s₁ r₁ < 24/125 := by
  intro s₀ s₁ κ r₀ r₁
  unfold check at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨hk, h0, h1, h2, h3'⟩ := h
  have tR : (0:ℝ) < t := by exact_mod_cast ht
  have Dp : 0 < 10^8*t^3 := by positivity
  have core := check_core Dp (Dvd.intro (5*10^7*t^3) (by ring)) h3 h11
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) h0 h1 h2 h3'
  have DR : (((10^8*t^3 : ℕ)) : ℝ) = 10^8*(t:ℝ)^3 := by push_cast; ring
  have eS : (((100*t+i)*10^6*t : ℕ):ℝ)/((10^8*t^3 : ℕ):ℝ) = s₀ := by
    rw [DR]; simp only [s₀]; push_cast; field_simp; ring
  have eT : (((100*t+i+1)*10^6*t : ℕ):ℝ)/((10^8*t^3 : ℕ):ℝ) = s₁ := by
    rw [DR]; simp only [s₁]; push_cast; field_simp; ring
  have eR : (((100*t+3*i)*10^6+i*k : ℕ):ℝ)/((10^8*t^3 : ℕ):ℝ) = r₀ := by
    rw [DR]; simp only [r₀, κ]; push_cast; field_simp; ring
  have eU : (((100*t+3*(i+1))*10^6+(i+1)*k : ℕ):ℝ)/((10^8*t^3 : ℕ):ℝ) = r₁ := by
    rw [DR]; simp only [r₁, κ]; push_cast; field_simp; ring
  simp only [eS, eT, eR, eU] at core
  refine ⟨?_, core⟩
  have ck := (Nat.cast_le (α := ℝ)).mpr hk
  push_cast at ck
  simp only [κ]; rw [div_pow, le_div_iff₀ (by positivity)]; nlinarith

def sW (t w : ℝ) : ℝ := (t+w)/t^2
def rW (t w p : ℝ) : ℝ := (t+3*w+p)/t^3

/-- Moment product along `w` with `p` replaced by an affine bound `κ w + μ`. -/
theorem affine_interval {t α β κ μ w M : ℝ} (ht : 0 < t) (lt : α < β) (hw : w ∈ Set.Icc α β)
    (h₀ : lin (sW t α) (rW t α (κ*α+μ)) * qd (sW t α) (rW t α (κ*α+μ)) < M)
    (h₁ : 2*lin (sW t α) (rW t α (κ*α+μ))*qm (sW t α) (sW t β) (rW t α (κ*α+μ)) (rW t β (κ*β+μ))
      + lin (sW t β) (rW t β (κ*β+μ))*qd (sW t α) (rW t α (κ*α+μ)) ≤ 3*M)
    (h₂ : lin (sW t α) (rW t α (κ*α+μ))*qd (sW t β) (rW t β (κ*β+μ))
      + 2*lin (sW t β) (rW t β (κ*β+μ))*qm (sW t α) (sW t β) (rW t α (κ*α+μ)) (rW t β (κ*β+μ))
      ≤ 3*M)
    (h₃ : lin (sW t β) (rW t β (κ*β+μ))*qd (sW t β) (rW t β (κ*β+μ)) ≤ M)
    (strict : w < β ∨ lin (sW t β) (rW t β (κ*β+μ))*qd (sW t β) (rW t β (κ*β+μ)) < M) :
    lin (sW t w) (rW t w (κ*w+μ)) * qd (sW t w) (rW t w (κ*w+μ)) < M := by
  have hd : β - α ≠ 0 := (sub_pos.mpr lt).ne'
  exact bernW (s := fun v => sW t v) (r := fun v => rW t v (κ*v+μ)) lt hw
    (fun v => by unfold sW; field_simp; ring) (fun v => by unfold rW; field_simp; ring)
    h₀ h₁ h₂ h₃ strict

/-- Excluding an interval: if `p` is at most the affine bound, the moment
product stays below `M`. -/
theorem exclude {t κ μ w p M : ℝ} (hM : 0 < M) (ht : 0 < t)
    (hp : p ≤ κ*w+μ) (hl : 0 ≤ lin (sW t w) (rW t w p))
    (hc : lin (sW t w) (rW t w (κ*w+μ)) * qd (sW t w) (rW t w (κ*w+μ)) < M) :
    lin (sW t w) (rW t w p) * qd (sW t w) (rW t w p) < M := by
  by_contra h
  have := mono_r hM (r' := rW t w (κ*w+μ))
    (by unfold rW; exact div_le_div_of_nonneg_right (by linarith) (by positivity)) hl (not_lt.mp h)
  linarith

/-- One hundredth interval from the integer certificate. -/
theorem hund_real {t i : ℕ} (ht : 0 < t)
    (h3 : 3*((100*t+i+1)*10^6*t) ≤ 10^8*t^3)
    (h11 : 11*(2*((100*t+i+1)*10^6*t)) ≤ 2*(10^8*t^3))
    (h : check t i (witness i) = true) {w p : ℝ}
    (hw : w ∈ Set.Icc ((i:ℝ)/100) (((i:ℝ)+1)/100)) (hp : p ≤ w*Real.sqrt w)
    (hl : 0 ≤ lin (sW t w) (rW t w p)) :
    lin (sW t w) (rW t w p) * qd (sW t w) (rW t w p) < 24/125 := by
  obtain ⟨hk, c0, c1, c2, c3⟩ := check_real ht h3 h11 h
  set κ : ℝ := ((witness i : ℕ):ℝ)/10^6
  have tR : (0:ℝ) < t := by exact_mod_cast ht
  have κ0 : 0 ≤ κ := by positivity
  have w0 : 0 ≤ w := le_trans (by positivity) hw.1
  have rt : Real.sqrt w ≤ κ := rootBound κ0 (hw.2.trans hk)
  have hp' : p ≤ κ*w + 0 := by nlinarith [mul_le_mul_of_nonneg_left rt w0]
  refine exclude (by norm_num) tR hp' hl ?_
  have lt : (i:ℝ)/100 < ((i:ℝ)+1)/100 := by linarith
  have eR0 : rW t ((i:ℝ)/100) (κ*((i:ℝ)/100)+0) =
      (t + 3*((i:ℝ)/100) + (i:ℝ)/100*κ)/(t:ℝ)^3 := by unfold rW; ring
  have eR1 : rW t (((i:ℝ)+1)/100) (κ*(((i:ℝ)+1)/100)+0) =
      (t + 3*(((i:ℝ)+1)/100) + ((i:ℝ)+1)/100*κ)/(t:ℝ)^3 := by unfold rW; ring
  refine affine_interval tR lt hw ?_ ?_ ?_ ?_ (Or.inr ?_) <;> simp only [eR0, eR1, sW]
  · exact c0
  · exact c1.le
  · exact c2.le
  · exact c3.le
  · exact c3

/-- Hundredth coverage: the certified `w`-range is a union of hundredths. -/
theorem hund_cover {w : ℝ} {a : ℕ} (a5 : a ≤ 499) (ha : (a:ℝ)/100 ≤ w) (hw : w ≤ 5) :
    ∃ i : ℕ, a ≤ i ∧ i ≤ 499 ∧ w ∈ Set.Icc ((i:ℝ)/100) (((i:ℝ)+1)/100) := by
  have w0 : 0 ≤ 100*w := by have : (0:ℝ) ≤ (a:ℝ)/100 := by positivity
                            linarith
  set n := ⌊100*w⌋₊ with hn
  have an : a ≤ n := Nat.le_floor (by linarith [show (a:ℝ) = 100*((a:ℝ)/100) by ring])
  have nl : (n:ℝ) ≤ 100*w := Nat.floor_le w0
  have nu : 100*w < (n:ℝ) + 1 := Nat.lt_floor_add_one _
  by_cases h : n ≤ 499
  · exact ⟨n, an, h, by constructor <;> linarith⟩
  · refine ⟨499, by omega, le_rfl, ?_, ?_⟩
    · have : (500:ℝ) ≤ n := by exact_mod_cast (show 500 ≤ n by omega)
      push_cast; linarith
    · push_cast; linarith

theorem grid15_real {w p : ℝ} (hw : w ∈ Set.Icc (72/100) 5) (hp : p ≤ w*Real.sqrt w)
    (hl : 0 ≤ lin (sW 15 w) (rW 15 w p)) :
    lin (sW 15 w) (rW 15 w p) * qd (sW 15 w) (rW 15 w p) < 24/125 := by
  obtain ⟨i, ai, ib, hi⟩ := hund_cover (a := 72) (by norm_num) (by norm_num; linarith [hw.1]) hw.2
  have g := grid15
  simp only [List.all_eq_true, List.mem_range] at g
  have c := g (i - 72) (by omega)
  rw [show 72 + (i - 72) = i by omega] at c
  have := hund_real (t := 15) (by norm_num) (by norm_num; omega) (by norm_num; omega) c hi hp
    (by simpa using hl)
  simpa using this

theorem grid16_real {w p : ℝ} (hw : w ∈ Set.Icc (5/2) 5) (hp : p ≤ w*Real.sqrt w)
    (hl : 0 ≤ lin (sW 16 w) (rW 16 w p)) :
    lin (sW 16 w) (rW 16 w p) * qd (sW 16 w) (rW 16 w p) < 24/125 := by
  obtain ⟨i, ai, ib, hi⟩ := hund_cover (a := 250) (by norm_num) (by norm_num; linarith [hw.1]) hw.2
  have g := grid16
  simp only [List.all_eq_true, List.mem_range] at g
  have c := g (i - 250) (by omega)
  rw [show 250 + (i - 250) = i by omega] at c
  have := hund_real (t := 16) (by norm_num) (by norm_num; omega) (by norm_num; omega) c hi hp
    (by simpa using hl)
  simpa using this

/-- Exact rational Bernstein checks for the remaining intervals of the moment certificate. -/
theorem cert {t α β κ μ w : ℝ} (ht : 0 < t) (lt : α < β) (hw : w ∈ Set.Icc α β)
    (h₀ : lin (sW t α) (rW t α (κ*α+μ)) * qd (sW t α) (rW t α (κ*α+μ)) < 24/125)
    (h₁ : 2*lin (sW t α) (rW t α (κ*α+μ))*qm (sW t α) (sW t β) (rW t α (κ*α+μ)) (rW t β (κ*β+μ))
      + lin (sW t β) (rW t β (κ*β+μ))*qd (sW t α) (rW t α (κ*α+μ)) < 3*(24/125))
    (h₂ : lin (sW t α) (rW t α (κ*α+μ))*qd (sW t β) (rW t β (κ*β+μ))
      + 2*lin (sW t β) (rW t β (κ*β+μ))*qm (sW t α) (sW t β) (rW t α (κ*α+μ)) (rW t β (κ*β+μ))
      < 3*(24/125))
    (h₃ : lin (sW t β) (rW t β (κ*β+μ))*qd (sW t β) (rW t β (κ*β+μ)) ≤ 24/125)
    (strict : w < β ∨ lin (sW t β) (rW t β (κ*β+μ))*qd (sW t β) (rW t β (κ*β+μ)) < 24/125)
    {p : ℝ} (hp : p ≤ κ*w+μ) (hl : 0 ≤ lin (sW t w) (rW t w p)) :
    lin (sW t w) (rW t w p) * qd (sW t w) (rW t w p) < 24/125 :=
  exclude (by norm_num) ht hp hl (affine_interval ht lt hw h₀ h₁.le h₂.le h₃ strict)

theorem lin_nonneg {t w p : ℝ} (ht : 0 < t) (hw : t + w ≤ t^2/5) (hp : 0 ≤ t + 3*w + p) :
    0 ≤ lin (sW t w) (rW t w p) := by
  unfold lin sW rW
  have a : (t+w)/t^2 ≤ 1/5 := by rw [div_le_iff₀ (by positivity)]; linarith
  have b : 0 ≤ (t+3*w+p)/t^3 := by positivity
  linarith

/-- **Moment table at fifteen points**. -/
theorem table15 {w p : ℝ} (w0 : 0 ≤ w) (wmax : w < 30) (pa : p ≤ w*Real.sqrt w)
    (pb : -(w*Real.sqrt w) ≤ p) (pc : p ≤ 2*w) (pd : p ≤ 30) (pe : -w ≤ p)
    (hm : 24/125 ≤ lin (sW 15 w) (rW 15 w p) * qd (sW 15 w) (rW 15 w p)) :
    w < 72/100 ∧ -1/2 ≤ p ∧ (61/100 ≤ w → -11/100 ≤ p) ∧ (66/100 ≤ w → 1/5 ≤ p) ∧
      (69/100 ≤ w → 2/5 ≤ p) := by
  have hl : 0 ≤ lin (sW 15 w) (rW 15 w p) := lin_nonneg (by norm_num) (by linarith) (by linarith)
  have W : w < 72/100 := by
    by_contra h; push Not at h
    by_cases h5 : w ≤ 5
    · linarith [grid15_real ⟨h, h5⟩ pa hl]
    by_cases h22 : w ≤ 45/2
    · have := cert (t := 15) (α := 5) (β := 45/2) (κ := 2) (μ := 0) (by norm_num) (by norm_num)
        ⟨by linarith, h22⟩ (by norm_num [lin, qd, qm, sW, rW]) (by norm_num [lin, qd, qm, sW, rW])
        (by norm_num [lin, qd, qm, sW, rW]) (by norm_num [lin, qd, qm, sW, rW])
        (Or.inr (by norm_num [lin, qd, qm, sW, rW])) (by linarith) hl
      linarith
    · have := cert (t := 15) (α := 45/2) (β := 30) (κ := 0) (μ := 30) (by norm_num) (by norm_num)
        ⟨by linarith, wmax.le⟩ (by norm_num [lin, qd, qm, sW, rW]) (by norm_num [lin, qd, qm, sW, rW])
        (by norm_num [lin, qd, qm, sW, rW]) (by norm_num [lin, qd, qm, sW, rW])
        (Or.inl wmax) (by linarith) hl
      linarith
  have R4 : 69/100 ≤ w → 2/5 ≤ p := by
    intro h; by_contra hp; push Not at hp
    have := cert (t := 15) (α := 69/100) (β := 72/100) (κ := 0) (μ := 2/5) (by norm_num)
      (by norm_num) ⟨h, W.le⟩ (by norm_num [lin, qd, qm, sW, rW]) (by norm_num [lin, qd, qm, sW, rW])
      (by norm_num [lin, qd, qm, sW, rW]) (by norm_num [lin, qd, qm, sW, rW])
      (Or.inl W) (by linarith) hl
    linarith
  have R3 : 66/100 ≤ w → 1/5 ≤ p := by
    intro h
    by_cases h69 : 69/100 ≤ w
    · linarith [R4 h69]
    by_contra hp; push Not at hp; push Not at h69
    have := cert (t := 15) (α := 66/100) (β := 69/100) (κ := 0) (μ := 1/5) (by norm_num)
      (by norm_num) ⟨h, h69.le⟩ (by norm_num [lin, qd, qm, sW, rW]) (by norm_num [lin, qd, qm, sW, rW])
      (by norm_num [lin, qd, qm, sW, rW]) (by norm_num [lin, qd, qm, sW, rW])
      (Or.inr (by norm_num [lin, qd, qm, sW, rW])) (by linarith) hl
    linarith
  have R2 : 61/100 ≤ w → -11/100 ≤ p := by
    intro h
    by_cases h66 : 66/100 ≤ w
    · linarith [R3 h66]
    by_contra hp; push Not at hp; push Not at h66
    have := cert (t := 15) (α := 61/100) (β := 66/100) (κ := 0) (μ := -11/100) (by norm_num)
      (by norm_num) ⟨h, h66.le⟩ (by norm_num [lin, qd, qm, sW, rW]) (by norm_num [lin, qd, qm, sW, rW])
      (by norm_num [lin, qd, qm, sW, rW]) (by norm_num [lin, qd, qm, sW, rW])
      (Or.inr (by norm_num [lin, qd, qm, sW, rW])) (by linarith) hl
    linarith
  refine ⟨W, ?_, R2, R3, R4⟩
  by_cases h61 : 61/100 ≤ w
  · linarith [R2 h61]
  push Not at h61
  have rt : Real.sqrt w ≤ 79/100 := rootBound (by norm_num) (by nlinarith)
  nlinarith [mul_le_mul_of_nonneg_left rt w0]

/-- **Moment table at sixteen points**. -/
theorem table16 {w p : ℝ} (w0 : 0 ≤ w) (wmax : w < 176/5) (pa : p ≤ w*Real.sqrt w)
    (pb : -(w*Real.sqrt w) ≤ p) (pc : p ≤ 11/5*w) (pd : p ≤ 1/5*w + 176/5) (pe : -w ≤ p)
    (hm : 24/125 ≤ lin (sW 16 w) (rW 16 w p) * qd (sW 16 w) (rW 16 w p)) :
    w < 5/2 ∧ (w ≤ 78/100 → -7/10 ≤ p) ∧ (78/100 ≤ w → 7*w - 27/2 ≤ p) := by
  have hl : 0 ≤ lin (sW 16 w) (rW 16 w p) := lin_nonneg (by norm_num) (by linarith) (by linarith)
  have W : w < 5/2 := by
    by_contra h; push Not at h
    by_cases h5 : w ≤ 5
    · linarith [grid16_real ⟨h, h5⟩ pa hl]
    by_cases h25 : w ≤ 128/5
    · have := cert (t := 16) (α := 5) (β := 128/5) (κ := 11/5) (μ := 0) (by norm_num) (by norm_num)
        ⟨by linarith, h25⟩ (by norm_num [lin, qd, qm, sW, rW]) (by norm_num [lin, qd, qm, sW, rW])
        (by norm_num [lin, qd, qm, sW, rW]) (by norm_num [lin, qd, qm, sW, rW])
        (Or.inr (by norm_num [lin, qd, qm, sW, rW])) (by linarith) hl
      linarith
    · have := cert (t := 16) (α := 128/5) (β := 176/5) (κ := 1/5) (μ := 176/5) (by norm_num)
        (by norm_num) ⟨by linarith, wmax.le⟩ (by norm_num [lin, qd, qm, sW, rW])
        (by norm_num [lin, qd, qm, sW, rW]) (by norm_num [lin, qd, qm, sW, rW])
        (by norm_num [lin, qd, qm, sW, rW]) (Or.inl wmax) (by linarith) hl
      linarith
  refine ⟨W, ?_, ?_⟩
  · intro h
    have rt : Real.sqrt w ≤ 89/100 := rootBound (by norm_num) (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left rt w0]
  · intro h
    by_cases h15 : w ≤ 3/2
    · linarith
    by_contra hp; push Not at hp; push Not at h15
    have := cert (t := 16) (α := 3/2) (β := 5/2) (κ := 7) (μ := -27/2) (by norm_num)
      (by norm_num) ⟨h15.le, W.le⟩ (by norm_num [lin, qd, qm, sW, rW])
      (by norm_num [lin, qd, qm, sW, rW]) (by norm_num [lin, qd, qm, sW, rW])
      (by norm_num [lin, qd, qm, sW, rW]) (Or.inl W) (by linarith) hl
    linarith

end

end CancellativeFive.Replay
