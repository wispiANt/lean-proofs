module

public import BollobasScott.Counting
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section

/-! The two-layer obstruction, its general range and the explicit rank-six deficit. -/

namespace BollobasScott.Companion
open Finset

/-- A coloring either has enough ordinary vertices in the hub color or
enough in some other color. Equality at either cutoff is allowed. -/
theorem split_loads {k B L t u : ℕ} (z : Fin k) (n : Fin k → ℕ)
    (total : ∑ i, n i = B * L) (threshold : t + (k-1)*u ≤ L) :
    B*t ≤ n z ∨ ∃ i, i ≠ z ∧ B*u ≤ n i := by
  by_contra! h
  have hrest : ∑ i ∈ univ.erase z, n i ≤ ∑ _i ∈ univ.erase z, B*u :=
    sum_le_sum fun i hi => (h.2 i (mem_erase.mp hi).1).le
  rw [sum_const, card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin,
    smul_eq_mul] at hrest
  have hbound := Nat.mul_le_mul_left B threshold
  rw [mul_add, mul_left_comm B (k-1) u] at hbound
  have hall := sum_erase_add _ n (mem_univ z)
  omega

/-- A deterministic lower bound for the largest class cost. The load in
each block is counted separately. Only the hub class pays for the star. -/
theorem force_cost {k B L t u b d T : ℕ} (z : Fin k) (x : Fin k → Fin B → ℕ)
    (total : ∑ i, ∑ j, x i j = B * L) (threshold : t + (k-1)*u ≤ L)
    (hub : T < B * t.choose (d+1) + (B*t).choose b)
    (other : T < B * u.choose (d+1)) :
    ∃ i, T < (∑ j, (x i j).choose (d+1)) +
      (if i = z then (∑ j, x i j).choose b else 0) := by
  rcases split_loads z (fun i => ∑ j, x i j) total threshold with hz | ⟨i, hi, hu⟩
  · refine ⟨z, ?_⟩
    rw [ite_eq_left rfl]
    exact hub.trans_le (Nat.add_le_add (choose_sum_bound d (x z) hz) (Nat.choose_le_choose b hz))
  · refine ⟨i, ?_⟩
    rw [ite_eq_right hi, add_zero]
    exact other.trans_le (choose_sum_bound d (x i) hu)

end BollobasScott.Companion

/-! A finite sign calculation for the two cutoff inequalities in the hub construction. -/
namespace BollobasScott.Companion

/-- Lower bounds on powers give a quadratic improvement of Bernoulli's inequality.
The second component tracks the exact increment used in the induction. -/
private theorem power_remainder (w L : ℝ) (d : ℕ)
    (hl : ∀ j : ℕ, j ≤ d → L ≤ (1 + w)^j) :
    1 + (d : ℝ) * w + (d : ℝ) * ((d : ℝ) - 1) / 2 * L * w^2 ≤ (1+w)^d ∧
    (d : ℝ) * L * w^2 ≤ w * ((1+w)^d - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨h₁, h₂⟩ := ih fun j hj => hl j (Nat.le_succ_of_le hj)
    have h₃ := mul_le_mul_of_nonneg_right (hl d (Nat.le_succ d)) (sq_nonneg w)
    rw [pow_succ (1+w) d, Nat.cast_succ]
    constructor
    · linarith only [h₁, h₂]
    · linarith only [h₂, h₃]

private theorem power_quadratic {w v : ℝ} (hw : -v ≤ w) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (r : ℕ) :
    1 + (r : ℝ) * w + (r : ℝ) * ((r : ℝ) - 1) / 2 * (1-r*v) * w^2 ≤ (1+w)^r := by
  apply (power_remainder w (1-r*v) r ?_).1
  intro j hj
  have hj' : (j : ℝ) ≤ r := by exact_mod_cast hj
  have h₁ := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg j)
  have h₂ := mul_le_mul_of_nonneg_right hj' hv
  apply le_trans _ (one_add_mul_le_pow (by linarith only [hw, hv']) j)
  linarith only [h₁, h₂]

private theorem one_cutoff_sign {b r : ℕ} {c z v : ℝ}
    (hr : 0 < (r : ℝ)) (hz : 0 < z) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hc : c ≠ 0) (hc₁ : c ≤ 1) (hc₂ : 0 ≤ c*(c-1))
    (hw : -v ≤ c*z*(1-b*z))
    (hgap : (b : ℝ) < ((r : ℝ)-1)/2 * (1-r*v) * (1-b*z)^2) :
    1 + r*z < (1+c*z*(1-b*z))^r + (1-c)*(r*z)*(1+c*z*(1-b*z))^b := by
  let w := c*z*(1-b*z)
  have h₁ := power_quadratic hw hv hv' r
  have h₂ := one_add_mul_le_pow (show -2 ≤ w by dsimp [w]; linarith only [hw, hv']) b
  have h₃ : 0 ≤ (1-c)*(r*z) := mul_nonneg (sub_nonneg.mpr hc₁) (by positivity)
  have h₄ : 0 < (r : ℝ)*c^2*z^2 := by positivity
  have h₅ := mul_pos h₄ (sub_pos.mpr hgap)
  have h₆ : 0 ≤ (r : ℝ)*(b : ℝ)^2*(c*(c-1))*z^3 := by positivity
  refine lt_of_lt_of_le ?_ (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ h₃))
  dsimp only [w]
  linarith only [h₅, h₆]

private theorem cutoff_estimate {A b r k z : ℝ}
    (hb : 0 ≤ b) (ha : b < A) (hr : 1 ≤ r) (hk : 2 ≤ k)
    (hz : 0 < z) (hz' : z ≤ (A-b)/(2*A*(r*k+2*b))) :
    k*z < 1 ∧ b*z < 1 ∧ b < A*(1-r*(k*z))*(1-b*z)^2 := by
  have ha₀ := lt_of_le_of_lt hb ha
  have hr₀ : 0 < r := by linarith only [hr]
  have hk₀ : 0 < k := by linarith only [hk]
  have h := (le_div_iff₀ (by positivity : 0 < 2*A*(r*k+2*b))).mp hz'
  have hs : A*(r*(k*z)+2*(b*z)) < A-b := by linarith only [h, ha]
  have ht : r*(k*z)+2*(b*z) < 1 := by
    apply lt_of_mul_lt_mul_left _ ha₀.le
    linarith only [hs, hb]
  have hbz : 0 ≤ b*z := by positivity
  have hrv : 0 ≤ r*(k*z) := by positivity
  have hrv' : r*(k*z) < 1 := by linarith only [ht, hbz]
  have hv : k*z < 1 := by
    have := mul_le_mul_of_nonneg_right hr (show 0 ≤ k*z by positivity)
    linarith only [this, hrv']
  refine ⟨hv, by linarith only [ht, hrv], ?_⟩
  have hu : 1-r*(k*z)-2*(b*z) ≤ (1-r*(k*z))*(1-b*z)^2 := by
    have h₁ := mul_nonneg (sub_nonneg.mpr hrv'.le) (sq_nonneg (b*z))
    have h₂ := mul_nonneg hrv hbz
    linarith only [h₁, h₂]
  have := mul_le_mul_of_nonneg_left hu ha₀.le
  linarith only [this, hs]

/-- The two strict margins at the cutoffs x/k and y/k, in units scaled by k^r.
The strict margins hold already at r = 2(b+1). -/
theorem cutoff_sign {k b r : ℕ} (hk : 2 ≤ k) (hr : 2*(b+1) ≤ r)
    {z : ℝ} (hz : 0 < z)
    (hz' : z ≤ (((r : ℝ)-1)/2-b)/(2*(((r : ℝ)-1)/2)*(r*k+2*b))) :
    let x := 1-((k : ℝ)-1)*z*(1-b*z)
    let y := 1+z*(1-b*z)
    0 < x ∧ 0 < y ∧ x+(k-1 : ℝ)*y = k ∧
      1+r*z < x^r + k*(r*z)*x^b ∧ 1+r*z < y^r := by
  have hk' : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have hr' : 2*((b : ℝ)+1) ≤ r := by exact_mod_cast hr
  have hr₁ : 1 ≤ (r : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) b]
  have hr₀ : 0 < (r : ℝ) := by linarith only [hr₁]
  have ha : (b : ℝ) < ((r : ℝ)-1)/2 := by linarith only [hr']
  obtain ⟨hv, hbz, hgap⟩ := cutoff_estimate (Nat.cast_nonneg b) ha hr₁ hk' hz hz'
  have hv₀ : 0 ≤ (k : ℝ)*z := by positivity
  have hu : 0 < 1-(b : ℝ)*z := sub_pos.mpr hbz
  have hkm : 0 ≤ (k : ℝ)-1 := by linarith only [hk']
  have hw : -((k : ℝ)*z) ≤ (1-k)*z*(1-b*z) := by
    have h₁ : 0 ≤ ((k : ℝ)-1)*z*(b*z) := by positivity
    linarith only [h₁, hz]
  have h₁ := one_cutoff_sign hr₀ hz hv₀ hv.le (c := 1-k)
    (by linarith only [hk']) (by linarith only [hk'])
    (by nlinarith only [hk']) hw hgap
  have h₂ := one_cutoff_sign hr₀ hz hv₀ hv.le (c := 1)
    one_ne_zero le_rfl (by norm_num)
    (le_trans (neg_nonpos.mpr hv₀) (by positivity)) hgap
  dsimp only
  refine ⟨by linarith only [hw, hv], by positivity, by ring, ?_, ?_⟩
  · rw [show (1 : ℝ)-(1-k) = k by ring,
        show (1 : ℝ)+(1-k)*z*(1-b*z) = 1-(k-1)*z*(1-b*z) by ring] at h₁
    exact h₁
  · simpa using h₂

end BollobasScott.Companion

namespace BollobasScott.Companion

/-- A fixed factor in the block size allows arbitrarily small positive layer ratios.
The powers of the free scale M cancel exactly. -/
private theorem integral_scales {b r n : ℕ} (hb : 2 ≤ b) (hr : b < r) (hn : 0 < n)
    (M : ℕ) :
    ∃ B L : ℕ, M ≤ B ∧ M ≤ L ∧
      ((B : ℝ)*L)^b / b.factorial =
      ((r.factorial : ℝ) / b.factorial / (n : ℝ)^(r-b)) * ((B : ℝ)*L^r / r.factorial) := by
  let B := M^(r-b)
  let L := n*M^(b-1)
  refine ⟨B, L, Nat.le_self_pow (by omega) M,
    (Nat.le_self_pow (show b-1 ≠ 0 by omega) M).trans (Nat.le_mul_of_pos_left _ hn), ?_⟩
  have he : (B : ℝ)^(b-1) * (n : ℝ)^(r-b) = (L : ℝ)^(r-b) := by
    unfold B L
    push_cast
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (r-b)]
    ring
  have hB : (B : ℝ)^b = B * (B : ℝ)^(b-1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hL : (L : ℝ)^r = (L : ℝ)^(r-b) * (L : ℝ)^b := by
    rw [← pow_add, Nat.sub_add_cancel hr.le]
  have hb' : 0 < (b.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos b
  have hr' : 0 < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  rw [mul_pow, hB, hL, ← he]
  field_simp

private theorem scaled_margins {k b r : ℕ} (hk : 0 < (k : ℝ)) {a z x y : ℝ}
    (hz : (r : ℝ)*z = a*(k : ℝ)^r/(k : ℝ)^(b+1))
    (hx : 1+r*z < x^r + k*(r*z)*x^b) (hy : 1+r*z < y^r) :
    1/(k : ℝ)^r + a/(k : ℝ)^(b+1) < (x/k)^r + a*(x/k)^b ∧
    1/(k : ℝ)^r + a/(k : ℝ)^(b+1) < (y/k)^r := by
  have hs : 1/(k : ℝ)^r + a/(k : ℝ)^(b+1) = (1+r*z)/(k : ℝ)^r := by
    rw [hz]
    field_simp
  have hp : (x/k)^r + a*(x/k)^b = (x^r + k*(r*z)*x^b)/(k : ℝ)^r := by
    rw [hz, pow_succ, div_pow, div_pow]
    field_simp
  rw [hs, hp, div_pow]
  exact ⟨div_lt_div_of_pos_right hx (by positivity), div_lt_div_of_pos_right hy (by positivity)⟩

theorem obstruction_parameters {k b r : ℕ} (hk : 2 ≤ k) (hb : 2 ≤ b) (hr : 2*(b+1) ≤ r) :
    ∃ a p q : ℝ, 0 < a ∧ 0 < p ∧ 0 < q ∧ p+((k : ℝ)-1)*q = 1 ∧
      1/(k : ℝ)^r + a/(k : ℝ)^(b+1) < p^r + a*p^b ∧
      1/(k : ℝ)^r + a/(k : ℝ)^(b+1) < q^r ∧
      ∀ M : ℕ, ∃ B L : ℕ, M ≤ B ∧ M ≤ L ∧
        ((B : ℝ)*L)^b / b.factorial = a * ((B : ℝ)*L^r / r.factorial) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hb' : 0 < (b.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos b
  have hf : 0 < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hrb : 2*((b : ℝ)+1) ≤ r := by exact_mod_cast hr
  let A := ((r : ℝ)-1)/2
  have hA : 0 < A-b := by unfold A; linarith only [hrb]
  have hA' : 0 < A := by linarith only [hA, Nat.cast_nonneg (α := ℝ) b]
  let Z := (A-b)/(2*A*(r*k+2*b))
  let C := (r.factorial : ℝ)/b.factorial * (k : ℝ)^r / (k : ℝ)^(b+1) / r
  have hZ : 0 < Z := by unfold Z; positivity
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (C/Z)
  have hn' : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have hn₀ : 0 < n := by exact_mod_cast hn'
  let a := (r.factorial : ℝ)/b.factorial / (n : ℝ)^(r-b)
  let z := C / (n : ℝ)^(r-b)
  have hz : 0 < z := by unfold z; positivity
  have hz' : z ≤ Z := by
    apply (div_le_comm₀ (by positivity) hZ).mpr
    exact hn.le.trans (by exact_mod_cast Nat.le_self_pow (show r-b ≠ 0 by omega) n)
  have hz'' : (r : ℝ)*z = a*(k : ℝ)^r/(k : ℝ)^(b+1) := by
    unfold z C a
    field_simp
  let x := 1-((k : ℝ)-1)*z*(1-b*z)
  let y := 1+z*(1-b*z)
  obtain ⟨hx, hy, hsum, h₁, h₂⟩ := cutoff_sign hk hr hz hz'
  obtain ⟨hp, hq⟩ := scaled_margins hk' hz'' h₁ h₂
  refine ⟨a, x/k, y/k, by unfold a; positivity, div_pos hx hk', div_pos hy hk', ?_, hp, hq,
    integral_scales hb (by omega) hn₀⟩
  rw [← mul_div_assoc, ← add_div, show x+((k : ℝ)-1)*y = k from hsum, div_self hk'.ne']

end BollobasScott.Companion

namespace BollobasScott.Companion
open Filter Topology

theorem slack {a p q T : ℝ} {r b : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hl : T < p^r + a*p^b) (hr : T < q^r) :
    ∃ d : ℝ, 0 < d ∧ d < p ∧ d < q ∧
    T+d*(1+a) < (p-d)^r + a*(p-d)^b ∧ T+d*(1+a) < (q-d)^r := by
  have ct : Continuous (fun d : ℝ => T + d*(1+a)) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have cl : Continuous (fun d : ℝ => (p-d)^r + a*(p-d)^b) :=
    ((continuous_const.sub continuous_id).pow _).add
      (continuous_const.mul ((continuous_const.sub continuous_id).pow _))
  have cr : Continuous (fun d : ℝ => (q-d)^r) := (continuous_const.sub continuous_id).pow _
  have el := ct.continuousAt.eventually_lt cl.continuousAt (x₀ := 0) (by simpa using hl)
  have er := ct.continuousAt.eventually_lt cr.continuousAt (x₀ := 0) (by simpa using hr)
  have ev := (gt_mem_nhds hp).and ((gt_mem_nhds hq).and (el.and er))
  have ep : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  exact (ep.and (ev.filter_mono nhdsWithin_le_nhds)).exists

theorem upper_choose (n j : ℕ) :
    (n.choose j : ℝ) ≤ (n : ℝ)^j / j.factorial := by
  apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos j : (0 : ℝ) < j.factorial)).2
  rw [mul_comm]
  exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n j ▸
    n.descFactorial_le_pow j : j.factorial * n.choose j ≤ n^j)

theorem lower_choose (n j : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (h : x + j ≤ (n : ℝ)+1) : x^j / j.factorial ≤ (n.choose j : ℝ) := by
  have hj : j ≤ n+1 := by exact_mod_cast (show (j : ℝ) ≤ n+1 by linarith)
  have hx' : x ≤ ((n+1-j : ℕ) : ℝ) := by
    rw [Nat.cast_sub hj, Nat.cast_add, Nat.cast_one]; linarith
  apply (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos j : (0 : ℝ) < j.factorial)).2
  rw [mul_comm]
  apply le_trans (pow_le_pow_left₀ hx hx' j)
  have hh := n.pow_sub_le_descFactorial j
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hh
  exact_mod_cast hh

theorem loads_floor {k L : ℕ} {p q : ℝ} (hk : 2 ≤ k) (hp : 0 < p) (hq : 0 < q)
    (h : p + ((k : ℝ)-1)*q = 1) :
    ⌊p*L⌋₊ + (k-1)*⌊q*L⌋₊ ≤ L := by
  have h' : (↑⌊p*L⌋₊ : ℝ) + ((k-1 : ℕ) : ℝ)*⌊q*L⌋₊ ≤ L := by
    apply le_trans (add_le_add (Nat.floor_le (by positivity : 0 ≤ p*L))
      (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ q*L)) (Nat.cast_nonneg _)))
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, ← mul_assoc, ← add_mul, h, one_mul]
  exact_mod_cast h'

theorem lower_bulk {B L r : ℕ} {p d : ℝ} (hp : d < p) (hl : (r : ℝ) ≤ d*L) :
    (p-d)^r * ((B : ℝ)*L^r / r.factorial) ≤ (B : ℝ)*((⌊p*L⌋₊).choose r : ℝ) := by
  have hh := lower_choose ⌊p*L⌋₊ r (mul_nonneg (sub_nonneg.mpr hp.le) (Nat.cast_nonneg L))
    (by linarith only [Nat.lt_floor_add_one (p*L), hl])
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg B))
  rw [mul_pow]
  exact le_of_eq (by ring)

theorem lower_star {B L b : ℕ} {p d : ℝ} (hB : 1 ≤ B) (hp : d < p)
    (hl : (b : ℝ)+1 ≤ d*L) :
    (p-d)^b * (((B : ℝ)*L)^b / b.factorial) ≤ ((B*⌊p*L⌋₊).choose b : ℝ) := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have ha := mul_le_mul_of_nonneg_left
    (show (p-d)*L + b ≤ (⌊p*L⌋₊ : ℝ) by linarith only [Nat.lt_floor_add_one (p*L),hl])
    (Nat.cast_nonneg (α := ℝ) B)
  have hh := lower_choose (B*⌊p*L⌋₊) b
    (mul_nonneg (sub_nonneg.mpr hp.le) (by positivity : (0 : ℝ) ≤ (B : ℝ)*L))
    (by rw [Nat.cast_mul]; linarith only [ha, mul_le_mul_of_nonneg_right hB' (Nat.cast_nonneg (α := ℝ) b)])
  rw [mul_pow (p-d)] at hh
  rwa [← mul_div_assoc]
end BollobasScott.Companion

/-! The two layers of the obstruction for general edge sizes. -/
namespace BollobasScott.Companion
open Finset
namespace Obstruction
variable {B L b r : ℕ}

/-- Sets through the hub, with b other vertices. -/
def star (b : ℕ) (A : Finset (Vertex B L)) : Hypergraph (Vertex B L) :=
  (A.powersetCard (b+1)).filter fun e => {none} ⊆ e

/-- Sets confined to a single block. -/
def localEdges (r : ℕ) (A : Finset (Vertex B L)) : Hypergraph (Vertex B L) :=
  univ.biUnion fun i => (block L i ∩ A).powersetCard r

def family (B L b r : ℕ) : Hypergraph (Vertex B L) :=
  star b univ ∪ localEdges r univ

theorem star_size {A e : Finset (Vertex B L)} (he : e ∈ star b A) : e.card = b+1 :=
  (mem_powersetCard.mp (mem_filter.mp he).1).2

theorem local_size {A e : Finset (Vertex B L)} (he : e ∈ localEdges r A) : e.card = r := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
  exact (mem_powersetCard.mp hi).2

theorem separate (hr : b+1 < r) (A : Finset (Vertex B L)) :
    Disjoint (star b A) (localEdges r A) :=
  disjoint_left.mpr fun _ ht hs => hr.ne ((star_size ht).symm.trans (local_size hs))

theorem star_count (b : ℕ) {A : Finset (Vertex B L)} (ha : none ∈ A) :
    (star b A).card = (∑ i, occ A i).choose b := by
  rw [sum_occ, card_erase_of_mem ha]
  unfold star
  rw [card_filter_powersetCard_subset _ _ _ (by simpa using ha) (by simp)]
  simp

theorem no_star (b : ℕ) {A : Finset (Vertex B L)} (ha : none ∉ A) : star b A = ∅ := by
  apply filter_eq_empty_iff.mpr
  intro e he h
  exact ha ((mem_powersetCard.mp he).1 (h (mem_singleton_self _)))

theorem local_count (hr : 0 < r) (A : Finset (Vertex B L)) :
    (localEdges r A).card = ∑ i, (occ A i).choose r := by
  unfold localEdges
  rw [card_biUnion]
  · simp [occ]
  · intro i _ k _ h
    exact (parts_disjoint A h).powersetCard_powersetCard_finset (Or.inl hr.ne')

theorem internal_count (hr : b+1 < r) (A : Finset (Vertex B L)) :
    internal (family B L b r) A = (star b A).card + (localEdges r A).card := by
  have ht : ((star b (univ : Finset (Vertex B L))).filter fun e => e ⊆ A) = star b A := by
    ext e
    simp [star, and_assoc, and_comm]
  have hs : ((localEdges r (univ : Finset (Vertex B L))).filter fun e => e ⊆ A) =
      localEdges r A := by
    ext e
    simp [localEdges, subset_inter_iff, and_comm, and_left_comm]
  rw [internal, family, filter_union, ht, hs, card_union_of_disjoint (separate hr A)]

theorem star_total (B L b : ℕ) :
    (star b (univ : Finset (Vertex B L))).card = (B*L).choose b := by
  rw [star_count _ (mem_univ _)]
  simp [occ]

theorem local_total (B L : ℕ) (hr : 0 < r) :
    (localEdges r (univ : Finset (Vertex B L))).card = B * L.choose r := by
  rw [local_count hr]
  simp [occ]

theorem total (B L : ℕ) (hr : b+1 < r) :
    (family B L b r).card = (B*L).choose b + B * L.choose r := by
  rw [family, card_union_of_disjoint (separate hr _), star_total, local_total _ _ (by omega)]

theorem benchmark (B L k : ℕ) (hr : b+1 < r) :
    (∑ e ∈ family B L b r, (1 : ℝ) / (k : ℝ)^e.card) =
      ((B*L).choose b : ℝ) / (k : ℝ)^(b+1) + ((B * L.choose r : ℕ) : ℝ) / (k : ℝ)^r := by
  have aux (H : Hypergraph (Vertex B L)) (d : ℕ) (hs : ∀ e ∈ H, e.card = d) :
      (∑ e ∈ H, (1 : ℝ) / (k : ℝ)^e.card) = (H.card : ℝ) / (k : ℝ)^d := by
    calc
      _ = ∑ _e ∈ H, (1 : ℝ) / (k : ℝ)^d := sum_congr rfl fun e he => by rw [hs e he]
      _ = _ := by rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  rw [family, sum_union (separate hr _), aux _ (b+1) (fun _ he => star_size he),
    aux _ r (fun _ he => local_size he), star_total, local_total _ _ (by omega)]

private theorem incidence (n d : ℕ) (hd : 0 < d) :
    n * (n-1).choose (d-1) = d * n.choose d := by
  cases d with
  | zero => omega
  | succ d =>
    cases n with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one, Nat.succ_sub_one, mul_comm (d+1), Nat.add_one_mul_choose_eq]

theorem ordinary_degree (hb : 0 < b) (hr : b+1 < r) (i : Fin B) (j : Fin L) :
    B*L * ((family B L b r).filter fun e => some (i,j) ∈ e).card ≤
      r * (family B L b r).card := by
  let v : Vertex B L := some (i,j)
  let F := ((univ : Finset (Vertex B L)).powersetCard (b+1)).filter
    fun e => ({none, v} : Finset (Vertex B L)) ⊆ e
  let G := ((block L i).powersetCard r).filter fun e => ({v} : Finset (Vertex B L)) ⊆ e
  have hf : F.card = (B*L-1).choose (b-1) := by
    unfold F
    rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) (by simp [v]; omega)]
    simp [v, Nat.succ_sub_succ_eq_sub]
  have hg : G.card = (L-1).choose (r-1) := by
    unfold G
    rw [card_filter_powersetCard_subset _ _ _ (by simp [v]) (by simp; omega)]
    simp
  have sub : ((family B L b r).filter fun e => some (i,j) ∈ e) ⊆ F ∪ G := by
    intro e he
    obtain ⟨he',hv⟩ := mem_filter.mp he
    rcases mem_union.mp he' with ht | hs
    · obtain ⟨ht,hn⟩ := mem_filter.mp ht
      exact mem_union_left _ (mem_filter.mpr
        ⟨ht, by simp [Finset.subset_iff, v, hv, singleton_subset_iff.mp hn]⟩)
    · obtain ⟨a,_,ha⟩ := mem_biUnion.mp hs
      rw [inter_univ] at ha
      have ha' := (mem_powersetCard.mp ha).1 hv
      rw [mem_block] at ha'
      subst a
      exact mem_union_right _ (mem_filter.mpr ⟨ha, singleton_subset_iff.mpr hv⟩)
  refine (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le _ _))).trans ?_
  rw [hf, hg, total _ _ hr, mul_add, incidence _ _ hb, mul_assoc B L,
    incidence _ _ (show 0 < r by omega), mul_add, mul_left_comm B r]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) le_rfl

theorem pair_degree (hb : 0 < b) (hr : b+1 < r) (v w : Vertex B L) (hne : v ≠ w) :
    B*L * ((family B L b r).filter fun e => v ∈ e ∧ w ∈ e).card ≤
      r * (family B L b r).card := by
  rcases v with _ | ⟨i,j⟩
  · rcases w with _ | ⟨i,j⟩
    · exact False.elim (hne rfl)
    · refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (ordinary_degree hb hr i j)
      intro e he
      exact mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.2⟩
  · refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (ordinary_degree hb hr i j)
    intro e he
    exact mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.1⟩

theorem class_bound {k t u : ℕ} (hr : b+1 < r) (threshold : t + (k-1)*u ≤ L)
    (c : Vertex B L → Fin k) :
    ∃ i, min (B * t.choose r + (B*t).choose b) (B * u.choose r) ≤
      internal (family B L b r) (univ.filter fun v => c v = i) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  let A (i : Fin k) := univ.filter fun v => c v = i
  let x (i : Fin k) := occ (A i)
  have htotal : ∑ i, ∑ j, x i j = B * L := by
    rw [sum_comm]
    have h (j : Fin B) : ∑ i, x i j = L := by
      have he (i : Fin k) : x i j = ((block L j).filter fun v => c v = i).card := by
        unfold x occ A
        congr 1
        ext
        simp
      simp_rw [he]
      rw [sum_card_fiberwise_eq_card_filter]
      simp
    simp [h]
  let m := min (B * t.choose (d+1) + (B*t).choose b) (B * u.choose (d+1))
  by_cases hm : m = 0
  · exact ⟨c none, le_trans hm.le (Nat.zero_le _)⟩
  have hlt : m-1 < m := Nat.sub_lt (Nat.pos_of_ne_zero hm) Nat.one_pos
  obtain ⟨i,hi⟩ := force_cost (b := b) (d := d) (c none) x htotal threshold
    (hlt.trans_le (min_le_left _ _)) (hlt.trans_le (min_le_right _ _))
  refine ⟨i, ?_⟩
  change m ≤ internal (family B L b (d+1)) (A i)
  rw [internal_count hr, local_count (Nat.succ_pos d), add_comm]
  have hs : (star b (A i)).card = if i = c none then (∑ j, x i j).choose b else 0 := by
    split
    · next h => exact star_count _ (by simp [A,h])
    · next h => rw [no_star _ (by simp [A, Ne.symm h]), card_empty]
  rw [hs]
  change m ≤ (∑ j, (x i j).choose (d+1)) +
    (if i = c none then (∑ j, x i j).choose b else 0)
  omega

end Obstruction

/-- The two-layer graph has an exact target, bounded pair codegrees, and a
uniform lower bound on the largest internal edge count in any coloring. -/
theorem obstruction_graph {k B L t u b r : ℕ} (hb : 0 < b) (hr : b+1 < r)
    (threshold : t + (k-1)*u ≤ L) :
    ∃ H : Hypergraph (Vertex B L),
      H = Obstruction.family B L b r ∧
      H.card = (B*L).choose b + B * L.choose r ∧
      (∀ e ∈ H, e.card = b+1 ∨ e.card = r) ∧
      (∑ e ∈ H, (1 : ℝ) / (k : ℝ)^e.card) =
        ((B*L).choose b : ℝ) / (k : ℝ)^(b+1) + ((B * L.choose r : ℕ) : ℝ) / (k : ℝ)^r ∧
      (∀ v w : Vertex B L, v ≠ w → B*L * (H.filter fun e => v ∈ e ∧ w ∈ e).card ≤ r * H.card) ∧
      ∀ c : Vertex B L → Fin k, ∃ i, min (B * t.choose r + (B*t).choose b) (B * u.choose r) ≤
        internal H (univ.filter fun v => c v = i) := by
  refine ⟨Obstruction.family B L b r, rfl, Obstruction.total _ _ hr, ?_,
    Obstruction.benchmark _ _ _ hr, Obstruction.pair_degree hb hr,
    Obstruction.class_bound hr threshold⟩
  exact fun _ he => (mem_union.mp he).imp Obstruction.star_size Obstruction.local_size

end BollobasScott.Companion

namespace BollobasScott.Companion
open Finset

private theorem normalized_gap {k b r B L : ℕ} {a p q d : ℝ}
    (hB : 1 ≤ B) (hL : 1 ≤ L) (hb : b+1 ≤ r) (hd : 0 < d)
    (hl : (r : ℝ) ≤ d*L) (hp : d < p) (hq : d < q)
    (hs : ((B : ℝ)*L)^b / b.factorial = a * ((B : ℝ)*L^r / r.factorial))
    (hx : 1/(k : ℝ)^r + a/(k : ℝ)^(b+1) + d*(1+a) < (p-d)^r + a*(p-d)^b)
    (hy : 1/(k : ℝ)^r + a/(k : ℝ)^(b+1) + d*(1+a) < (q-d)^r) :
    ((B*L).choose b : ℝ)/(k : ℝ)^(b+1) + ((B*L.choose r : ℕ) : ℝ)/(k : ℝ)^r +
    d * (((B*L).choose b + B*L.choose r : ℕ) : ℝ) <
    ((min (B * (⌊p*L⌋₊).choose r + (B*⌊p*L⌋₊).choose b) (B * (⌊q*L⌋₊).choose r) : ℕ) : ℝ) := by
  let U := (B : ℝ)*L^r / r.factorial
  have hu : 0 < U := by
    have : 0 < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    unfold U
    positivity
  have h1 : ((B*L).choose b : ℝ) ≤ a*U := by
    have := upper_choose (B*L) b
    rw [Nat.cast_mul, hs] at this
    exact this
  have h2 : (B : ℝ)*(L.choose r : ℝ) ≤ U := by
    unfold U
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (upper_choose L r) (by positivity)
  have h3 := lower_star hB hp (le_trans (show (b : ℝ)+1 ≤ r by exact_mod_cast hb) hl)
  rw [hs] at h3
  push_cast
  apply lt_of_le_of_lt (b := (1/(k : ℝ)^r + a/(k : ℝ)^(b+1) + d*(1+a))*U)
  · have h4 := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ (k : ℝ)^(b+1))
    have h5 := div_le_div_of_nonneg_right h2 (by positivity : 0 ≤ (k : ℝ)^r)
    have h6 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hd.le
    refine le_trans (add_le_add (add_le_add h4 h5) h6) ?_
    exact le_of_eq (by ring)
  · apply lt_min
    · apply lt_of_lt_of_le (mul_lt_mul_of_pos_right hx hu)
      rw [add_mul, mul_comm a ((p-d)^b), mul_assoc]
      exact add_le_add (lower_bulk hp hl) h3
    · exact (mul_lt_mul_of_pos_right hy hu).trans_le (lower_bulk hq hl)

/-- The same witnesses simultaneously have small relative pair codegrees
and many more than n^(b-1) edges on n vertices. -/
theorem bad_family {k b r : ℕ} (hk : 2 ≤ k) (hb : 2 ≤ b) (hr : 2*(b+1) ≤ r) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → ∀ M : ℕ,
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : Hypergraph V),
        M ≤ H.card ∧ (∀ e ∈ H, e.card = b+1 ∨ e.card = r) ∧
        (∀ v w : V, v ≠ w →
          ((H.filter fun e => v ∈ e ∧ w ∈ e).card : ℝ) ≤ δ * H.card) ∧
        ((Fintype.card V : ℝ) + 1)^(b-1) ≤ δ * H.card ∧
        ¬ Feasible k H (d * H.card) := by
  obtain ⟨a,p,q,_,hp,hq,hs,hx,hy,scales⟩ := obstruction_parameters hk hb hr
  obtain ⟨d,hd,hdp,hdq,hx',hy'⟩ := slack hp hq hx hy
  refine ⟨d,hd,?_⟩
  intro δ hδ M
  obtain ⟨n,hn⟩ := exists_nat_gt ((r : ℝ) / d)
  obtain ⟨j,hj⟩ := exists_nat_gt ((r : ℝ) / δ)
  obtain ⟨z,hz⟩ := exists_nat_gt (((2^b * b.factorial : ℕ) : ℝ) / δ)
  obtain ⟨B,L,hB,hL,hscale⟩ := scales (M+r+n+j+z+1)
  have hB' : 1 ≤ B := by omega
  have hL' : 1 ≤ L := by omega
  have hdl : (r : ℝ) ≤ d*L := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp (hn.le.trans (by exact_mod_cast (show n ≤ L by omega)))
  have hδl : (r : ℝ) ≤ ((B*L : ℕ) : ℝ)*δ := by
    have hbl : j ≤ B*L := (show j ≤ L by omega).trans (Nat.le_mul_of_pos_left _ hB')
    exact (div_le_iff₀ hδ).mp (hj.le.trans (by exact_mod_cast hbl))
  obtain ⟨H,_,hm,sz,target,codeg,force⟩ := obstruction_graph (B := B) (r := r) (b := b)
    (by omega) (by omega) (loads_floor (L := L) hk hp hq hs)
  have hsize : M ≤ H.card := by
    rw [hm]
    have hC : 0 < L.choose r := Nat.choose_pos (by omega)
    exact (show M ≤ B by omega).trans ((Nat.le_mul_of_pos_right B hC).trans (Nat.le_add_left _ _))
  have hc (v w : Vertex B L) (hne : v ≠ w) :
      ((H.filter fun e => v ∈ e ∧ w ∈ e).card : ℝ) ≤ δ * H.card := by
    have hpos : (0 : ℝ) < ((B*L : ℕ) : ℝ) := by positivity
    apply (mul_le_mul_iff_right₀ hpos).mp
    rw [← mul_assoc]
    exact le_trans (b := (r : ℝ)*H.card) (by exact_mod_cast codeg v w hne)
      (mul_le_mul_of_nonneg_right hδl (by positivity))
  refine ⟨Vertex B L, inferInstance, inferInstance, H, hsize, sz, hc, ?_, ?_⟩
  · let N := B*L
    have hNL : L ≤ N := Nat.le_mul_of_pos_left _ hB'
    have hlarge : 2*b ≤ N := by omega
    have hbound : (N+2)^b ≤ 2^b * b.factorial * H.card := by
      calc
        _ ≤ (2*(N+1-b))^b := Nat.pow_le_pow_left (by omega) _
        _ ≤ 2^b * (b.factorial * N.choose b) := by
          rw [mul_pow, ← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.mul_le_mul_left _ (N.pow_sub_le_descFactorial b)
        _ ≤ _ := by
          rw [← mul_assoc, hm]
          exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    have hlarge' : ((2^b * b.factorial : ℕ) : ℝ) ≤ ((N+2 : ℕ) : ℝ) * δ :=
      (div_le_iff₀ hδ).mp (hz.le.trans (Nat.cast_le.mpr (by omega : z ≤ N+2)))
    have card : Fintype.card (Vertex B L) = N + 1 := by simp [Vertex,N]
    rw [card, ← Nat.cast_add_one]
    change ((N+2 : ℕ) : ℝ)^(b-1) ≤ _
    apply le_of_mul_le_mul_left _ (show 0 < ((N+2 : ℕ) : ℝ) by positivity)
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ b), ← mul_assoc]
    exact le_trans (by exact_mod_cast hbound : ((N+2 : ℕ) : ℝ)^b ≤
      ((2^b * b.factorial : ℕ) : ℝ) * H.card)
      (mul_le_mul_of_nonneg_right hlarge' (by positivity))
  · rintro ⟨c,hc'⟩
    unfold BollobasScott.target at hc'
    obtain ⟨i,hi⟩ := force c
    specialize hc' i
    rw [target,hm] at hc'
    exact (normalized_gap hB' hL' (by omega : b+1 ≤ r) hd hdl hdp hdq hscale hx' hy').not_ge
      ((Nat.cast_le.mpr hi).trans hc')

theorem negative_succ {k b r : ℕ} (hk : 2 ≤ k) (hb : 2 ≤ b) (hr : 2*(b+1) ≤ r) :
    ¬ Good k (b+1) r := by
  intro hg
  obtain ⟨d,hd,bad⟩ := bad_family hk hb hr
  obtain ⟨δ,hδ,M,good⟩ := hg d hd
  obtain ⟨V,_,_,H,hm,sz,hc,_,fail⟩ := bad δ hδ M
  exact fail (good V H hm (fun e he => by have := sz e he; omega) hc)

theorem negative {k s r : ℕ} (hk : 2 ≤ k) (hs : 3 ≤ s) (hr : 2*s ≤ r) :
    ¬ Good k s r := by
  cases s with
  | zero => omega
  | succ b => exact negative_succ hk (by omega) hr

end BollobasScott.Companion

/-! A quantitative instance of exactly the same two-layer theorem. -/
namespace BollobasScott
open Finset

def L (h : ℕ) := 1000000 * h
def B (h : ℕ) := 2 * 10^20 * h^4
def N (h : ℕ) := B h * L h

theorem blocks_eq (h : ℕ) : B h = L h ^ 4 / 5000 := by
  have e : L h ^ 4 = B h * 5000 := by unfold B L; ring
  rw [e, Nat.mul_div_cancel _ (by decide)]

theorem blocks_ge {h : ℕ} (hh : 0 < h) : h ≤ B h := by
  have hp : h ^ 1 ≤ h ^ 4 := Nat.pow_le_pow_right hh (by decide)
  rw [pow_one] at hp
  exact hp.trans (Nat.le_mul_of_pos_left _ (by norm_num))

private theorem choose_bounds (n k : ℕ) :
    (n + 1 - k)^k ≤ k.factorial * n.choose k ∧ k.factorial * n.choose k ≤ n^k := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact ⟨n.pow_sub_le_descFactorial k, n.descFactorial_le_pow k⟩

/-- A common scale lets us compare the two layers using only constant coefficients. -/
private def scale (h : ℕ) := B h * h^6

private lemma square_scale (c h : ℕ) :
    (B h * (c * h))^2 = 2 * (10^20 * c^2 * scale h) := by
  unfold scale B
  ring

private lemma upper (h : ℕ) :
    (N h).choose 2 ≤ 10^32 * scale h ∧
    720 * (B h * (L h).choose 6) ≤ 10^36 * scale h := by
  constructor
  · have hu := (choose_bounds (N h) 2).2
    unfold N L at hu ⊢
    rw [square_scale] at hu
    norm_num [Nat.factorial] at hu ⊢
    omega
  · have hu := (choose_bounds (L h) 6).2
    norm_num [Nat.factorial] at hu
    calc
      _ = B h * (720 * (L h).choose 6) := by ring
      _ ≤ B h * L h ^ 6 := Nat.mul_le_mul_left _ hu
      _ = _ := by unfold scale L; ring

private lemma lower_six {c h : ℕ} (hh : 0 < h) :
    c^6 * scale h ≤ 720 * (B h * ((c+5)*h).choose 6) := by
  have hsub : c*h ≤ (c+5)*h + 1 - 6 := by rw [add_mul]; omega
  have hl := (Nat.pow_le_pow_left hsub 6).trans (choose_bounds ((c+5)*h) 6).1
  norm_num [Nat.factorial] at hl
  calc
    _ = B h * (c*h)^6 := by unfold scale; ring
    _ ≤ B h * (720 * ((c+5)*h).choose 6) := Nat.mul_le_mul_left _ hl
    _ = _ := by ring

private lemma lower_pair {h : ℕ} (hh : 0 < h) :
    10^20 * 460199^2 * scale h ≤ (B h * (460200*h)).choose 2 := by
  have hp := hh.trans_le (blocks_ge hh)
  have he : B h * (460200*h) = B h * (460199*h) + B h*h := by ring
  have hsub : B h * (460199*h) ≤ B h * (460200*h) + 1 - 2 := by
    have := Nat.mul_pos hp hh
    omega
  have hl := (Nat.pow_le_pow_left hsub 2).trans (choose_bounds _ 2).1
  rw [square_scale] at hl
  norm_num [Nat.factorial] at hl ⊢
  omega

/-- The two strict internal-edge inequalities after multiplying by 40000.
Here 5004/40000 = 1/8 + 1/10000 and 629/40000 = 1/64 + 1/10000. -/
theorem numerical_gap {h : ℕ} (hh : 0 < h) :
    let target := 5004 * (N h).choose 2 + 629 * (B h * (L h).choose 6)
    target < 40000 * ((B h * (460200*h)).choose 2 + B h * (460200*h).choose 6) ∧
    target < 40000 * (B h * (539800*h).choose 6) := by
  have hs : 0 < scale h := Nat.mul_pos (hh.trans_le (blocks_ge hh)) (by positivity)
  obtain ⟨hu, hv⟩ := upper h
  have hp := lower_pair hh
  have ha := lower_six (c := 460195) hh
  have hb := lower_six (c := 539795) hh
  norm_num at hu hv hp ha hb ⊢
  constructor <;> omega

open Companion.Obstruction in
private theorem layers {b l : ℕ} (hb : 0 < b) (hl : 6 ≤ l) :
    0 < edgeCount (Companion.Obstruction.family b l 2 6) 3 ∧
    0 < edgeCount (Companion.Obstruction.family b l 2 6) 6 := by
  constructor
  · have hp : 0 < (b*l).choose 2 :=
      Nat.choose_pos (le_trans (by omega : 2 ≤ l) (Nat.le_mul_of_pos_left _ hb))
    rw [← star_total, card_pos] at hp
    obtain ⟨e,he⟩ := hp
    exact card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_union_left _ he, star_size he⟩⟩
  · have hp := Nat.mul_pos hb (Nat.choose_pos hl)
    rw [← local_total _ _ (by decide), card_pos] at hp
    obtain ⟨e,he⟩ := hp
    exact card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_union_right _ he, local_size he⟩⟩

/-- The actual two-layer family, with scale parameter M + 1. -/
theorem family_gap (M : ℕ) :
    let V := Vertex (B (M+1)) (L (M+1))
    let H : Hypergraph V := Companion.Obstruction.family (B (M+1)) (L (M+1)) 2 6
    M ≤ H.card ∧ (∀ e ∈ H, e.card = 3 ∨ e.card = 6) ∧
    0 < edgeCount H 3 ∧ 0 < edgeCount H 6 ∧
    ∀ A : Finset V, min (meeting H A : ℝ) (meeting H Aᶜ : ℝ) <
      7 * (edgeCount H 3 : ℝ) / 8 + 63 * (edgeCount H 6 : ℝ) / 64 -
        (H.card : ℝ) / 10000 := by
  let h := M+1
  have hh : 0 < h := Nat.succ_pos _
  obtain ⟨H,heq,hcard,hs,ht,_,hforce⟩ :=
    Companion.obstruction_graph (B := B h) (L := L h) (t := 460200*h) (u := 539800*h)
      (k := 2) (b := 2) (r := 6) (by decide) (by decide) (by unfold L; omega)
  have hpos : 0 < (L h).choose 6 := Nat.choose_pos (by unfold L; omega)
  have hm : M ≤ H.card := by
    rw [hcard]
    exact (Nat.le_succ M).trans ((blocks_ge hh).trans
      ((Nat.le_mul_of_pos_right _ hpos).trans (Nat.le_add_left _ _)))
  dsimp only
  rw [← heq]
  refine ⟨hm, hs, ?_, ?_, fun A => ?_⟩
  · rw [heq]
    exact (layers (hh.trans_le (blocks_ge hh)) (by unfold L; omega)).1
  · rw [heq]
    exact (layers (hh.trans_le (blocks_ge hh)) (by unfold L; omega)).2
  by_contra! ha
  have hcut : benchmark 6 H - (H.card : ℝ) / 10000 ≤ score H A := by
    rw [benchmark_six hs]; exact ha
  obtain ⟨c,hc⟩ := (feasible_two_iff (H := H) (r := 6)
    (fun e he => by have := hs e he; omega) _).mpr ⟨A,hcut⟩
  obtain ⟨i,hi⟩ := hforce c
  have hbad := (Nat.cast_le.mpr hi).trans (hc i)
  unfold target at hbad
  rw [ht,hcard] at hbad
  have hgap := numerical_gap hh
  dsimp only [N] at hgap
  have hmin := lt_min hgap.1 hgap.2
  rw [Nat.mul_min_mul_left] at hmin
  have hc' : 5004 * (((B h * L h).choose 2 : ℕ) : ℝ) +
      629 * ((B h * (L h).choose 6 : ℕ) : ℝ) <
      40000 * ((min (B h * (460200*h).choose 6 + (B h * (460200*h)).choose 2)
        (B h * (539800*h).choose 6) : ℕ) : ℝ) := by
    rw [add_comm (B h * (460200*h).choose 6)]
    exact_mod_cast hmin
  push_cast at hbad hc'
  linarith only [hbad,hc']

/-- Unconditional simple counterexamples of arbitrarily large edge count. -/
theorem explicit_gap (M : ℕ) :
    ∃ (V : Type) (_fin : Fintype V) (_eq : DecidableEq V) (H : Hypergraph V),
      M ≤ H.card ∧ (∀ e ∈ H, e.card = 3 ∨ e.card = 6) ∧
      0 < edgeCount H 3 ∧ 0 < edgeCount H 6 ∧
      ∀ A : Finset V, min (meeting H A : ℝ) (meeting H Aᶜ : ℝ) <
        7 * (edgeCount H 3 : ℝ) / 8 + 63 * (edgeCount H 6 : ℝ) / 64 -
          (H.card : ℝ) / 10000 := by
  exact ⟨Vertex (B (M+1)) (L (M+1)), inferInstance, inferInstance,
    Companion.Obstruction.family (B (M+1)) (L (M+1)) 2 6, family_gap M⟩

/-- Even the single loss allowance ε = 1/10000 fails at rank six. -/
theorem no_fixed_allowance : ¬ Guarantee 6 (fun m => -(m : ℝ) / 10000) := by
  rintro ⟨M, hyp⟩
  obtain ⟨V, fin, eq, H, hm, hs, _, _, hgap⟩ := explicit_gap M
  obtain ⟨A, hA⟩ := hyp V H hm (fun e he => by have := hs e he; omega)
  dsimp only at hA
  rw [benchmark_six hs, neg_div, ← sub_eq_add_neg] at hA
  exact (not_lt_of_ge hA) (hgap A)

theorem not_epsilon_bound :
    ¬ (∀ ε : ℝ, 0 < ε → Guarantee 6 (fun m => -ε * (m : ℝ))) := by
  intro hyp
  apply no_fixed_allowance
  have he : (fun m : ℕ => -(m : ℝ) / 10000) = (fun m : ℕ => -(1/10000 : ℝ) * m) := by
    funext m
    ring
  rw [he]
  exact hyp _ (by norm_num)

end BollobasScott

namespace BollobasScott
open Filter

/-- Failure on every interval containing the two sizes max(s,3) and 2 max(s,3). -/
theorem interval_failure {k s r : ℕ} (hk : 2 ≤ k) (hr : 2 * max s 3 ≤ r) : ¬ Good k s r :=
  fun hg => Companion.negative hk (le_max_right s 3) hr
    (hg.restrict (le_max_left s 3) le_rfl).sparse

theorem not_asymptotic_six : ¬ AsymptoticBound 6 := by
  rintro ⟨err, ho, M, hyp⟩
  obtain ⟨K, hk⟩ := eventually_atTop.mp (ho.bound (c := 1/10000) (by norm_num))
  apply no_fixed_allowance
  refine ⟨max K M, ?_⟩
  intro V fin eq H hm hs
  obtain ⟨A, hA⟩ := hyp V H ((le_max_right K M).trans hm) hs
  have he := hk H.card ((le_max_left K M).trans hm)
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg H.card : (0 : ℝ) ≤ H.card)] at he
  refine ⟨A, le_trans (add_le_add_right ?_ _) hA⟩
  linarith only [neg_le_of_abs_le he]

end BollobasScott
