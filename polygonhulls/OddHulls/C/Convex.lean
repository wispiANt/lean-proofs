module

public import OddHulls.C.Sine
public import OddHulls.Fit
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Tools for `direct` and `transfer`: functions that are convex in each vector take their largest value
at vertices of the `2k`-gons, and `gapCross` is bilinear. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.C
open Real Finset
open Chains (ang)
open EvenHulls (det dot gapAtom gapCross)

/-! ### Gauges -/

section Gauge
variable {N : Point → ℝ} (hN : Gauge N)
include hN

theorem Gauge.zero : N 0 = 0 := by simpa using hN.2 0 0
theorem Gauge.neg (x : Point) : N (-x) = N x := by simpa using hN.2 (-1) x
theorem Gauge.nonneg (x : Point) : 0 ≤ N x := by
  have := hN.1 x (-x); rw [add_neg_cancel, Gauge.zero hN, Gauge.neg hN] at this; linarith
theorem Gauge.smul {z : ℝ} (hz : 0 ≤ z) (x : Point) : N (z • x) = z * N x := by rw [hN.2, abs_of_nonneg hz]
theorem Gauge.sum {ι : Type} (s : Finset ι) (f : ι → Point) : N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Gauge.zero hN]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi]; exact (hN.1 _ _).trans (by linarith)
/-- One of the two sides is at least the middle. -/
theorem Gauge.max_ge (x y : Point) : N x ≤ max (N (x + y)) (N (x - y)) := by
  have h := hN.1 (x + y) (x - y)
  rw [show x + y + (x - y) = (2 : ℝ) • x by rw [two_smul]; abel, Gauge.smul hN (by norm_num)] at h
  have := le_max_left (N (x + y)) (N (x - y)); have := le_max_right (N (x + y)) (N (x - y))
  linarith
end Gauge

/-! ### Convex functions of one vector -/

def Aff {E : Type} [Add E] [SMul ℝ E] (f : Point → E) : Prop :=
  ∀ (x y : Point) (s r : ℝ), s + r = 1 → f (s • x + r • y) = s • f x + r • f y

def Cvx (f : Point → ℝ) : Prop :=
  ∀ (x y : Point) (s r : ℝ), 0 ≤ s → 0 ≤ r → s + r = 1 → f (s • x + r • y) ≤ s * f x + r * f y

theorem Aff.id : Aff fun z : Point => z := fun _ _ _ _ _ => rfl
theorem Aff.const (c : Point) : Aff fun _ => c := fun x y s r h => by rw [← add_smul, h, one_smul]
theorem Aff.constR (c : ℝ) : Aff fun _ => c := fun x y s r h => by rw [← add_smul, h, one_smul]
theorem Aff.add {f g : Point → Point} (hf : Aff f) (hg : Aff g) : Aff fun z => f z + g z := fun x y s r h => by
  simp only [hf x y s r h, hg x y s r h, smul_add]; abel
theorem Aff.sub {f g : Point → Point} (hf : Aff f) (hg : Aff g) : Aff fun z => f z - g z := fun x y s r h => by
  simp only [hf x y s r h, hg x y s r h, smul_sub]; abel
theorem Aff.sum {ι : Type} (S : Finset ι) {f : ι → Point → Point} (hf : ∀ i ∈ S, Aff (f i)) :
    Aff fun z => ∑ i ∈ S, f i z := fun x y s r h => by
  simp only [smul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i hi => hf i hi x y s r h
theorem Aff.det_left {f : Point → Point} (hf : Aff f) (v : Point) : Aff fun z => det (f z) v := fun x y s r h => by
  simp only [hf x y s r h, det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
theorem Aff.det_right {f : Point → Point} (hf : Aff f) (v : Point) : Aff fun z => det v (f z) := fun x y s r h => by
  simp only [hf x y s r h, det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
theorem Aff.update {ι : Type} [DecidableEq ι] (P : ι → Point) (p q : ι) :
    Aff fun z => Function.update P p z q := by
  by_cases h : q = p
  · subst h; simpa using Aff.id
  · simpa [Function.update_of_ne h] using Aff.const (P q)

theorem Cvx.const (c : ℝ) : Cvx fun _ => c := fun x y s r _ _ h => by rw [← add_mul, h, one_mul]
theorem Cvx.add {f g : Point → ℝ} (hf : Cvx f) (hg : Cvx g) : Cvx fun z => f z + g z := fun x y s r a b h => by
  have := hf x y s r a b h; have := hg x y s r a b h; dsimp only; linarith
theorem Cvx.sum {ι : Type} (S : Finset ι) {f : ι → Point → ℝ} (hf : ∀ i ∈ S, Cvx (f i)) :
    Cvx fun z => ∑ i ∈ S, f i z := fun x y s r a b h => by
  simp only [mul_sum, ← sum_add_distrib]; exact sum_le_sum fun i hi => hf i hi x y s r a b h
theorem Cvx.half {f : Point → ℝ} (hf : Cvx f) : Cvx fun z => f z / 2 := fun x y s r a b h => by
  have := hf x y s r a b h; dsimp only; linarith
theorem Cvx.max {f g : Point → ℝ} (hf : Cvx f) (hg : Cvx g) : Cvx fun z => max (f z) (g z) := fun x y s r a b h =>
  max_le ((hf x y s r a b h).trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) a)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) b)))
    ((hg x y s r a b h).trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) a)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) b)))
theorem Aff.abs {f : Point → ℝ} (hf : Aff f) : Cvx fun z => |f z| := fun x y s r a b h => by
  simp only [hf x y s r h, smul_eq_mul]
  refine (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg a, abs_of_nonneg b])
theorem Aff.gauge {N : Point → ℝ} (hN : Gauge N) {f : Point → Point} (hf : Aff f) : Cvx fun z => N (f z) :=
  fun x y s r a b h => by
    simp only [hf x y s r h]
    exact (hN.1 _ _).trans (by rw [Gauge.smul hN a, Gauge.smul hN b])

/-! ### Vertices of the polygon -/

theorem ray_add (k : ℕ) (hk : 5 ≤ k) (κ : ℝ) (j : ℤ) : ray k κ (j + k) = -ray k κ j := by
  have : (((j + k : ℤ) : ℝ) + κ) * ang k = (j + κ) * ang k + π := by rw [← mul_ang hk]; push_cast; ring
  simp only [ray, unit, this, cos_add_pi, sin_add_pi, Prod.neg_mk]

theorem polar (z : Point) : ∃ (ρ θ : ℝ), 0 ≤ ρ ∧ z = ρ • unit θ := by
  refine ⟨‖(⟨z.1, z.2⟩ : ℂ)‖, Complex.arg ⟨z.1, z.2⟩, norm_nonneg _, ?_⟩
  ext
  · simp [unit]
  · simp [unit]

theorem vertex_hull {k : ℕ} (hk : 5 ≤ k) {κ w : ℝ} {z : Point} (h : InPoly k κ w z) :
    z ∈ convexHull ℝ (Set.range fun j : ℤ => w • ray k κ j) := by
  obtain ⟨ρ, θ, hρ, rfl⟩ := polar z
  have ht := ang_pos hk; have hs := si_pos hk; have hc := co_pos hk
  have hst : 0 < sin (ang k) := by rw [sin_ang]; positivity
  set j := ⌊θ / ang k - κ⌋ with hj
  have h1 : (j + κ) * ang k ≤ θ := by
    have := Int.floor_le (θ / ang k - κ); rw [← hj] at this
    rw [← le_div_iff₀ ht]; linarith
  have h2 : θ ≤ (j + 1 + κ) * ang k := by
    have := (Int.lt_floor_add_one (θ / ang k - κ)).le; rw [← hj] at this
    rw [← div_le_iff₀ ht]; linarith
  have ht2 : ang k ≤ π := by linarith [ang_le hk, pi_pos]
  set A := ρ * sin ((j + 1 + κ) * ang k - θ) / sin (ang k) with hA
  set B := ρ * sin (θ - (j + κ) * ang k) / sin (ang k) with hB
  have hA0 : 0 ≤ A := div_nonneg (mul_nonneg hρ (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))) hst.le
  have hB0 : 0 ≤ B := div_nonneg (mul_nonneg hρ (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))) hst.le
  have e1 : ρ • unit θ = A • ray k κ j + B • ray k κ (j + 1) := by
    have e3 : (j + 1 + κ) * ang k = (j + κ) * ang k + ang k := by ring
    have hsc := sin_sq_add_cos_sq ((j + κ) * ang k)
    rw [hA, hB]
    ext <;> simp only [ray, unit, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul] <;> push_cast <;>
      rw [e3, sin_sub, sin_sub, sin_add, cos_add] <;> field_simp
    · linear_combination (-(ρ * sin (ang k) * cos θ)) * hsc
    · linear_combination (-(ρ * sin (ang k) * sin θ)) * hsc
  have e2 : A + B ≤ w := by
    have h3 := h j
    have e4 : dot (ρ • unit θ) (unit ((j + κ + 1 / 2) * ang k)) = co k * (A + B) := by
      have a1 : (j + 1 + κ) * ang k - θ = ang k / 2 - (θ - (j + κ + 1 / 2) * ang k) := by ring
      have a2 : θ - (j + κ) * ang k = ang k / 2 + (θ - (j + κ + 1 / 2) * ang k) := by ring
      have a3 : dot (ρ • unit θ) (unit ((j + κ + 1 / 2) * ang k)) = ρ * cos (θ - (j + κ + 1 / 2) * ang k) := by
        simp only [dot, unit, Prod.smul_mk, smul_eq_mul, cos_sub]; ring
      rw [a3, hA, hB, a1, a2, sin_sub, sin_add, ← add_div, sin_ang]
      change _ = co k * ((ρ * (si k * _ - co k * _) + ρ * (si k * _ + co k * _)) / _)
      field_simp; ring
    rw [e4] at h3
    exact le_of_mul_le_mul_left h3 hc
  rw [e1]
  have hconv := convex_convexHull ℝ (Set.range fun j : ℤ => w • ray k κ j)
  have hv : ∀ i : ℤ, w • ray k κ i ∈ convexHull ℝ (Set.range fun j : ℤ => w • ray k κ j) := fun i =>
    subset_convexHull ℝ _ ⟨i, rfl⟩
  have h0 : (0 : Point) ∈ convexHull ℝ (Set.range fun j : ℤ => w • ray k κ j) := by
    have := hconv (hv j) (hv (j + k)) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    rwa [ray_add k hk, smul_neg, smul_neg, add_neg_cancel] at this
  rcases (add_nonneg hA0 hB0).trans e2 |>.eq_or_lt with hw | hw
  · have hA1 : A = 0 := by linarith
    have hB1 : B = 0 := by linarith
    simpa [hA1, hB1] using h0
  · have h4 := hconv.sum_mem (t := (univ : Finset (Fin 3))) (w := ![A / w, B / w, 1 - (A + B) / w])
      (z := ![w • ray k κ j, w • ray k κ (j + 1), 0]) (by
        intro i _; fin_cases i
        · exact div_nonneg hA0 hw.le
        · exact div_nonneg hB0 hw.le
        · exact sub_nonneg.2 ((div_le_one hw).2 e2)) (by simp [Fin.sum_univ_three]; ring) (by
        intro i _; fin_cases i
        · exact hv j
        · exact hv (j + 1)
        · exact h0)
    simpa [Fin.sum_univ_three, smul_smul, div_mul_cancel₀ _ hw.ne'] using h4

theorem Cvx.vertex {k : ℕ} (hk : 5 ≤ k) {κ w : ℝ} {z : Point} {f : Point → ℝ} (hf : Cvx f) (h : InPoly k κ w z) :
    ∃ j : ℤ, f z ≤ f (w • ray k κ j) := by
  have hc : ConvexOn ℝ (convexHull ℝ (Set.range fun j : ℤ => w • ray k κ j)) f :=
    ⟨convex_convexHull ℝ _, fun x _ y _ a b ha hb hab => hf x y a b ha hb hab⟩
  obtain ⟨_, ⟨j, rfl⟩, h1⟩ := hc.exists_ge_of_mem_convexHull (subset_convexHull ℝ _) (vertex_hull hk h)
  exact ⟨j, h1⟩

/-- A function that is convex in each vector is largest at vertices. -/
theorem vertices {k : ℕ} (hk : 5 ≤ k) {κ : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {B : (ι → Point) → ℝ}
    (hB : ∀ P p, Cvx fun z => B (Function.update P p z)) {a : ι → ℝ} {P : ι → Point}
    (hP : ∀ p, InPoly k κ (a p) (P p)) : ∃ l : ι → ℤ, B P ≤ B fun p => a p • ray k κ (l p) := by
  have h : ∀ S : Finset ι, ∃ l : ι → ℤ, B P ≤ B fun p => if p ∈ S then a p • ray k κ (l p) else P p := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | insert i S hi ih =>
      obtain ⟨l, hl⟩ := ih
      set Q : ι → Point := fun p => if p ∈ S then a p • ray k κ (l p) else P p with hQ
      obtain ⟨j, hj⟩ := (hB Q i).vertex hk (hP i)
      have h1 : Function.update Q i (P i) = Q := by
        rw [Function.update_eq_self_iff]; simp [hQ, hi]
      rw [h1] at hj
      refine ⟨Function.update l i j, hl.trans (hj.trans_eq (congrArg B ?_))⟩
      funext p
      by_cases hp : p = i
      · subst hp; simp
      · simp [hQ, Function.update_of_ne hp, hp]
  obtain ⟨l, hl⟩ := h univ
  exact ⟨l, by simpa using hl⟩

/-! ### `gapCross` is bilinear -/

theorem gapCross_sum_left {ι : Type} (M : ℕ) (S : Finset ι) (u : ι → ℕ → Point) (v : ℕ → Point) :
    gapCross M (fun i => ∑ e ∈ S, u e i) v = ∑ e ∈ S, gapCross M (u e) v := by
  unfold gapCross
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [det, Prod.fst_sum, Prod.snd_sum, sum_mul, sum_sub_distrib]

theorem gapCross_sum_right {ι : Type} (M : ℕ) (S : Finset ι) (u : ℕ → Point) (v : ι → ℕ → Point) :
    gapCross M u (fun i => ∑ e ∈ S, v e i) = ∑ e ∈ S, gapCross M u (v e) := by
  unfold gapCross
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [det, Prod.fst_sum, Prod.snd_sum, mul_sum, sum_sub_distrib]

theorem gapCross_add_left (M : ℕ) (u u' v : ℕ → Point) :
    gapCross M (fun i => u i + u' i) v = gapCross M u v + gapCross M u' v := by
  simpa [Fin.sum_univ_two] using gapCross_sum_left M (univ : Finset (Fin 2)) ![u, u'] v

theorem gapCross_add_right (M : ℕ) (u v v' : ℕ → Point) :
    gapCross M u (fun i => v i + v' i) = gapCross M u v + gapCross M u v' := by
  simpa [Fin.sum_univ_two] using gapCross_sum_right M (univ : Finset (Fin 2)) u ![v, v']

theorem gapCross_smul_left (M : ℕ) (r : ℝ) (u v : ℕ → Point) :
    gapCross M (fun i => r • u i) v = r * gapCross M u v := by
  simp only [gapCross, mul_sum, det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem gapCross_smul_right (M : ℕ) (r : ℝ) (u v : ℕ → Point) :
    gapCross M u (fun i => r • v i) = r * gapCross M u v := by
  simp only [gapCross, mul_sum, det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem gapAtom_add (a b : ℕ) (v w : Point) (i : ℕ) : gapAtom a b (v + w) i = gapAtom a b v i + gapAtom a b w i := by
  unfold gapAtom; split_ifs <;> simp; abel

theorem gapAtom_smul (a b : ℕ) (r : ℝ) (v : Point) (i : ℕ) : gapAtom a b (r • v) i = r • gapAtom a b v i := by
  unfold gapAtom; split_ifs <;> simp

theorem gapAtom_self (a : ℕ) (v : Point) (i : ℕ) : gapAtom a a v i = 0 := by simp [gapAtom]
theorem gapAtom_zero (a b : ℕ) (i : ℕ) : gapAtom a b 0 i = 0 := by simp [gapAtom]
theorem det_self (v : Point) : det v v = 0 := by simp [det, mul_comm]
theorem det_swap (v w : Point) : det v w = -det w v := by simp only [det]; ring

/-- `phi` is convex along a segment if its direction does not interact with itself. -/
theorem phi_segment {N : Point → ℝ} (hN : Gauge N) {m M : ℕ} (a b : Fin m → ℕ) (u v : Fin m → Point) {s r : ℝ}
    (hs : 0 ≤ s) (hr : 0 ≤ r) (h1 : s + r = 1)
    (hD : gapCross M (total a b fun e => u e - v e) (total a b fun e => u e - v e) = 0) :
    phi M N (total a b fun e => s • u e + r • v e) ≤ s * phi M N (total a b u) + r * phi M N (total a b v) := by
  have e1 : (total a b fun e => s • u e + r • v e) = fun i => s • total a b u i + r • total a b v i := by
    funext i
    simp only [total, gapAtom_add, gapAtom_smul, sum_add_distrib, smul_sum]
  have e2 : (total a b fun e => u e - v e) = fun i => total a b u i + (-1 : ℝ) • total a b v i := by
    funext i
    simp only [total, smul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => by rw [sub_eq_add_neg, gapAtom_add, ← neg_one_smul ℝ (v e), gapAtom_smul]
  rw [e2] at hD
  rw [e1]
  simp only [gapCross_add_left, gapCross_add_right, gapCross_smul_left, gapCross_smul_right] at hD
  simp only [phi, gapCross_add_left, gapCross_add_right, gapCross_smul_left, gapCross_smul_right, mul_add, mul_sum]
  have h2 : ∑ i ∈ range M, N (s • total a b u i + r • total a b v i) ≤
      ∑ i ∈ range M, s * N (total a b u i) + ∑ i ∈ range M, r * N (total a b v i) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => (hN.1 _ _).trans (by rw [Gauge.smul hN hs, Gauge.smul hN hr])
  obtain rfl : r = 1 - s := by linarith
  linear_combination h2 - s * (1 - s) * hD

end OddHulls.C
