module

public import Expansion

@[expose] public section

noncomputable section
open Finset TwoColours Function
namespace ExactSplit
variable {I : Type} [Fintype I] [DecidableEq I] (r : ℕ) (H : Family I)

def Dsq := ∑ i, deg H i ^ 2

/-- An odd midpoint polynomial. This lets us use Section 4's moment
estimate for the area in Section 3, at the cost of a rank-dependent constant. -/
def Z (x : Cube I) := ∑ y, mass (curve (perturb x)) y 0 * oddPart r H y
def oddCoeff (T : Finset I) :=
  degree H T * (((1:ℝ)/4)^T.card - (-1/4:ℝ)^T.card)/2

theorem oddExpansion (hu : ∀ e ∈ H, e.card = r) (x : Cube I) :
    Z r H x = ∑ T, oddCoeff H T * χ T x := by
  unfold Z oddPart
  simp_rw [mul_div_assoc',mul_sub]
  rw [← sum_div,sum_sub_distrib,expand r H hu,expand r H hu,
    ← sum_sub_distrib,sum_div]
  apply sum_congr rfl
  intro T _
  simp [oddCoeff,spin]
  ring
theorem lowZ (hu : ∀ e ∈ H, e.card = r) : Low univ r (Z r H) := by
  rw [funext (oddExpansion r H hu)]
  suffices h : ∀ F : Finset (Finset I), Low univ r (fun x => ∑ T ∈ F, oddCoeff H T * χ T x) from h _
  intro F
  induction F using Finset.induction_on with
  | empty => simpa using low_const (univ : Finset I) r 0
  | @insert T F ht ih =>
    simp only [sum_insert ht]
    apply Low.add _ ih
    by_cases h : T.card ≤ r
    · exact Low.term _ _ (subset_univ _) h
    have he : H.filter (T ⊆ ·) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      obtain ⟨he,hs⟩ := mem_filter.mp he
      exact h ((card_le_card hs).trans_eq (hu e he))
    have hc : oddCoeff H T = 0 := by simp [oddCoeff,degree,he]
    simpa [hc] using low_const (univ : Finset I) r 0

theorem oddProjection (hu : ∀ e ∈ H, e.card = r) (S : Finset I) :
    ∑ x, Z r H x * χ S x = oddCoeff H S * Fintype.card (Cube I) := by
  simp_rw [oddExpansion r H hu, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum,orthogonal,mul_ite,mul_zero]
  simp

theorem oddMeanZero (hu : ∀ e ∈ H, e.card = r) : ∑ x, Z r H x = 0 := by
  simpa [χ,oddCoeff] using oddProjection r H hu ∅

theorem oddParseval (hu : ∀ e ∈ H, e.card = r) :
    moment (Z r H) 2 = (Fintype.card (Cube I):ℝ) * ∑ T, oddCoeff H T ^ 2 := by
  unfold moment
  simp only [sq]
  conv_lhs =>
    arg 2
    ext x
    rhs
    rw [oddExpansion r H hu]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  simp_rw [mul_left_comm (Z r H _) (oddCoeff H T),← mul_sum,oddProjection r H hu]
  ring

theorem linear_gain (hu : ∀ e ∈ H, e.card = r) :
    (Fintype.card (Cube I):ℝ)^2 * Dsq H ≤
      16 * 9^r * (∑ x, |Z r H x|)^2 := by
  have hw : Dsq H ≤ 16 * ∑ T, oddCoeff H T ^ 2 := by
    let A : Finset (Finset I) := univ.image (fun i => {i})
    have h : ∑ T ∈ A, oddCoeff H T ^ 2 ≤ ∑ T, oddCoeff H T ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num))
    unfold A
    rw [sum_image (by intro i _ j _ he; simpa using he),mul_sum]
    apply sum_le_sum
    intro i _
    simp [oddCoeff,degree,deg]
    exact le_of_eq (by ring)
  have f := first (lowZ r H hu)
  rw [oddParseval r H hu] at f
  linarith only [f,mul_le_mul_of_nonneg_left hw (sq_nonneg (Fintype.card (Cube I):ℝ))]

omit [DecidableEq I] in
theorem mass_nonneg (z : ℝ → I → ℝ) (t : ℝ) (hz : ∀ i, |z t i| ≤ 1)
    (x : Cube I) : 0 ≤ mass z x t := by
  apply prod_nonneg
  intro i _
  obtain ⟨hl,hh⟩ := abs_le.mp (hz i)
  unfold atom spin
  split <;> linarith

theorem fair_gain (hu : ∀ e ∈ H, e.card = r) :
    (Fintype.card (Cube I):ℝ)^2 * Dsq H ≤
      16 * 9^r * (∑ x, |oddPart r H x|)^2 := by
  have h (x : Cube I) : |Z r H x| ≤
      ∑ y, mass (curve (perturb x)) y 0 * |oddPart r H y| := by
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply sum_le_sum
    intro y _
    rw [abs_mul, abs_of_nonneg (mass_nonneg _ _ _ y)]
    intro i
    unfold curve perturb
    cases x i <;> norm_num [spin]
  have symm (x y : Cube I) :
      mass (curve (perturb x)) y 0 = mass (curve (perturb y)) x 0 := by
    apply prod_congr rfl
    intro i _
    unfold atom curve perturb
    ring
  have hs := sum_le_sum (s := univ) fun x _ => h x
  rw [sum_comm] at hs
  have eq (y : Cube I) : ∑ x, mass (curve (perturb x)) y 0 * |oddPart r H y| =
      |oddPart r H y| := by
    simp_rw [fun x => symm x y,← sum_mul,total_mass,one_mul]
  simp_rw [eq] at hs
  exact (linear_gain r H hu).trans (by gcongr)

def expect (a : I → ℝ) (f : Cube I → ℝ) := ∑ x, mass (curve a) x 0 * f x

theorem expect_mono {a b : I → ℝ} (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1)
    (hab : ∀ i, a i ≤ b i) (f : Cube I → ℝ)
    (hf : ∀ x i, f (update x i false) ≤ f (update x i true)) :
    expect a f ≤ expect b f := by
  let w := fun (S : Finset I) i => if i ∈ S then b i else a i
  suffices h : ∀ S, expect a f ≤ expect (w S) f by simpa [w] using h univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [w]
  | @insert i S hi ih =>
    apply ih.trans
    let A := fun (T : Finset I) (x : Cube I) => mass (curve (w T)) x 0 * f x
    have step (x : Cube I) : A S x + A S (toggle i x) ≤
        A (insert i S) x + A (insert i S) (toggle i x) := by
      let q := ∏ j ∈ univ.erase i, atom (curve (w S)) x j 0
      have hq : 0 ≤ q := by
        apply prod_nonneg
        intro j _
        have h : |w S j| ≤ 1 := by unfold w; split; exact hb _; exact ha _
        obtain ⟨l,u⟩ := abs_le.mp h
        simp only [atom,curve,zero_mul,sub_zero,one_mul,zero_add,spin]
        split <;> linarith
      have eq (T : Finset I) (ht : T = S ∨ T = insert i S) (c : Bool) :
          A T (update x i c) = ((1+w T i*spin c)/2)*q*f (update x i c) := by
        unfold A mass
        rw [← mul_prod_erase _ _ (mem_univ i)]
        congr 2
        · simp [atom,curve]
        apply prod_congr rfl
        intro j hj
        have hn := (mem_erase.mp hj).1
        rcases ht with rfl|rfl <;> simp [atom,curve,w,hn]
      have swap (T : Finset I) : A T x + A T (toggle i x) =
          A T (update x i true) + A T (update x i false) := by
        change _ + A T (update x i (!(x i))) = _
        cases hx : x i
        · have he : update x i false = x := by rw [← hx]; simp
          simp [he,add_comm]
        · have he : update x i true = x := by rw [← hx]; simp
          simp [he]
      rw [swap,swap (insert i S),eq S (.inl rfl),eq S (.inl rfl),
        eq _ (.inr rfl),eq _ (.inr rfl)]
      have hh := mul_nonneg (mul_nonneg (sub_nonneg.mpr (hab i)) hq)
        (sub_nonneg.mpr (hf x i))
      simp only [w,hi,mem_insert_self,ite_false,ite_true,spin,Bool.false_eq_true]
      linarith only [hh]
    have hs := sum_le_sum (s := univ) fun x _ => step x
    rw [sum_add_distrib,sum_add_distrib,(toggle i).sum_comp,(toggle i).sum_comp] at hs
    change ∑ x, A S x ≤ ∑ x, A (insert i S) x
    linarith only [hs]

def common (t : ℝ) (f : Cube I → ℝ) := expect (fun _ => t) f

theorem common_odd (hu : ∀ e ∈ H, e.card = r) (t : ℝ) :
    common t (oddPart r H) = H.card * ((1+t)^r - (1-t)^r)/2 := by
  unfold common expect oddPart
  simp_rw [mul_div_assoc',mul_sub]
  rw [← sum_div,sum_sub_distrib,mean_count r H hu,mean_count r H hu]
  simp [prod_const,spin,sub_eq_add_neg]
  all_goals
    have hh (v : ℝ) : ∑ e ∈ H, v ^ e.card = H.card * v^r := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun e he => by rw [hu e he]
    simp only [hh]

def average := common 0 (fun x => |oddPart r H x|)

theorem average_sq (hu : ∀ e ∈ H, e.card = r) :
    Dsq H ≤ 16 * 9^r * average r H ^ 2 := by
  have hm : ∑ x, |oddPart r H x| = (Fintype.card (Cube I):ℝ) * average r H := by
    have c (x : Cube I) : mass (curve 0) x 0 = ((1:ℝ)/2)^Fintype.card I := by
      simp [mass,atom,curve]
    have h := total_mass (0 : I → ℝ)
    simp_rw [c,sum_const,card_univ,nsmul_eq_mul] at h
    change _ = _ * ∑ x, mass (curve 0) x 0 * |oddPart r H x|
    simp_rw [c,← mul_sum,← mul_assoc,h,one_mul]
  have h := fair_gain r H hu
  rw [hm] at h
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (Fintype.card (Cube I):ℝ)^2)).mp
  linarith only [h]

def area (s t : ℝ) := common t (fun x => oddPart r H x * (sign (oddPart r H x) - s))

theorem pos_area (hu : ∀ e ∈ H, e.card = r) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    average r H - H.card * ((1+t)^r - (1-t)^r) ≤ area r H 1 t := by
  let f := fun x => |oddPart r H x| + oddPart r H x
  have h : common 0 f ≤ common t f := by
    apply expect_mono (fun _ => by norm_num) (fun _ => by simpa [abs_of_nonneg ht])
      (fun _ => ht)
    intro x i
    have hv := increasing r H x i
    unfold f
    rw [abs_eq_max_neg,abs_eq_max_neg]
    rcases le_total (oddPart r H (update x i false)) (-oddPart r H (update x i false)) with a|a
    · rw [max_eq_right a]
      linarith [le_max_right (oddPart r H (update x i true)) (-oddPart r H (update x i true))]
    · rw [max_eq_left a]
      linarith [le_max_left (oddPart r H (update x i true)) (-oddPart r H (update x i true))]
  have eq (v : ℝ) : v * (sign v - 1) = |v| + v - 2*v := by
    unfold sign
    split
    · rw [abs_of_nonneg (by assumption)]; ring
    · rw [abs_of_neg (lt_of_not_ge (by assumption))]; ring
  have h₀ := common_odd r H hu 0
  have h₁ := common_odd r H hu t
  unfold average area
  unfold f at h
  unfold common expect at *
  simp_rw [eq,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  simp_rw [mul_add,sum_add_distrib] at h
  simp only [add_zero,sub_zero,sub_self,mul_zero,zero_div] at h₀
  simp_rw [mul_left_comm _ (2:ℝ) (oddPart _ _ _),← mul_sum]
  linarith only [h,h₀,h₁]

theorem power_gap (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1+t)^n - (1-t)^n ≤ 4^n*t := by
  induction n with
  | zero => simpa
  | succ n ih =>
    have hp : (1-t)^n ≤ (4:ℝ)^n := by gcongr; linarith
    calc
      _ = (1+t)*((1+t)^n-(1-t)^n) + 2*t*(1-t)^n := by ring
      _ ≤ (1+t)*(4^n*t) + 2*t*4^n := by gcongr
      _ ≤ _ := by rw [pow_succ]; nlinarith [mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ (4:ℝ)^n*t by positivity)]

theorem avg_bounds : 0 ≤ average r H ∧ average r H ≤ (4:ℝ)^r * H.card := by
  have h (x : Cube I) := mass_nonneg (curve (0 : I → ℝ)) 0 (by simp [curve]) x
  constructor
  · exact sum_nonneg fun x _ => mul_nonneg (h x) (abs_nonneg _)
  calc
    _ ≤ ∑ x, mass (curve (0 : I → ℝ)) x 0 * ((4:ℝ)^r * H.card) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (h x)
      have bound (b : Bool) : (count r H b x : ℝ) ≤ (4:ℝ)^r * H.card := by
        unfold count
        push_cast
        gcongr
        · norm_num
        · first | exact card_filter_le H (fun e => ∀ i ∈ e, x i = b) | norm_num
      have nn (b : Bool) : (0:ℝ) ≤ count r H b x := by positivity
      unfold oddPart
      rw [abs_le]
      constructor <;> linarith [nn true,nn false,bound true,bound false]
    _ = _ := by rw [← sum_mul,total_mass,one_mul]

theorem area_gain (hu : ∀ e ∈ H, e.card = r) (hm : H.Nonempty) :
    Dsq H ≤ 64 * 9^r * 4^r * H.card * (∫ t in (0:ℝ)..1, area r H 1 t) := by
  let C := (4:ℝ)^r * H.card
  have pc : 0 < C := by have := card_pos.mpr hm; unfold C; positivity
  let a := average r H
  obtain ⟨ha,hc⟩ : 0 ≤ a ∧ a ≤ C := avg_bounds r H
  let b := a/(2*C)
  have pb : 0 ≤ b := by unfold b; positivity
  have hb : b ≤ 1 := by unfold b; rw [div_le_iff₀ (by positivity)]; linarith
  have eq : b*(2*C) = a := div_mul_cancel₀ _ (by positivity)
  have cont : Continuous (area r H 1) := by
    unfold area common expect mass atom curve
    fun_prop
  have h₁ : (∫ _t in (0:ℝ)..b, a/2) ≤ ∫ t in (0:ℝ)..b, area r H 1 t := by
    apply intervalIntegral.integral_mono_on pb intervalIntegrable_const (cont.intervalIntegrable _ _)
    intro t ht
    apply le_trans _ (pos_area r H hu ht.1 (ht.2.trans hb))
    have h := (power_gap r ht.1 (ht.2.trans hb)).trans
      (mul_le_mul_of_nonneg_left ht.2 (by positivity))
    change a/2 ≤ a - _
    unfold C at eq
    linarith only [eq,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) H.card)]
  have h₂ : 0 ≤ ∫ t in b..1, area r H 1 t := by
    apply intervalIntegral.integral_nonneg hb
    intro t ht
    apply sum_nonneg
    intro x _
    apply mul_nonneg
    · apply mass_nonneg
      intro i
      simp [curve,abs_of_nonneg (pb.trans ht.1),ht.2]
    simpa using test (oddPart r H x) 1 1 (.inl rfl)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at h₁
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (cont.intervalIntegrable 0 b) (cont.intervalIntegrable b 1)]
  have h₃ := mul_le_mul_of_nonneg_left (h₁.trans (le_add_of_nonneg_right h₂))
    (show 0 ≤ 64 * (9:ℝ)^r * C by positivity)
  have h₄ := congrArg (fun v => 16 * (9:ℝ)^r * v * a) eq
  unfold C a at h₃ h₄
  linarith only [h₃,h₄,average_sq r H hu]

end ExactSplit
