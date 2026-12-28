module

public import Joined.LastTools.Moments
public import Joined.WindowHomogeneous.ScoreBounds

@[expose] public section

/-! The reduction of `𝖯₁` to `𝖯`, `𝗁` and squares, at the end of §18. -/

namespace WindowHomogeneous

open Filter Finset Window Window.Location
open scoped BigOperators Topology

variable {s : HomogeneousSequence} {i : ℕ} {η δ : ℝ}

theorem avg_eq_smean {n d : ℕ} (f : Test n) :
    expectation (slice n d) f = LastTools.smean (univ : Row n) d f := by
  rw [LastTools.smean_eq]
  simp only [expectation,slice,card_powersetCard]

theorem d_le (h : Good s i) : s.d i ≤ (univ : Row (s.N i)).card := by
  rw [card_univ,Fintype.card_fin]
  exact Nat.le_mul_of_pos_left _ (by have := h.two_le; omega)

theorem average_V (h : Good s i) : s.average i (s.V i) = 0 := by
  unfold HomogeneousSequence.average
  rw [avg_eq_smean]
  have := LastTools.smean_linear (d_le h) (s.coeff i)
  rw [show (∑ x, s.coeff i x) = 0 from h.scores.2.1,mul_zero] at this
  exact this

/-- `Var V = 1-1/r`. -/
theorem average_V_sq (h : Good s i) :
    s.average i (fun X => (s.V i X)^2) = 1-1/(s.r i:ℝ) := by
  unfold HomogeneousSequence.average
  rw [avg_eq_smean]
  have h₁ := LastTools.smean_sq (d_le h) (c := s.coeff i) h.scores.2.1
  have h₂ := square_sum h
  have hr : (0:ℝ) < s.r i := by exact_mod_cast (by have := h.two_le; omega : 0 < s.r i)
  have hd : (0:ℝ) < s.d i := by exact_mod_cast h.d_pos
  have hN : (2:ℝ) ≤ s.N i := by exact_mod_cast N_two_le h
  have hNe : (s.N i:ℝ) = s.r i*s.d i := by simp only [HomogeneousSequence.N,Nat.cast_mul]
  have hc : ((univ : Row (s.N i)).card:ℝ) = s.N i := by rw [card_univ,Fintype.card_fin]
  rw [hc] at h₁
  have hS : (∑ x, (s.coeff i x)^2) = ((s.N i:ℝ)-1)/s.d i := by
    rw [eq_div_iff hd.ne',mul_comm]; exact h₂
  refine Eq.trans h₁ ?_
  have hs : (∑ x ∈ (univ : Row (s.N i)), (s.coeff i x)^2) = ((s.N i:ℝ)-1)/s.d i := hS
  rw [hs]
  have hN₁ : (s.N i:ℝ)-1 ≠ 0 := by linarith
  have hN₀ : (s.N i:ℝ) ≠ 0 := by linarith
  field_simp
  rw [hNe]; ring

theorem half_le_average_V_sq (h : Good s i) :
    1/2 ≤ s.average i (fun X => (s.V i X)^2) := by
  rw [average_V_sq h]
  have hr : (2:ℝ) ≤ s.r i := by exact_mod_cast h.two_le
  have : 1/(s.r i:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hr
  linarith

/-- A linear statistic of mean square at most one is a constant, a multiple of the
score, and an orthogonal linear statistic. -/
theorem linear_decomposition (h : Good s i) (w : Fin (s.N i) → ℝ)
    (hw : s.average i (fun X => (score w X)^2) ≤ 1) :
    ∃ (a b : ℝ) (u : Fin (s.N i) → ℝ), |a| ≤ 1 ∧ |b| ≤ 2 ∧
      s.average i (score u) = 0 ∧ s.average i (fun X => score u X*s.V i X) = 0 ∧
      s.average i (fun X => (score u X)^2) ≤ 1 ∧
      ∀ X ∈ slice (s.N i) (s.d i), score w X = a+b*s.V i X+score u X := by
  have hd : (0:ℝ) < s.d i := by exact_mod_cast h.d_pos
  have hS := h.nonempty
  let E := s.average i
  let a := E (score w)
  let Q := E (fun X => (s.V i X)^2)
  have hQ : 1/2 ≤ Q := half_le_average_V_sq h
  let b := E (fun X => score w X*s.V i X)/Q
  let u : Fin (s.N i) → ℝ := fun x => w x-a/s.d i-b*s.coeff i x
  have hu : ∀ X ∈ slice (s.N i) (s.d i), score u X = score w X-a-b*s.V i X := by
    intro X hX
    have hc : (X.card:ℝ) = s.d i := by exact_mod_cast mem_slice.mp hX
    simp only [u,score,HomogeneousSequence.V,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    rw [hc,mul_div_cancel₀ _ hd.ne']
  have hV : E (s.V i) = 0 := average_V h
  have h₁ : E (score u) = 0 := by
    calc
      _ = E (fun X => score w X-a-b*s.V i X) := avg_congr hu
      _ = E (score w)-a-b*E (s.V i) := by
        simp only [E,HomogeneousSequence.average]
        rw [avg_sub,avg_sub,avg_const hS,avg_mul]
      _ = 0 := by rw [hV]; ring
  have h₂ : E (fun X => score u X*s.V i X) = 0 := by
    calc
      _ = E (fun X => score w X*s.V i X-a*s.V i X-b*(s.V i X)^2) :=
        avg_congr fun X hX => by rw [hu X hX]; ring
      _ = E (fun X => score w X*s.V i X)-a*E (s.V i)-b*Q := by
        simp only [E,Q,HomogeneousSequence.average]
        rw [avg_sub,avg_sub,avg_mul,avg_mul]
      _ = 0 := by
        have : b*Q = E (fun X => score w X*s.V i X) := div_mul_cancel₀ _ (by linarith)
        rw [hV,this]; ring
  have h₃ : E (fun X => (score w X)^2) = a^2+b^2*Q+E (fun X => (score u X)^2) := by
    calc
      _ = E (fun X => a^2+b^2*(s.V i X)^2+(score u X)^2+(2*a*b)*s.V i X+(2*a)*score u X+
          (2*b)*(score u X*s.V i X)) :=
        avg_congr fun X hX => by rw [hu X hX]; ring
      _ = a^2+b^2*Q+E (fun X => (score u X)^2)+(2*a*b)*E (s.V i)+(2*a)*E (score u)+
          (2*b)*E (fun X => score u X*s.V i X) := by
        simp only [E,Q,HomogeneousSequence.average]
        rw [avg_add,avg_add,avg_add,avg_add,avg_add,avg_const hS,avg_mul,avg_mul,avg_mul,avg_mul]
      _ = _ := by rw [hV,h₁,h₂]; ring
  have hw' : E (fun X => (score w X)^2) ≤ 1 := hw
  rw [h₃] at hw'
  have h₄ : 0 ≤ E (fun X => (score u X)^2) := avg_nonneg fun _ _ => sq_nonneg _
  have h₅ : 0 ≤ b^2*Q := mul_nonneg (sq_nonneg _) (by linarith)
  refine ⟨a,b,u,abs_le_one_iff_mul_self_le_one.mpr (by nlinarith),
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg b,sq_nonneg a]) (by norm_num),h₁,h₂,
    by nlinarith [sq_nonneg a],fun X hX => by rw [hu X hX]; ring⟩

theorem test_error_sq_le (h : Good s i) :
    s.average i (fun X => (s.test i X-s.threshold i X)^2) ≤ 1 := by
  calc
    _ ≤ s.average i (fun _ => 1) := avg_mono fun X hX => by
      have h₁ := h.test_mem hX
      have h₂ := threshold_mem (s := s) X
      nlinarith
    _ = 1 := avg_const h.nonempty 1

theorem projection_bddAbove (h : Good s i) :
    BddAbove {a | ∃ w : Fin (s.N i) → ℝ,
      s.average i (score w) = 0 ∧ s.average i (fun X => score w X*s.V i X) = 0 ∧
      s.average i (fun X => (score w X)^2) ≤ 1 ∧
      a = (s.average i (fun X => (s.test i X-s.threshold i X)*score w X))^2} := by
  refine ⟨1,?_⟩
  rintro a ⟨w,_,_,hw,rfl⟩
  refine (avg_cauchy _ _ _).trans ?_
  exact mul_le_one₀ (test_error_sq_le h) (avg_nonneg fun _ _ => sq_nonneg _) hw

/-- `𝖯 ≤ E|f-H|`. -/
theorem projection_le (h : Good s i) :
    s.projection i ≤ s.average i (fun X => |s.test i X-s.threshold i X|) := by
  have h₀ : 0 ≤ s.average i (fun X => |s.test i X-s.threshold i X|) :=
    avg_nonneg fun _ _ => abs_nonneg _
  unfold HomogeneousSequence.projection
  refine Real.sSup_le ?_ h₀
  rintro a ⟨w,_,_,hw,rfl⟩
  refine (avg_cauchy _ _ _).trans ?_
  calc
    _ ≤ expectation (slice (s.N i) (s.d i)) (fun X => (s.test i X-s.threshold i X)^2)*1 :=
      mul_le_mul_of_nonneg_left hw (avg_nonneg fun _ _ => sq_nonneg _)
    _ ≤ _ := by
      rw [mul_one]
      apply avg_mono
      intro X hX
      have h₁ := h.test_mem hX
      have h₂ := threshold_mem (s := s) X
      rw [← sq_abs]
      have h₃ : |s.test i X-s.threshold i X| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
      nlinarith [abs_nonneg (s.test i X-s.threshold i X)]

/-- `𝖯₁ ≤ 4(E|f₀-H|-constant)²+16𝖣₀²+4𝖯+4(𝗁+E[f1{V<-η}])`. -/
theorem leafProjection_le (h : Good s i) (hη : 0 < η) (hδ : 0 < δ) :
    leafProjection s η δ i ≤
      4*(s.average i (fun X => leaf s η δ i X-s.threshold i X))^2+
      16*(leafDiscrepancy s η δ i)^2+4*s.projection i+
      4*(missing s δ i+s.tail η i) := by
  have hP := projection_nonneg (s := s) (i := i)
  have hh := missing_nonneg (δ := δ) h
  have ht := tail_nonneg h η
  unfold leafProjection
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨a,b,u,ha,hb,hu₁,hu₂,hu₃,he⟩ := linear_decomposition h w hw
  let E := s.average i
  let e₀ : Test (s.N i) := fun X => leaf s η δ i X-s.threshold i X
  have hsplit : E (fun X => e₀ X*score w X) = a*E e₀+b*E (fun X => e₀ X*s.V i X)+
      E (fun X => (s.test i X-s.threshold i X)*score u X)+
      E (fun X => (leaf s η δ i X-s.test i X)*score u X) := by
    simp only [E,HomogeneousSequence.average]
    rw [← avg_mul,← avg_mul,← avg_add,← avg_add,← avg_add]
    exact avg_congr fun X hX => by rw [he X hX]; simp only [e₀]; ring
  have h₁ : (E (fun X => (s.test i X-s.threshold i X)*score u X))^2 ≤ s.projection i :=
    le_csSup (projection_bddAbove h) ⟨u,hu₁,hu₂,hu₃,rfl⟩
  have h₂ : (E (fun X => (leaf s η δ i X-s.test i X)*score u X))^2 ≤
      missing s δ i+s.tail η i := by
    refine (avg_cauchy _ _ _).trans ?_
    calc
      _ ≤ expectation (slice (s.N i) (s.d i)) (fun X => (leaf s η δ i X-s.test i X)^2)*1 :=
        mul_le_mul_of_nonneg_left hu₃ (avg_nonneg fun _ _ => sq_nonneg _)
      _ ≤ _ := by
        unfold missing HomogeneousSequence.tail HomogeneousSequence.average
        rw [mul_one,← avg_add]
        apply avg_mono
        intro X hX
        have hf := h.test_mem hX
        unfold leaf
        split_ifs <;> nlinarith
  have h₃ : (E (fun X => e₀ X*s.V i X))^2 ≤ (leafDiscrepancy s η δ i)^2 := by
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((avg_abs_le _ _).trans (le_of_eq ?_)) 2
    exact avg_congr fun X _ => abs_mul _ _
  have ha' : a^2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  have hb' : b^2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg b]
  change (E (fun X => e₀ X*score w X))^2 ≤ 4*(E e₀)^2+_+_+_
  rw [hsplit]
  set x := E e₀
  set y := E (fun X => e₀ X*s.V i X)
  set z := E (fun X => (s.test i X-s.threshold i X)*score u X)
  set t := E (fun X => (leaf s η δ i X-s.test i X)*score u X)
  have hx : (a*x)^2 ≤ x^2 := by rw [mul_pow]; nlinarith [sq_nonneg x]
  have hy : (b*y)^2 ≤ 4*y^2 := by rw [mul_pow]; nlinarith [sq_nonneg y]
  nlinarith [sq_nonneg (a*x-b*y),sq_nonneg (a*x-z),sq_nonneg (a*x-t),sq_nonneg (b*y-z),
    sq_nonneg (b*y-t),sq_nonneg (z-t)]

end WindowHomogeneous
