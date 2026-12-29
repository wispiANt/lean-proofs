module
public import Critical.BerryBinomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree CrossMany
namespace Critical.Berry
variable {r k n t₀ : ℕ} {q s x y t z : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

theorem atom_bound (h : q ∈ Set.Ioo (0:ℝ) 1) (m : 0 < n) (a : ℕ) :
    pm n q a ≤ 1/(σ q*√n) := by
  have d : cutoff n a = strict n a ∪ level n a := by
    ext A
    simp [cutoff,strict,le_iff_lt_or_eq]
  have l : Disjoint (strict n a) (level n a) := by
    rw [disjoint_left]
    intro A v w
    have z := (mem_filter.mp v).2
    rw [mem_level.mp w] at z
    exact lt_irrefl _ z
  have g : μ q (cutoff n a) = μ q (strict n a)+pm n q a := by
    rw [d,μ,sum_union l,μ]
    congr 1
    rw [sum_congr rfl (g := fun _ => q^a*(1-q)^(n-a)) (fun X hx => by rw [mem_level.mp hx]),
      sum_const,card_level,nsmul_eq_mul,pm,mul_assoc]
  have b := (abs_le.mp (binomial h m a)).1
  have c := strict_lower h m a
  simp only [div_eq_mul_inv] at b c ⊢
  linarith only [g,b,c]

theorem window_explicit (h : q ∈ Set.Ioo (0:ℝ) 1) (m : 0 < n) (a : ℕ) :
    window a n q ≤ 2*a*((1-q)^2+q^2)/√(n*q*(1-q)) := by
  change (⨆ j : ℤ, ∑ b ∈ band a n j, pm n q b) ≤ _
  apply ciSup_le
  intro j
  refine (sum_le_sum (s := band a n j) fun b _ => atom_bound h m b).trans ?_
  have s := sigma_pos h
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,
    show √(n*q*(1-q)) = σ q*√n by rw [mul_assoc,sqrt_mul (Nat.cast_nonneg _),mul_comm]; rfl]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have y : ((band a n j).card:ℝ) ≤ a := by exact_mod_cast band_card a n j
  linarith only [y,mul_nonneg (Nat.cast_nonneg a) (sq_nonneg (1-2*q))]

def allowance (x : ℝ) (r t : ℕ) := (x^2+(1-x)^2+t/(r*√(2*π)))/σ x

theorem allowance_pos (h : x ∈ Set.Ioo (0:ℝ) 1) (r t : ℕ) : 0 ≤ allowance x r t := by
  have := sigma_pos h
  unfold allowance; positivity

theorem phi_lip {x y : ℝ} (h : x ≤ y) : Φ y-Φ x ≤ (y-x)/√(2*π) := by
  rcases h.eq_or_lt with rfl|l
  · simp
  obtain ⟨z,_,g⟩ := exists_hasDerivAt_eq_slope Φ φ l Phi_cont.continuousOn (fun t _ => Phi_deriv t)
  have a := (div_le_iff₀ (sub_pos.mpr l)).mp (g.ge.trans (phi_max z))
  simpa [phi_formula,div_eq_mul_inv,mul_comm] using a

theorem cell_error (h : x ∈ Set.Ioo (0:ℝ) 1) (m : 0 < n) (r t : ℕ) (c : Entry) :
    |probability x c-μ (1-x) (cell x r t n c)| ≤ allowance x r t/√n := by
  classical
  have y := div_nonneg (allowance_pos h r t) (sqrt_nonneg n)
  cases c with
  | neg =>
    have g : cell x r t n .neg = ∅ := by ext; unfold cell; rw [mem_filter]; simp [accepts]
    simpa [g,μ,probability] using y
  | pos =>
    have g : cell x r t n .pos = univ := by ext; unfold cell; rw [mem_filter]; simp [accepts]
    simpa [g,mass_univ,probability] using y
  | real c =>
    let a := n*(1-x)+√n*c-(t:ℝ)/r
    have l : cell x r t n (.real c) = cutoff n a := by ext; unfold cell; rw [mem_filter]; simp [accepts,cutoff,a]
    have b := binomial (show 1-x ∈ Set.Ioo (0:ℝ) 1 from ⟨sub_pos.mpr h.2,by linarith [h.1]⟩) m a
    rw [sigma_compl] at b
    let z := (a-n*(1-x))/(σ x*√n)
    have s := sigma_pos h
    have t' : 0 < √(n:ℝ) := by positivity
    have e : c/σ x-z = ((t:ℝ)/r)/(σ x*√n) := by
      unfold z a
      rw [show (n:ℝ)*(1-x)+√n*c-(t:ℝ)/r-n*(1-x) = √n*c-(t:ℝ)/r by ring]
      field_simp
      ring
    have u : z ≤ c/σ x := sub_nonneg.mp (le_trans (by positivity) e.ge)
    rw [probability,normalMass,l]
    refine (abs_sub_le _ (Φ z) _).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (Phi_strict.monotone u))]
    refine (add_le_add (phi_lip u) b).trans ?_
    rw [e,allowance,show ((t:ℝ)/r)/(σ x*√n)/√(2*π) =
      (t/(r*√(2*π)))/(σ x*√n) by simp only [div_eq_mul_inv,mul_inv]; ring,
      ← add_div,div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [sq_nonneg (1-2*x)]
end Critical.Berry
