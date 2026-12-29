module
public import Critical.GridRule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree CrossMany
namespace Critical.Berry
variable {r k n t₀ : ℕ} {q s x y t z : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

def lowerEntry (z : ℝ) : Entry → Entry
  | .neg => .neg
  | .pos => .pos
  | .real c => .real (c-z)

def lowered (C : Table r k) (n : ℕ) (d : Cells r k) : Table r k :=
  fun i A => lowerEntry (d i A/√n) (C i A)

theorem lower_cross {t : ℕ} (hp : Parameters p) {C : Table r k} (h : Feasible t C)
    (n : ℕ) {d : Cells r k} (hd : 0 ≤ d) : Cross t (lift p t (lowered C n d) n) := by
  apply lift_cross hp
  intro A a
  rcases h A a with ⟨i,u⟩|⟨c,e,w⟩
  · exact .inl ⟨i,by rw [lowered,u,lowerEntry]⟩
  refine .inr ⟨fun i => c i - d i (A i)/√n,fun i => by rw [lowered,e,lowerEntry],?_⟩
  exact le_trans (sum_le_sum fun i _ => sub_le_self _ (div_nonneg (hd i _) (sqrt_nonneg _))) w

theorem lower_cell (h : x ∈ Set.Ioo (0:ℝ) 1) (c : Entry) (n : ℕ)
    (u : z ∈ Set.Icc (0:ℝ) y) :
    |probability x c-probability x (lowerEntry (z/√n) c)| ≤ y/(σ x*√(2*π*n)) := by
  have g := sigma_pos h
  have l := u.1
  have m := l.trans u.2
  have w : 0 ≤ y/(σ x*√(2*π*n)) := by positivity
  cases c with
  | neg => simpa [lowerEntry] using w
  | pos => simpa [lowerEntry] using w
  | real c =>
    rw [lowerEntry,probability,probability,normalMass,normalMass]
    have a := div_le_div_of_nonneg_right (sub_le_self c (div_nonneg l (sqrt_nonneg n))) g.le
    rw [abs_of_nonneg (sub_nonneg.mpr (Phi_strict.monotone a))]
    apply (phi_lip a).trans
    rw [← sub_div,sub_sub_cancel,sqrt_mul (by positivity : 0 ≤ 2*π),
      show z/√n/σ x/√(2*π) = z/(σ x*(√(2*π)*√n)) by ring]
    exact div_le_div_of_nonneg_right u.2 (by positivity)

theorem lower_error (hp : Parameters p) (t : ℕ) (C : Table r k) (hn : 0 < n)
    {d : Cells r k} (hd : ∀ i A, d i A ∈ Set.Icc (0:ℝ) y) :
    |value p C - score p (lift p t (lowered C n d) n)| ≤
      (∑ i, allowance (p i) r t)/√n + y*∑ i, 1/(σ (p i)*√(2*π*n)) := by
  let D := lowered C n d
  have a (F : Table r k) (i) : row (p i) (F i) ∈ Set.Icc (0:ℝ) 1 := by
    rw [row_sum]
    exact Cert.avg_mem (hp.omit i) (f := probs p F i)
      fun A => ⟨(probs_cube p F).1 i A,(probs_cube p F).2 i A⟩
  have b (i) : |row (p i) (C i) - row (p i) (D i)| ≤ y/(σ (p i)*√(2*π*n)) := by
    rw [row_sum,row_sum,← sum_sub_distrib]
    have w : ∑ A : PointSet k, atomMass (1-p i) A = 1 := mass_univ _ _
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ A : PointSet k, atomMass (1-p i) A * (y/(σ (p i)*√(2*π*n))) := by
        apply sum_le_sum
        intro A _
        have f : 0 < atomMass (1-p i) A := wt_pos (hp.omit i) k A.card
        rw [← mul_sub,abs_mul,abs_of_pos f]
        exact mul_le_mul_of_nonneg_left (lower_cell (hp.valid i) (C i A) n (hd i A)) f.le
      _ = _ := by rw [← sum_mul,w,one_mul]
  refine (abs_sub_le _ (value p D) _).trans ?_
  rw [add_comm]
  refine add_le_add (lift_error hp _ D hn) ?_
  rw [abs_le,neg_le,neg_sub,mul_sum]
  simp only [← mul_div_assoc,mul_one]
  constructor
  · refine (Cert.prod_abs_error (a D) (a C)).trans (sum_le_sum fun i _ => ?_)
    rw [abs_sub_comm]; exact b i
  exact (Cert.prod_abs_error (a C) (a D)).trans (sum_le_sum fun i _ => b i)

theorem rational_cap (x c : ℝ) (r t : ℕ) (hn : 0 < n) {y : ℝ} (hy : 0 < y) :
    ∃ b : ℚ, ∃ z ∈ Set.Icc (0:ℝ) y,
      n*(1-x)+√n*(c-z/√n)-(t:ℝ)/r = (b:ℝ) := by
  let v := n*(1-x)+√n*c-(t:ℝ)/r
  obtain ⟨b,l,u⟩ := exists_rat_btwn (sub_lt_self v hy)
  refine ⟨b,v-b,⟨sub_nonneg.mpr u.le,by linarith⟩,?_⟩
  rw [mul_sub (√(n:ℝ)) c,mul_div_cancel₀ _ (by positivity : √(n:ℝ) ≠ 0)]
  unfold v
  ring
end Critical.Berry
