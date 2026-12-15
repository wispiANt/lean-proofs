module

public import BollobasScott.RankFourFull.Payment
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! Coordinatewise variation on a compact coefficient box. -/
namespace BollobasScott.RankFour.Full.Mix
noncomputable section
open Finset
set_option maxHeartbeats 3200000

private theorem small_step {d L : ℝ}
    (h : ∀ t : ℝ, 0 < t → t < 1 → 2*t*d ≤ t^2*L) : d ≤ 0 := by
  by_contra! hd
  let t := min (1/2) (d/(1+|L|))
  have ht : 0 < t := by unfold t; positivity
  have ub : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have m : t*(1+|L|) ≤ d := (le_div_iff₀ (by positivity : 0 < 1+|L|)).mp (min_le_right _ _)
  have b : t*L ≤ d := by linarith [mul_le_mul_of_nonneg_left (le_abs_self L) ht.le]
  linarith only [h t ht ub,mul_le_mul_of_nonneg_left b ht.le,mul_pos ht hd]

theorem variation {N V A B U : ℝ} (hn : 0 < N) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (maximal : ∀ t : ℝ, 0 < t → t < 1 → ∃ R : ℝ, R^2 = N^2 + (t^2-2*t)*A ∧
      0 ≤ V-t*B ∧ (N+V)^2 - 2*t*U ≤ (R + (V-t*B))^2) :
    0 ≤ N*U - (N+V)*(A+N*B) := by
  rw [sub_nonneg,← sub_nonpos]
  apply small_step (L := (N+V+2*B)*A + N*B^2)
  intro t ht ht'
  obtain ⟨R,eq,b,m⟩ := maximal t ht ht'
  linarith only [mul_le_mul_of_nonneg_left m hn.le,
    mul_nonneg b (sq_nonneg (N-R)),congrArg (fun z => (N+V-t*B)*z) eq,
    show 0 ≤ t^3*B*A by positivity]

variable {ι E : Type} [Fintype ι] [DecidableEq ι]
variable {μ u : State ι → ℝ} {S : Finset E} {A : E → Finset ι} {w b : E → ℝ}

def chi (a : Finset ι) (s : State ι) := ∏ i ∈ a, spin i s
def poly (S : Finset E) (A : E → Finset ι) (w : E → ℝ) (s : State ι) :=
  ∑ e ∈ S, w e * chi (A e) s
def normSq (S : Finset E) (w : E → ℝ) := ∑ e ∈ S, w e ^ 2
def N (S : Finset E) (w : E → ℝ) := √(normSq S w)
def mass (S : Finset E) (b w : E → ℝ) := ∑ e ∈ S, w e * b e
def dot (μ f g : State ι → ℝ) := mean μ fun s => f s * g s
def gap (μ : State ι → ℝ) (S : Finset E) (A : E → Finset ι) (b w : E → ℝ) :=
  moment μ (poly S A w) - (N S w + mass S b w)^2
def gain (μ : State ι → ℝ) (S : Finset E) (A : E → Finset ι) (b w : E → ℝ) (e : E) :=
  N S w * (w e * dot μ (poly S A w) (chi (A e))) -
    (N S w + mass S b w) * (w e ^ 2 + N S w * (w e * b e))

omit [Fintype ι] [DecidableEq ι] in
lemma chi_abs (a : Finset ι) (s : State ι) : |chi a s| = 1 := by
  classical
  induction a using Finset.induction_on with
  | empty => simp [chi]
  | @insert i a hi ih =>
    rw [chi,prod_insert hi,abs_mul]
    change |spin i s| * |chi a s| = _
    rw [ih]; unfold spin; split <;> norm_num

lemma N_sq (S : Finset E) (w : E → ℝ) : (N S w)^2 = normSq S w :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

lemma N_nn (S : Finset E) (w : E → ℝ) : 0 ≤ N S w := Real.sqrt_nonneg _

lemma mass_nn (hw : ∀ e ∈ S, 0 ≤ w e) (hb : ∀ e ∈ S, 0 ≤ b e) :
    0 ≤ mass S b w := sum_nonneg fun e he => mul_nonneg (hw e he) (hb e he)

lemma dot_poly (μ f : State ι → ℝ) (S : Finset E) (A : E → Finset ι) (w : E → ℝ) :
    dot μ f (poly S A w) = ∑ e ∈ S, w e * dot μ f (chi (A e)) := by
  simp only [dot,mean,poly,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => sum_congr rfl fun _ _ => by ring

lemma total_gain (μ : State ι → ℝ) (S T : Finset E) (A : E → Finset ι) (b w : E → ℝ) :
    ∑ e ∈ T, gain μ S A b w e =
      N S w * dot μ (poly S A w) (poly T A w) -
      (N S w + mass S b w) * (normSq T w + N S w * mass T b w) := by
  rw [dot_poly]
  simp only [gain,normSq,mass,mul_sum,← sum_add_distrib,← sum_sub_distrib]

theorem gap_cont (μ : State ι → ℝ) (S : Finset E) (A : E → Finset ι) (b : E → ℝ) :
    Continuous (gap μ S A b) := by
  have m (s) : Continuous (fun w => poly S A w s) :=
    continuous_finsetSum _ fun e _ => (continuous_apply e).mul continuous_const
  have a : Continuous (fun w => moment μ (poly S A w)) :=
    continuous_finsetSum _ fun s _ => continuous_const.mul ((m s).pow 2)
  have n : Continuous (N S) := Real.continuous_sqrt.comp
    (show Continuous (normSq S) from continuous_finsetSum _ fun e _ => (continuous_apply e).pow 2)
  have v : Continuous (mass S b) :=
    continuous_finsetSum _ fun e _ => (continuous_apply e).mul continuous_const
  exact a.sub ((n.add v).pow 2)

theorem N_pos_of_gap (h : 0 < gap μ S A b w) : 0 < N S w := by
  by_contra! bad
  have z := le_antisymm bad (N_nn S w)
  have eq : normSq S w = 0 := by rw [← N_sq,z]; norm_num
  have a := (sum_eq_zero_iff_of_nonneg (s := S) (f := fun e => w e ^ 2)
    (fun _ _ => sq_nonneg _)).mp eq
  have p (s) : poly S A w s = 0 := sum_eq_zero fun e he => by
    rw [show w e = 0 from by nlinarith [a e he],zero_mul]
  have m : moment μ (poly S A w) = 0 := by simp [moment,mean,p]
  rw [gap,m] at h
  linarith [sq_nonneg (N S w + mass S b w)]

private lemma perturb {f g : State ι → ℝ} {v : ℝ}
    (m : ∀ s, 0 ≤ μ s) (e : ∀ s, g s = f s - v * u s) :
    moment μ f - 2*v*dot μ f u ≤ moment μ g := by
  simp only [moment,dot,mean,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [e]
  linarith only [mul_nonneg (m s) (sq_nonneg (v*u s))]

theorem gain_nn (m : ∀ s, 0 ≤ μ s) (hb : ∀ e ∈ S, 0 ≤ b e)
    (hw : 0 ≤ w) (hn : 0 < N S w)
    (opt : ∀ y ∈ Set.Icc 0 w, gap μ S A b y ≤ gap μ S A b w)
    (e : E) (he : e ∈ S) : 0 ≤ gain μ S A b w e := by
  classical
  have we : 0 ≤ w e := hw e
  unfold gain
  apply variation hn (sq_nonneg _) (mul_nonneg we (hb e he))
  intro t ht lt
  let y : E → ℝ := fun j => if j = e then w e - t*w e else w j
  have box : y ∈ Set.Icc 0 w := by
    constructor
    · intro j
      change 0 ≤ y j
      unfold y
      split
      · nlinarith
      exact hw j
    intro j
    unfold y
    split
    · subst j; nlinarith
    exact le_rfl
  have delta (f : E → ℝ → ℝ) :
      ∑ j ∈ S, f j (y j) =
      (∑ j ∈ S, f j (w j)) + (f e (w e - t*w e) - f e (w e)) := by
    have one : (f e (w e - t*w e) - f e (w e)) =
        ∑ j ∈ S, if j = e then f j (w j - t*w j) - f j (w j) else 0 := by simp [he]
    rw [one,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases a : j = e
    · subst j; simp [y]
    simp [y,a]
  have mass_eq : mass S b y = mass S b w - t*(w e*b e) := by
    unfold mass
    rw [delta (fun j v => v*b j)]
    ring
  refine ⟨N S y,?_,?_,?_⟩
  · rw [N_sq,N_sq,normSq,normSq,delta (fun _ v => v^2)]
    ring
  · rw [← mass_eq]
    exact mass_nn (fun j _ => box.1 j) hb
  have p (s) : poly S A y s = poly S A w s - t*w e * chi (A e) s := by
    unfold poly
    rw [delta (fun j v => v * chi (A j) s)]
    ring
  have a := opt y box
  unfold gap at a
  rw [mass_eq] at a
  linarith only [a,perturb (u := chi (A e)) m p]

/-- At a positive maximum all coordinate gains are nonnegative, and the
sum of gains is the norm times the gap. -/
theorem maximum {w₀ : E → ℝ} (m : ∀ s, 0 ≤ μ s) (hb : ∀ e ∈ S, 0 ≤ b e)
    (hw : 0 ≤ w₀) (bad : 0 < gap μ S A b w₀) :
    ∃ w : E → ℝ, 0 ≤ w ∧ 0 < N S w ∧
      (∀ e ∈ S, 0 ≤ gain μ S A b w e) ∧ 0 < ∑ e ∈ S, gain μ S A b w e := by
  have mem : w₀ ∈ Set.Icc 0 w₀ := ⟨hw,le_rfl⟩
  obtain ⟨w,box,opt⟩ := isCompact_Icc.exists_isMaxOn ⟨w₀,mem⟩
    (gap_cont μ S A b).continuousOn
  have pos := bad.trans_le (opt mem)
  have hn := N_pos_of_gap pos
  refine ⟨w,box.1,hn,gain_nn m hb box.1 hn
    (fun _ hy => opt ⟨hy.1,hy.2.trans box.2⟩),?_⟩
  rw [total_gain,← N_sq]
  have eq : dot μ (poly S A w) (poly S A w) = moment μ (poly S A w) := by
    simp only [dot,moment,pow_two]
  rw [eq]
  unfold gap at pos
  linarith only [mul_pos hn pos]

end
end BollobasScott.RankFour.Full.Mix
