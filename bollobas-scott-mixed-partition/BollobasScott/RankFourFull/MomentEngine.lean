module

public import BollobasScott.RankFourFull.Variation

@[expose] public section

namespace BollobasScott.RankFour.Full.Mix
noncomputable section
open Finset
set_option maxHeartbeats 3200000
variable {ι E : Type} [Fintype ι] [DecidableEq ι]
variable {μ u : State ι → ℝ} {S : Finset E} {A : E → Finset ι} {w b : E → ℝ}

def touch (S : Finset E) (A : E → Finset ι) (i : ι) := S.filter fun e => i ∈ A e
def rest (S : Finset E) (A : E → Finset ι) (i : ι) := S.filter fun e => i ∉ A e
def cut (A : E → Finset ι) (i : ι) := fun e => (A e).erase i
def grad (S : Finset E) (A : E → Finset ι) (w : E → ℝ) (i : ι) :=
  poly (touch S A i) (cut A i) w

variable (S A w) (i : ι)
omit [Fintype ι] in
lemma parts (f : E → ℝ) :
    (∑ e ∈ touch S A i, f e) + (∑ e ∈ rest S A i, f e) = ∑ e ∈ S, f e :=
  sum_filter_add_sum_filter_not S (fun e => i ∈ A e) f

omit [Fintype ι] in
lemma cut_eq (s : State ι) :
    poly (touch S A i) A w s = spin i s * grad S A w i s := by
  unfold grad poly cut
  rw [mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [chi,← prod_erase_mul _ _ (mem_filter.mp he).2,chi]
  ring

omit [Fintype ι] in
lemma split_poly (s : State ι) :
    poly S A w s = spin i s * grad S A w i s + poly (rest S A i) A w s := by
  rw [← cut_eq]
  exact (parts S A i (fun e => w e * chi (A e) s)).symm

omit [Fintype ι] in
lemma flip_poly (s : State ι) :
    poly S A w (flip i s) = -spin i s * grad S A w i s + poly (rest S A i) A w s := by
  have eq (a : Finset ι) (h : i ∉ a) : chi a (flip i s) = chi a s := by
    refine prod_congr rfl fun j hj => other ?_ s
    exact fun e => h (e ▸ hj)
  rw [split_poly S A w i,flip_spin]
  congr 1
  · congr 1
    unfold grad poly
    refine sum_congr rfl fun e _ => ?_
    rw [cut,eq _ (notMem_erase _ _)]
  unfold poly
  refine sum_congr rfl fun e he => ?_
  rw [eq _ (mem_filter.mp he).2]

def localCost (μ u : State ι → ℝ) (S : Finset E) (A : E → Finset ι)
    (w : E → ℝ) (i : ι) :=
  moment μ (grad S A w i) - biases (score μ u) i *
    dot μ (fun s => u s * poly (rest S A i) A w s) (grad S A w i)

private theorem single_jump (μ u : State ι → ℝ) (s : State ι) :
    jump (rates (score μ u)) (biases (score μ u)) u i s *
      (poly S A w (flip i s)^2 - poly S A w s^2) =
    2*rates (score μ u) i * ((grad S A w i s)^2 - biases (score μ u) i *
      ((u s * poly (rest S A i) A w s) * grad S A w i s) -
        poly S A w s * poly (touch S A i) A w s) := by
  rw [flip_poly,cut_eq,split_poly S A w i s,jump]
  have a := spin_sq i s
  linarith only [
    congrArg (fun z => rates (score μ u) i * grad S A w i s ^ 2 * z) a,
    congrArg (fun z => rates (score μ u) i * biases (score μ u) i * u s *
      poly (rest S A i) A w s * grad S A w i s * z) a]

theorem balance (h : Fixed u μ) :
    ∑ i, rates (score μ u) i *
      (localCost μ u S A w i - dot μ (poly S A w) (poly (touch S A i) A w)) = 0 := by
  have eq : mean μ (gen (rates (score μ u)) (biases (score μ u)) u (fun s => poly S A w s^2)) =
      2 * ∑ i, rates (score μ u) i *
        (localCost μ u S A w i - dot μ (poly S A w) (poly (touch S A i) A w)) := by
    simp only [gen,localCost,mean,moment,dot,mul_sum,← sum_sub_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun s _ => ?_
    rw [single_jump]
    ring
  rw [h.invariant] at eq
  linarith only [eq]

lemma strict_gain (u : State ι → ℝ) (ne : ∀ e ∈ S, (A e).Nonempty)
    (nn : ∀ e ∈ S, 0 ≤ gain μ S A b w e) (p : 0 < ∑ e ∈ S, gain μ S A b w e) :
    0 < ∑ i, rates (score μ u) i * ∑ e ∈ touch S A i, gain μ S A b w e := by
  have hr (i) : 0 < rates (score μ u) i := (FiniteSchedule.bounds _).1
  have nt (i) : ∀ e ∈ touch S A i, 0 ≤ gain μ S A b w e :=
    fun e he => nn e (mem_filter.mp he).1
  have a : ∃ e ∈ S, 0 < gain μ S A b w e := by
    by_contra! hh
    exact p.not_ge (sum_nonpos hh)
  obtain ⟨e,he,hg⟩ := a
  obtain ⟨i,hi⟩ := ne e he
  exact sum_pos' (fun j _ => mul_nonneg (hr j).le (sum_nonneg (nt j)))
    ⟨i,mem_univ _,mul_pos (hr i) (sum_pos' (nt i) ⟨e,mem_filter.mpr ⟨he,hi⟩,hg⟩)⟩

variable {S A w}

/-- A local upper bound yields a global L² bound. The smaller support
assumption is available only at coordinates that actually occur. -/
theorem engine (h : Fixed u μ) (ne : ∀ e ∈ S, (A e).Nonempty)
    (hb : ∀ e ∈ S, 0 ≤ b e) (hw : 0 ≤ w)
    (step : ∀ T ⊆ S, ∀ y : E → ℝ, 0 ≤ y → 0 < N T y →
      ∀ j, (touch T A j).Nonempty →
      moment μ (poly (rest T A j) A y) ≤ (N (rest T A j) y + mass (rest T A j) b y)^2 →
      N T y * localCost μ u T A y j ≤
        (N T y + mass T b y) * (normSq (touch T A j) y + N T y * mass (touch T A j) b y)) :
    moment μ (poly S A w) ≤ (N S w + mass S b w)^2 := by
  suffices ∀ T ⊆ S, ∀ y : E → ℝ, 0 ≤ y →
      moment μ (poly T A y) ≤ (N T y + mass T b y)^2 from this S le_rfl w hw
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro sub y hy
    by_contra! bad
    obtain ⟨a,ha,hn,nn,pos⟩ := maximum h.nn (fun e he => hb e (sub he)) hy
      (show 0 < gap μ T A b y from sub_pos.mpr bad)
    have p := strict_gain T A a u (fun e he => ne e (sub he)) nn pos
    have all (j) : (∑ e ∈ touch T A j, gain μ T A b a e) ≤
        -N T a * (localCost μ u T A a j -
          dot μ (poly T A a) (poly (touch T A j) A a)) := by
      rcases (touch T A j).eq_empty_or_nonempty with empty|some
      · simp [empty,localCost,grad,poly,moment,dot,mean]
      obtain ⟨e,he⟩ := some
      have smaller : rest T A j ⊂ T :=
        filter_ssubset.mpr ⟨e,(mem_filter.mp he).1,not_not.mpr (mem_filter.mp he).2⟩
      have z := step T sub a ha hn j ⟨e,he⟩ (ih _ smaller (smaller.1.trans sub) a ha)
      rw [total_gain]
      linarith only [z]
    apply p.not_ge
    rw [← mul_zero (-N T a),← balance T A a h,mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (all j) (FiniteSchedule.bounds _).1.le

end
end BollobasScott.RankFour.Full.Mix
