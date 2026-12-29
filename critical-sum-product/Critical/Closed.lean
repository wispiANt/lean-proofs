module
public import Critical.Tree

@[expose] public section
noncomputable section
open EF Finset CrossMany Filter Topology
namespace Critical.Tree
variable {r n k l t : ℕ} {p : Fin r → ℝ} {P : Data r}

theorem admissible_compact (p : Fin r → ℝ) (t : ℕ) :
    IsCompact {P : Data r | Admissible p t P} := by
  refine isCompact_Icc.of_isClosed_subset (s := Set.Icc 0 1) ?_ (fun _ h => h.cube)
  apply IsSeqClosed.isClosed
  intro X Y hX h
  have e k i A : Tendsto (fun j => X j k i A) atTop (𝓝 (Y k i A)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h k) i) A
  refine ⟨isClosed_Icc.mem_of_tendsto h (Eventually.of_forall fun j => (hX j).cube),?_,?_,?_⟩
  · intro k
    constructor
    · intro i A B ab
      exact le_of_tendsto_of_tendsto' (e k i B) (e k i A) (fun j => ((hX j).order k).1 i ab)
    intro i A x a z u v
    exact le_of_tendsto_of_tendsto' (e k i A) (e k i _) (fun j => ((hX j).order k).2 i A x a z u v)
  · intro k
    funext i A
    apply tendsto_nhds_unique (e k i A)
    apply (((e (k+1) i (liftSet A)).const_mul (p i)).add
      ((e (k+1) i (withLast A)).const_mul (1-p i))).congr'
    exact Eventually.of_forall fun j => (congrFun (congrFun ((hX j).law k) i) A).symm
  intro k A a b c g
  have ev : ∀ᶠ j in atTop, ∀ i, normalMass (p i) (c i) < X j k i (A i) :=
    eventually_all.mpr fun i => (e k i (A i)).eventually (lt_mem_nhds (g i))
  obtain ⟨j,hj⟩ := ev.exists
  exact (hX j).spareTest k A a b c hj

theorem root_cont (r : ℕ) : Continuous (root (r := r)) := by unfold root; fun_prop

def indicator (D : Fin r → Family n) : Cells r n := fun i A => if A ∈ D i then 1 else 0

def Canonical (t : ℕ) (D : Fin r → Family n) : Prop :=
  Cross t (fun i => dual (D i)) ∧ (∀ i, Downward (D i)) ∧ ∀ i, Right (D i)

def Actual (p : Fin r → ℝ) (t : ℕ) (P : Data r) : Prop :=
  ∃ (n : ℕ) (D : Fin r → Family n), Canonical t D ∧ P = fromLevel p (indicator D)

theorem indicator_cond (h : Consistent p P) {D : Fin r → Family (k+l)}
    (e : P (k+l) = indicator D) : P k = sections (k := k) p D := by
  funext i A
  rw [h.cond l i A,e]
  simp [avg,sections,sectionProb,μ,fiber,indicator,atomMass,mul_ite,← sum_filter]

theorem indicator_base (h : Consistent p P) {D : Fin r → Family n}
    (e : P n = indicator D) (i) : P 0 i ∅ = μ (1-p i) (D i) := by
  rw [h.base n i,e]
  simp [avg,μ,indicator,atomMass,mul_ite]

theorem shift_head (A : PointSet k) (B : PointSet l) (x y : Fin k) :
    glue (move x y A) B = move (Fin.castAdd l x) (Fin.castAdd l y) (glue A B) := by
  ext i
  induction i using Fin.addCases with
  | left i => simp [move]
  | right i => simp [move,(sep y i).symm,(sep x i).symm]

theorem section_ordered (hp : Parameters p) {D : Fin r → Family (k+l)} (h : Canonical t D) :
    Ordered (sections (k := k) p D) := by
  refine ⟨sections_down hp h.2.1,?_⟩
  intro i A x hx z e f
  unfold sections sectionProb
  apply mass_mono (hp.omit i)
  intro B b
  rw [mem_fiber] at b ⊢
  rw [shift_head]
  exact h.2.2 i _ b _ ((mem_left _ _ _).mpr hx) _ e (fun a => f ((mem_left _ _ _).mp a))

end Critical.Tree
