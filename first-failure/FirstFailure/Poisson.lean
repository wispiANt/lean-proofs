module
public import FirstFailure.Signed

@[expose] public section

/-! Endpoint root and finite perturbation of the Poisson probabilities. -/
open Real Filter Finset
open scoped Topology
noncomputable section
namespace FirstFailure

def poly (s : ℕ) (a : ℝ) := ∑ i ∈ range (s+1), (s+a)^i / i.factorial

lemma Fpoly (s : ℕ) (a : ℝ) : F s a = exp (-(s+a))*poly s a := rfl

lemma endpoint (s : ℕ) (a : ℝ) : F 0 a = exp (-(s+a))*exp s := by
  rw [Fzero, ← exp_add]
  congr 1
  ring

lemma polyContinuous (s : ℕ) : Continuous (poly s) := by unfold poly; fun_prop

lemma polyStrict {s : ℕ} (hs : 0 < s) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    poly s a < poly s b := by
  apply sum_lt_sum
  · exact fun i _ => div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) i) (by positivity)
  exact ⟨1,mem_range.mpr (by omega),by simp [hab]⟩

lemma root_exists {h : ℕ} (hh : 0 < h) : ∃ a > 0, poly h a = exp h := by
  have l : poly h 0 < exp h := by
    unfold poly
    rw [add_zero, ← (series h).tsum_eq]
    refine lt_of_lt_of_le ?_ ((series h).summable.sum_le_tsum (range (h+1+1))
      (fun i _ => by positivity))
    rw [sum_range_succ _ (h+1)]
    exact lt_add_of_pos_right _ (by positivity)
  have r : exp h ≤ poly h (exp h) := by
    unfold poly
    refine le_trans ?_ (single_le_sum (fun i _ => by positivity) (mem_range.mpr
      (show 1 < h+1 by omega)))
    simp
  obtain ⟨a,ha,e⟩ := intermediate_value_Icc (exp_pos (h : ℝ)).le
    (polyContinuous h).continuousOn (show exp h ∈ Set.Icc _ _ from ⟨l.le,r⟩)
  exact ⟨a,ha.1.lt_of_ne (by rintro rfl; linarith),e⟩

def Wins (h : ℕ) (v : ℕ → ℝ) : Prop :=
  (∀ s : ℕ, 1 ≤ s → s < h → v s < v 0) ∧ v 0 < v h

lemma beforeEventually {α : Type} {l : Filter α} {v : ℕ → ℝ} {h : ℕ}
    (f : ℕ → α → ℝ) (hf : ∀ s, Tendsto (f s) l (𝓝 (v s)))
    (hv : ∀ s : ℕ, 1 ≤ s → s < h → v s < v 0) :
    ∀ᶠ x in l, ∀ s : ℕ, 1 ≤ s → s < h → f s x < f 0 x := by
  have e : ∀ᶠ x in l, ∀ s ∈ Set.Ioo 0 h, f s x < f 0 x :=
    (eventually_all_finite (Set.finite_Ioo 0 h)).mpr fun s hs =>
      (hf s).eventually_lt (hf 0) (hv s hs.1 hs.2)
  exact e.mono fun _ he s l r => he s ⟨l,r⟩

lemma winsEventually {α : Type} {l : Filter α} {v : ℕ → ℝ} {h : ℕ}
    (f : ℕ → α → ℝ) (hf : ∀ s, Tendsto (f s) l (𝓝 (v s))) (hv : Wins h v) :
    ∀ᶠ x in l, Wins h (fun s => f s x) :=
  (beforeEventually f hf hv.1).and ((hf 0).eventually_lt (hf h) hv.2)

theorem poisson {h : ℕ} (hh : 2 ≤ h) : ∃ a > 0, Wins h (fun s => F s a) := by
  have hp : 0 < h := by omega
  obtain ⟨a,ha,e⟩ := root_exists hp
  have eq : F h a = F 0 a := by rw [Fpoly,e,endpoint h a]
  have hc (s : ℕ) : Continuous (F s) := by
    simp_rw [show F s = fun x => exp (-(s+x))*poly s x from rfl]
    exact Continuous.mul (by fun_prop) (polyContinuous s)
  have q := beforeEventually (v := fun s => F s a) F (l := 𝓝[>] a)
    (fun s => (hc s).continuousAt.continuousWithinAt)
    (fun _ hs sh => before_root ha hs sh eq)
  obtain ⟨b,hb,hq⟩ := (Eventually.and eventually_mem_nhdsWithin q).exists
  refine ⟨b,ha.trans hb,hq,?_⟩
  change F 0 b < F h b
  rw [endpoint h b,Fpoly,← e]
  exact mul_lt_mul_of_pos_left (polyStrict hp ha.le hb) (exp_pos _)

end FirstFailure
