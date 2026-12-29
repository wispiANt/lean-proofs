module
public import Critical.ContactCone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree MeasureTheory ProbabilityTheory
namespace Critical.Contact
variable {r t k d : ℕ} {p : Fin r → ℝ} {P : Data r} {a : ℝ}

abbrev interiorMass := Set.Ioo (0:ℝ) 1
abbrev unitMass := Set.Icc (0:ℝ) 1
def index (x : ℝ) := if x ∈ interiorMass then φ (Function.invFun Φ x) else 0
def warp (a b x : ℝ) := if x ∈ interiorMass then Φ (a * Function.invFun Φ x + b) else x

theorem inv_meas : Measurable (Function.invFun Φ) := by
  classical
  let h := Phi_cont.measurableEmbedding Phi_strict.injective
  have e : Function.invFun Φ = fun x => if x ∈ Set.range Φ then h.invFun x else Classical.arbitrary ℝ := by
    funext x
    by_cases w : x ∈ Set.range Φ
    · rw [ite_eq_left w]
      obtain ⟨y,rfl⟩ := w
      exact (Function.leftInverse_invFun Phi_strict.injective y).trans (h.leftInverse_invFun y).symm
    rw [ite_eq_right w,Function.invFun,dite_eq_right (show ¬ ∃ y, Φ y = x from w)]
  rw [e]
  exact Measurable.ite h.measurableSet_range h.measurable_invFun measurable_const

theorem index_meas : Measurable index :=
  Measurable.ite measurableSet_Ioo (phi_cont.measurable.comp inv_meas) measurable_const

theorem index_nonneg (x) : 0 ≤ index x := by
  unfold index; split
  · exact (phi_pos _).le
  exact le_rfl

theorem index_pos {x} : 0 < index x ↔ x ∈ interiorMass := by
  unfold index
  split
  · exact iff_of_true (phi_pos _) ‹_›
  exact iff_of_false (lt_irrefl _) ‹_›

theorem warp_mem (a b : ℝ) {x} (h : x ∈ unitMass) : warp a b x ∈ unitMass := by
  unfold warp
  split
  · exact Set.Ioo_subset_Icc_self (Phi_mem _)
  exact h

theorem warp_base {x : ℝ} : warp 1 0 x = x := by
  unfold warp
  split
  · rw [one_mul,add_zero,Phi_inv ‹_›]
  rfl

theorem warp_compare {b x : ℝ} (ha : 0 < a) (hx : x ∈ unitMass) (c : ℝ) :
    (Φ (a*c+b) < warp a b x ↔ Φ c < x) ∧ (warp a b x < Φ (a*c+b) ↔ x < Φ c) := by
  rcases hx.1.eq_or_lt with e|l
  · subst x
    simp [warp,interiorMass,(Phi_mem _).1,not_lt.mpr (Phi_mem _).1.le]
  rcases hx.2.eq_or_lt with e|u
  · subst x
    simp [warp,interiorMass,(Phi_mem _).2,not_lt.mpr (Phi_mem _).2.le]
  have h : x ∈ interiorMass := ⟨l,u⟩
  rw [warp,ite_eq_left h,Phi_strict.lt_iff_lt,Phi_strict.lt_iff_lt,
    add_lt_add_iff_right,add_lt_add_iff_right,mul_lt_mul_iff_right₀ ha,mul_lt_mul_iff_right₀ ha]
  exact ⟨by rw [← Phi_strict.lt_iff_lt,Phi_inv h],by rw [← Phi_strict.lt_iff_lt,Phi_inv h]⟩

theorem warp_limit {b x : ℝ} (ha : 0 < a) {y : ℕ → ℝ} (hy : ∀ n, y n ∈ unitMass)
    (l : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => warp a b (y n)) atTop (𝓝 (warp a b x)) := by
  have hx := isClosed_Icc.mem_of_tendsto l (Eventually.of_forall hy)
  have e (z : ℝ) (h : z ∈ interiorMass) : ∃ c, Φ (a*c+b) = z :=
    ⟨(Function.invFun Φ z - b)/a,by rw [mul_div_cancel₀ _ ha.ne',sub_add_cancel,Phi_inv h]⟩
  apply tendsto_order.mpr
  constructor
  · intro z hz
    by_cases f : z < 0
    · exact Eventually.of_forall fun n => f.trans_le (warp_mem _ _ (hy n)).1
    obtain ⟨u,v,w⟩ := exists_between hz
    obtain ⟨c,rfl⟩ := e u ⟨(le_of_not_gt f).trans_lt v,w.trans_le (warp_mem _ _ hx).2⟩
    exact (l.eventually (lt_mem_nhds ((warp_compare ha hx c).1.mp w))).mono fun n g =>
      v.trans ((warp_compare ha (hy n) c).1.mpr g)
  intro z hz
  by_cases f : 1 < z
  · exact Eventually.of_forall fun n => (warp_mem _ _ (hy n)).2.trans_lt f
  obtain ⟨u,v,w⟩ := exists_between hz
  obtain ⟨c,rfl⟩ := e u ⟨(warp_mem _ _ hx).1.trans_lt v,w.trans_le (le_of_not_gt f)⟩
  exact (l.eventually (gt_mem_nhds ((warp_compare ha hx c).2.mp v))).mono fun n g =>
    ((warp_compare ha (hy n) c).2.mpr g).trans w
end Critical.Contact
