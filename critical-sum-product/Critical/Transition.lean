module
public import Critical.Pivotal
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset CrossMany Filter Topology
namespace Critical
variable {r t : ℕ} {p x : Fin r → ℝ}

theorem Cone.optimal (hp : Parameters p) (h : Cone p x) (m : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) :
    (∏ i, x i) ≤ G p ∧ ((∏ i, x i) = G p →
      ∃ c : Fin r → ℝ, (∑ i, c i) = 0 ∧ gaussian p c = G p ∧ ∀ i, x i = normalMass (p i) (c i)) := by
  by_cases z : ∃ i, x i = 0
  · obtain ⟨i,e⟩ := z
    rw [prod_eq_zero (mem_univ i) e]
    exact ⟨(G_pos p).le,fun g => ((G_pos p).ne g).elim⟩
  push Not at z
  have b := h.interior hp (fun i => (m i).1.lt_of_ne (z i).symm) (fun i => (m i).2)
  have e : gaussian p (quant p x) = ∏ i, x i := prod_congr rfl fun i _ => normal_quant hp b i
  rcases (h.total hp b).eq_or_lt with s|s
  · exact ⟨e.ge.trans (gaussian_le_G s p),fun a => ⟨_,s,e.trans a,fun i => (normal_quant hp b i).symm⟩⟩
  have a := e.ge.trans_lt (gaussian_lt hp s)
  exact ⟨a.le,fun g => (a.ne g).elim⟩

theorem affine_prod (x y : Fin r → ℝ) (l : ∀ i, 0 ≤ y i) (u : ∀ i, y i ≤ x i)
    {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (s : Finset (Fin r)) :
    ∏ i ∈ s, ((1-a)*x i + a*y i) ≤ (1-a)*(∏ i ∈ s, x i) + a*(∏ i ∈ s, y i) := by
  have b := sub_nonneg.mpr ha.2
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,prod_insert hi]
    have w := mul_le_mul_of_nonneg_left ih
      (add_nonneg (mul_nonneg b ((l i).trans (u i))) (mul_nonneg ha.1 (l i)))
    have g := prod_le_prod₀ (s := s) (fun j _ => l j) (fun j _ => u j)
    linarith only [w,mul_nonneg (mul_nonneg ha.1 b) (mul_nonneg (sub_nonneg.mpr (u i)) (sub_nonneg.mpr g))]

namespace Tree
variable {P : Data r}

theorem empty_bound_actual (hp : Parameters p) (a : Actual p (t+1) P) :
    ∏ i, P 1 i ∅ ≤ M p t := by
  obtain ⟨n,D,h,rfl⟩ := a
  let l := n+t
  obtain ⟨E,g,e⟩ := extend_actual h p (1+l) (by unfold l; omega)
  let U := fun i => fiber (E i) (∅ : PointSet 1)
  have ht : t ≤ l := Nat.le_add_left _ _
  have b := (cross_iff (show t+1 ≤ 1+l by omega) _).mp g.1
  simp only [dual_dual] at b
  have u : Cross t (fun i => dual (U i)) := by
    rw [cross_iff ht]
    simp only [dual_dual]
    intro B hb
    have z := b (fun i => glue ∅ (B i)) (fun i => (mem_fiber _ _ _).mp (hb i))
    rw [glue_biUnion,glue_card] at z
    omega
  have w := (score_le_Mn hp u).trans (Mn_le_M hp t l)
  rw [indicator_cond (from_consistent _ _) e]
  simpa only [score,← mass_dual (p _),dual_dual,U,sections,sectionProb] using w

theorem empty_bound (hp : Parameters p) (h : Admissible p (t+1) P) :
    ∏ i, P 1 i ∅ ≤ M p t := by
  obtain ⟨X,g,u⟩ := (limits hp _ _).mp h
  have c : Continuous (fun Q : Data r => ∏ i, Q 1 i ∅) := by fun_prop
  exact le_of_tendsto ((c.tendsto _).comp u)
    (Eventually.of_forall fun j => empty_bound_actual hp (g j))

theorem full_bound (hp : Parameters p) (h : Admissible p (t+1) P) :
    Cone p (fun i => P 1 i univ) := by
  have : Nonempty (Fin r) := ⟨⟨0,by have := hp.rows; omega⟩⟩
  apply h.spareTest
  · simp
  simp; omega

theorem first_split (h : Consistent p P) (i) :
    P 0 i ∅ = p i * P 1 i ∅ + (1-p i)*P 1 i univ := by
  have e : withLast (∅ : PointSet 0) = univ := by
    ext j; simp [withLast,liftSet]
  rw [h 0,combine,e]; simp [liftSet]
end Tree

open Critical.Tree

theorem contraction (hp : Parameters p) (t : ℕ) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (l : ∀ i, a ≤ 1-p i) :
    M p (t+1)-G p ≤ (1-a)*(M p t-G p) := by
  obtain ⟨P,h,e,_⟩ := compact_max hp (t+1)
  let x := fun i => P 1 i ∅
  let y := fun i => P 1 i univ
  have u (i) : y i ≤ x i := (h.order 1).1 i (empty_subset _)
  have g : root P ≤ ∏ i, ((1-a)*x i+a*y i) := by
    apply prod_le_prod₀ (fun i _ => show 0 ≤ P 0 i ∅ from h.cube.1 _ _ _)
    intro i _
    rw [first_split h.law]
    change p i*x i+(1-p i)*y i ≤ _
    linarith [mul_nonneg (sub_nonneg.mpr (l i)) (sub_nonneg.mpr (u i))]
  have d : ∏ i, y i ≤ G p :=
    ((full_bound hp h).optimal hp (fun _ => ⟨h.cube.1 _ _ _,h.cube.2 _ _ _⟩)).1
  have w : ∏ i, x i ≤ M p t := empty_bound hp h
  have z := (g.trans (affine_prod x y (fun i => h.cube.1 _ _ _) u ha univ)).trans
    (add_le_add (mul_le_mul_of_nonneg_left w (sub_nonneg.mpr ha.2)) (mul_le_mul_of_nonneg_left d ha.1))
  rw [e] at z
  linarith
end Critical
