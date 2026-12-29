module
public import Critical.SupportLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree
namespace Critical.TwoRow
variable {r k : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

variable {n : ℕ} {D E : Fin r → Family n}

def Optimal (p : Fin r → ℝ) (D : Fin r → Family n) :=
  Cross 1 (fun m => dual (D m)) ∧ Face.weight p D = M p 1

theorem Optimal.pos (h : Optimal p D) (hp : Parameters p) (m) : 0 < μ (1-p m) (D m) :=
  (G_pos p).trans_le ((G_le_M hp 1).trans (h.2.ge.trans (Face.coord hp D m)))

theorem Optimal.nonempty (h : Optimal p D) (hp : Parameters p) (m) : (D m).Nonempty := by
  by_contra! z
  have u := h.pos hp m
  simp [z,μ] at u

theorem Optimal.size (h : Optimal p D) (hp : Parameters p) : 1 ≤ n := by
  choose A a using fun m => h.nonempty hp m
  exact (h.1 (fun m => (A m)ᶜ) (fun m => by simpa using a m)).trans (card_finset_fin_le _)

theorem Optimal.rigid (h : Optimal p D) (hp : Parameters p)
    (c : Cross 1 (fun m => dual (E m))) (l : ∀ m, D m ⊆ E m) : D = E := by
  have b : Face.weight p E ≤ Face.weight p D := by
    rw [h.2]
    have z := (score_le_Mn hp c).trans (Mn_le_M hp 1 n)
    simpa only [Face.weight,CrossMany.score,← mass_dual (p _),dual_dual] using z
  funext i
  by_contra e
  apply b.not_gt
  unfold Face.weight
  rw [← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ (fun m => μ (1-p m) (E m)) (mem_univ i)]
  have w := mass_strict (hp.omit i) (Finset.ssubset_iff_subset_ne.mpr ⟨l i,e⟩)
  exact mul_lt_mul_of_pos_of_nonneg' w
    (prod_le_prod₀ (fun m _ => (h.pos hp m).le) (fun m _ => mass_mono (hp.omit m) (l m)))
    (prod_pos fun m _ => h.pos hp m) ((h.pos hp i).trans w).le

theorem Optimal.bound (h : Optimal p D) (hp : Parameters p) : UnionBound (n-1) D := by
  simpa only [dual_dual] using (cross_iff (h.size hp) _).mp h.1

theorem Optimal.down (h : Optimal p D) (hp : Parameters p) (m) : Downward (D m) := by
  have g : D = fun a => EF.down (D a) := h.rigid hp
    ((Face.union_iff (h.size hp) _).mpr (h.bound hp).downward) (fun a => down_contains _)
  rw [congrFun g m]
  exact down_closed _

theorem reach_mass (h : Reachable D E) (q : ℝ) (m) : μ q (E m) = μ q (D m) := by
  induction h with
  | refl => rfl
  | next _ _ ih => exact (shift_mass _ _ _ _).trans ih

theorem reach_member (h : Reachable D E) (m) (A : PointSet n) (a : A ∈ E m) :
    ∃ B ∈ D m, B.card = A.card := by
  induction h generalizing A with
  | refl => exact ⟨A,a,rfl⟩
  | next _ _ ih =>
    obtain ⟨B,b,rfl⟩ := mem_image.mp a
    rw [card_step]
    exact ih B b

theorem Optimal.shifted (h : Optimal p D) (hp : Parameters p) :
    ∃ E, Reachable D E ∧ Canonical 1 E ∧ Face.weight p E = M p 1 := by
  obtain ⟨E,q,b⟩ := shift_exists D
  have a := q.invariants (h.bound hp) (h.down hp) (1:ℝ)
  refine ⟨E,q,⟨(Face.union_iff (h.size hp) _).mpr a.1,a.2.1,b⟩,?_⟩
  rw [← h.2]
  exact prod_congr rfl fun m _ => reach_mass q _ _
end Critical.TwoRow
