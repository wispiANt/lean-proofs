module
public import Critical.HeadEquality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree
namespace Critical.TwoRow
variable {r k : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

variable {l : ℕ}

theorem initial_inter {S : PointSet (k+l)} (h : ∀ a, a ∈ S ↔ a.val < k)
    (A : PointSet k) (B : PointSet l) : glue A B ∩ S = glue A ∅ := by
  ext a
  induction a using Fin.addCases with
  | left i => simp [h]
  | right i => simp [h]

theorem compl_glue (A : PointSet k) (B : PointSet l) :
    (glue A B)ᶜ = glue Aᶜ Bᶜ := by
  ext a
  induction a using Fin.addCases <;> simp

theorem reduce_level (ne : i ≠ j) (b : Admissible p 1 P)
    (h : P (k+l) = indicator (roundedTuple i j (P (k+l) i)))
    (z : (strong (P (k+l) i)).card = k) :
    ∃ D : Family k, Downward D ∧ P k = indicator (One.paired i j D) := by
  let f := P (k+l) i
  let D : Family k := univ.filter fun A => 1/2 ≤ f (glue A (∅ : PointSet l))
  have d : Downward D := by
    intro A a B e
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp a).2.trans
      ((b.order _).1 i (union_subset_union (map_subset_map.mpr e) (Subset.refl _)))⟩
  have g (a) : a ∈ strong f ↔ a.val < k := (strong_initial (b.order _) i a).trans (by rw [z])
  have w (A : PointSet k) (B : PointSet l) : glue A B ∈ (strong f)ᶜ.powerset ↔ A = ∅ := by
    rw [mem_powerset]
    constructor
    · intro q
      exact eq_empty_of_forall_notMem fun x hx =>
        mem_compl.mp (q ((mem_left _ _ _).mpr hx)) ((g _).mpr x.isLt)
    rintro rfl a
    induction a using Fin.addCases <;> simp [g]
  have y (a) (A : PointSet k) (B : PointSet l) :
      P (k+l) a (glue A B) = indicator (One.paired i j D) a A := by
    conv_lhs => rw [h]
    change indicator (roundedTuple i j f) _ _ = _
    by_cases e : a = i
    · simp [indicator,roundedTuple,e,One.paired,rounded,initial_inter g,D]
    by_cases u : a = j
    · simp [indicator,roundedTuple,u,ne.symm,One.paired,One.partner,compl_glue,
        rounded,initial_inter g,D]
    simp [indicator,roundedTuple,e,u,One.paired,w]
  refine ⟨D,d,?_⟩
  funext a A
  rw [b.law.cond l]
  simp_rw [y]
  exact mean_const _ _

theorem level_winner (hp : Parameters p) (ne : i ≠ j) (b : Admissible p 1 P)
    (m : root P = M p 1) (h : P k = indicator (roundedTuple i j (P k i))) :
    ∃ s ≤ k, 1 ≤ s ∧ ∃ D : Family s, Winner p i j D ∧ P s = indicator (One.paired i j D) := by
  have q := card_finset_fin_le (strong (P k i))
  generalize z : (strong (P k i)).card = s at q
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le q
  obtain ⟨D,d,f⟩ := reduce_level ne b h z
  have c : 1 ≤ s := by
    by_contra! y
    have a : s = 0 := by omega
    subst s
    apply no_cover hp b (fun _ => (∅ : PointSet 0)) (by omega)
    intro x
    have v : 0 < P 0 x ∅ := ((G_pos p).trans_le ((G_le_M hp 1).trans m.ge)).trans_le
      (Cert.prod_coord (x := fun a => P 0 a ∅) (fun _ => b.cube.1 _ _ _) (fun _ => b.cube.2 _ _ _) x)
    rw [f,indicator] at v ⊢
    split_ifs at * <;> linarith
  refine ⟨s,by omega,c,D,⟨d,?_⟩,f⟩
  rw [← m,root,CrossMany.score]
  apply prod_congr rfl
  intro x _
  rw [← mass_dual,dual_dual,indicator_base b.law f]
end Critical.TwoRow
