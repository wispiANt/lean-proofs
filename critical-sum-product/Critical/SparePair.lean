module
public import Critical.ForceCost
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Critical.Cert
namespace Critical.TwoRow
variable {r k l : ℕ} {p : Fin r → ℝ} {i j : Fin r} {D : Fin r → Family (k+l)}

def forcedHead (k : ℕ) (i j m : Fin r) : PointSet k := if m=i ∨ m=j then univ else ∅

theorem forced_cone (hp : Parameters p) (ne : i ≠ j) (h : Avoid D) (u : ∀ m, Right (D m))
    (y : k = r-1 ∨ l = 0) :
    Cone p (fun m => sectionProb (p m) (D m) (forcedHead k i j m)) := by
  let A := forcedHead k i j
  have a : k-(univ.biUnion A).card < 1 := by
    have v : univ.biUnion A = univ := eq_univ_of_forall fun z =>
      mem_biUnion.mpr ⟨i,mem_univ _,by simp [A,forcedHead]⟩
    simp [v]
  have b : k+k ≤ ∑ m, (A m).card := by
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ (mem_erase.mpr ⟨ne.symm,mem_univ j⟩)]
    simp [A,forcedHead]
  have hu : UnionBound (k+l-1) D := by
    intro X hx
    have z := card_lt_card (show univ.biUnion X ⊂ univ from
      Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,h X hx⟩)
    rw [card_univ,Fintype.card_fin] at z
    omega
  by_cases f : ∃ m, sectionProb (p m) (D m) (A m) = 0
  · obtain ⟨m,hm⟩ := f
    exact cone_zero hm p
  push Not at f
  have e (m) : (fiber (D m) (A m)).Nonempty := by
    by_contra w
    apply f m
    simp [sectionProb,not_nonempty_iff_eq_empty.mp w,μ]
  choose B z using e
  have g (m) := (mem_fiber _ _ _).mp (z m)
  have w := card_lt_card (show univ.biUnion (fun m => glue (A m) (B m)) ⊂ univ from
    Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,h _ g⟩)
  rw [card_univ,Fintype.card_fin,glue_biUnion,glue_card] at w
  have t : 1 ≤ k+l := by omega
  have v := spare_count hu u t A B a g
  have hr := hp.rows
  exact spare hp hu u t (by omega) A a (by omega)

theorem forced_pair (hp : Parameters p) (hr : 3 ≤ r) (ne : i ≠ j) (h : Avoid D)
    (u : ∀ m, Right (D m)) (d : ∀ m, Downward (D m)) (y : k = r-1 ∨ l = 0)
    {α ε : ℝ} (s : Small α ε) (e : p j = 1-p i+ε) (hx : 1-p i ∈ Set.Icc α (1/2:ℝ))
    (z : failures p (One.rest i j) D ≤ √ε) :
    let a := μ (1-p i) (fiber (D i) (univ : PointSet k))
    let b := μ (1-p j) (fiber (D j) (univ : PointSet k))
    β ε*H (scale ε) (minor a)/2880 ≤ 1-a-b+2*failures p (One.rest i j) D^2 := by
  let X := fun m => sectionProb (p m) (D m) (forcedHead k i j m)
  have w (m) (hm : m ∈ One.rest i j) : 1-failures p (One.rest i j) D ≤ X m := by
    have l : 1-μ (1-p m) (D m) ≤ failures p (One.rest i j) D :=
      single_le_sum (f := fun a => 1-μ (1-p a) (D a))
        (fun a _ => sub_nonneg.mpr (mass_mem (hp.omit a) _).2) hm
    simp only [X,sectionProb,forcedHead,(mem_erase.mp hm).1,(mem_erase.mp (mem_erase.mp hm).2).1,
      or_self,ite_false]
    exact (by linarith : 1-failures p (One.rest i j) D ≤ μ (1-p m) (D m)).trans
      (fiber_bounds (hp.omit m) (d m)).2
  have m := cone_gap hp hr ne e hx s (fail_nonneg hp _ _) z
    (fun m => mass_mem (hp.omit m) _) w (forced_cone hp ne h u y)
  simpa [X,forcedHead,sectionProb] using m
end Critical.TwoRow
