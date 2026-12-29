module
public import Critical.Reverse
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree
namespace Critical.Cert
variable {r n k l t : ℕ} {p : Fin r → ℝ}

def Avoid (D : Fin r → Family n) : Prop :=
  ∀ X : Fin r → PointSet n, (∀ i, X i ∈ D i) → univ.biUnion X ≠ univ

theorem avoid_slice {D : Fin r → Family (n+1)} (h : Avoid D) (m : Fin r) :
    Avoid (slice D m) := by
  intro X hx he
  let Y := fun i => if i = m then withLast (X i) else liftSet (X i)
  apply h Y
  · intro i
    by_cases g : i = m <;> simpa [Y,slice,g] using hx i
  apply eq_univ_of_forall
  intro z
  cases z using Fin.lastCases with
  | last => exact mem_biUnion.mpr ⟨m,mem_univ _,by simp [Y,withLast]⟩
  | cast j =>
    obtain ⟨i,hi,g⟩ := mem_biUnion.mp (show j ∈ univ.biUnion X by rw [he]; exact mem_univ _)
    exact mem_biUnion.mpr ⟨i,hi,by by_cases e : i = m <;> simp [Y,withLast,e,g]; simp_all⟩

theorem down_slice {D : Fin r → Family (n+1)} (d : ∀ i, Downward (D i)) (m i) :
    Downward (slice D m i) := by
  unfold slice
  split
  · exact (d i).present
  exact (d i).absent

theorem avoid_zero {D : Fin r → Family 0} (h : Avoid D) (p : Fin r → ℝ) :
    ∃ i, μ (1-p i) (D i) = 0 := by
  by_contra! e
  apply h (fun _ => ∅) _ (Subsingleton.elim _ _)
  intro i
  by_contra a
  have f : D i = ∅ := eq_empty_of_forall_notMem fun x => by rw [Subsingleton.elim x ∅]; exact a
  exact e i (by simp [f,μ])

theorem reverse_finite (hp : Parameters p) {D : Fin r → Family n} (d : ∀ i, Downward (D i))
    (h : Avoid D) (i) :
    ∏ j ∈ univ.erase i, μ (1-p j) (D j) ^ (1/(1-p i)) ≤ 1-μ (1-p i) (D i) := by
  induction n with
  | zero =>
    obtain ⟨m,e⟩ := avoid_zero h p
    by_cases b : m = i
    · subst m
      rw [e,sub_zero]
      exact prod_le_one₀ (fun j _ => rpow_nonneg (mass_mem (hp.omit j) _).1 _)
        (fun j _ => rpow_le_one (mass_mem (hp.omit j) _).1 (mass_mem (hp.omit j) _).2
          (one_div_nonneg.mpr (hp.omit i).1.le))
    rw [prod_eq_zero (mem_erase.mpr ⟨b,mem_univ m⟩) (by
      rw [e,zero_rpow (one_div_ne_zero (hp.omit i).1.ne')])]
    exact sub_nonneg.mpr (mass_mem (hp.omit i) _).2
  | succ n ih =>
    let x := fun j => μ (1-p j) (absent (D j))
    let y := fun j => μ (1-p j) (present (D j))
    have w (m) := ih (down_slice d m) (avoid_slice h m)
    have a : ∏ j ∈ univ.erase i, (x j)^(1/(1-p i)) ≤ 1-y i := by
      refine le_trans (le_of_eq (prod_congr rfl ?_)) (by simpa [slice,y] using w i)
      intro j hj
      simp [x,(mem_erase.mp hj).1]
    have b (m) (hm : m ∈ univ.erase i) :
        ∏ j ∈ univ.erase i, (if j = m then y j else x j)^(1/(1-p i)) ≤ 1-x i := by
      have g := w m
      simp only [slice,ite_eq_right (mem_erase.mp hm).1.symm] at g
      refine le_trans (le_of_eq (prod_congr rfl ?_)) g
      intro j _
      by_cases e : j = m <;> simp [e,y,x]
    have g := reverse_step hp i rfl (fun j => (mass_mem (hp.omit j) (present (D j))).1)
      (fun j => mass_mono (hp.omit j) (d j).nested)
      (sub_nonneg.mpr (mass_mem (hp.omit i) _).2) (sub_nonneg.mpr (mass_mem (hp.omit i) _).2) a b
    simp only [mass_sections,sub_sub_cancel]
    simp only [sub_sub_cancel] at g
    exact g.trans (by linarith)

theorem finite_section {P : Data r} (h : Actual p t P) {A : Fin r → PointSet k}
    (c : k-(univ.biUnion A).card < t) :
    ∃ (l : ℕ) (D : Fin r → Family l), (∀ i, Downward (D i)) ∧ Avoid D ∧
      ∀ i, P k i (A i) = μ (1-p i) (D i) := by
  obtain ⟨n,U,g,rfl⟩ := h
  let l := n+t
  obtain ⟨E,b,e⟩ := extend_actual g p (k+l) (by unfold l; omega)
  refine ⟨l,fun i => fiber (E i) (A i),?_,?_,?_⟩
  · intro i X hx Y hy
    rw [mem_fiber] at hx ⊢
    exact b.2.1 i _ hx _ (union_subset_union (Subset.refl _) (map_subset_map.mpr hy))
  · intro X hx v
    have ht : t ≤ k+l := by unfold l; omega
    have z := (cross_iff ht _).mp b.1
    simp only [dual_dual] at z
    have w := z (fun i => glue (A i) (X i)) (fun i => (mem_fiber _ _ _).mp (hx i))
    rw [glue_biUnion,glue_card,v,card_univ,Fintype.card_fin] at w
    omega
  intro i
  rw [indicator_cond (from_consistent _ _) e]; rfl

theorem section_reverse (hp : Parameters p) {P : Data r} (h : Admissible p t P)
    {A : Fin r → PointSet k} (c : k-(univ.biUnion A).card < t) (i) :
    ∏ j ∈ univ.erase i, (P k j (A j)) ^ (1/(1-p i)) ≤ 1-P k i (A i) := by
  obtain ⟨X,a,u⟩ := (limits hp t P).mp h
  have g (i) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp u k) i) (A i)
  have b := one_div_pos.mpr (hp.omit i).1
  apply le_of_tendsto_of_tendsto' (tendsto_finsetProd _ fun j _ =>
    (g j).rpow_const (Or.inr b.le)) ((g i).const_sub 1)
  intro m
  obtain ⟨l,D,d,hD,e⟩ := finite_section (a m) c
  simpa only [← e] using reverse_finite hp d hD i
end Critical.Cert
