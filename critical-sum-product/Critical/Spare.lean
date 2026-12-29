module
public import Critical.Cone

@[expose] public section
noncomputable section
open EF Finset CrossMany Function
namespace Critical
variable {r k l t : ℕ} {p : Fin r → ℝ} {D : Fin r → Family (k+l)}

theorem glue_move (A : PointSet k) (B : PointSet l) (x : Fin k) (y : Fin l) :
    glue (A.erase x) (insert y B) =
      insert (Fin.natAdd k y) ((glue A B).erase (Fin.castAdd l x)) := by
  ext i
  induction i using Fin.addCases with
  | left i => simp [sep]
  | right i => simp [(sep x i).symm]

theorem repeat_erase (A : Fin r → PointSet k) {i j} (ne : i ≠ j)
    {x} (hx : x ∈ A j) :
    univ.biUnion (update A i ((A i).erase x)) = univ.biUnion A := by
  ext z
  simp only [mem_biUnion,mem_univ,true_and]
  constructor
  · rintro ⟨a,h⟩
    refine ⟨a,?_⟩
    by_cases e : a = i
    · subst a; rw [update_self] at h; exact mem_of_mem_erase h
    rwa [update_of_ne e] at h
  rintro ⟨a,h⟩
  by_cases e : a = i
  · subst a
    by_cases g : z = x
    · exact ⟨j,by rwa [update_of_ne ne.symm,g]⟩
    exact ⟨i,by simp [h,g]⟩
  exact ⟨a,by rwa [update_of_ne e]⟩

theorem add_hole (B : Fin r → PointSet l) (i) (y : Fin l) :
    univ.biUnion (update B i (insert y (B i))) = insert y (univ.biUnion B) := by
  ext z
  simp only [mem_biUnion,mem_univ,true_and,mem_insert]
  constructor
  · rintro ⟨a,h⟩
    by_cases e : a = i
    · subst a; rw [update_self,mem_insert] at h; exact h.imp_right fun g => ⟨i,g⟩
    exact Or.inr ⟨a,by rwa [update_of_ne e] at h⟩
  rintro (rfl|⟨a,h⟩)
  · exact ⟨i,by simp⟩
  exact ⟨a,by by_cases e : a = i <;> simp_all⟩

theorem sum_replace {α : Type} (A : Fin r → α) (f : α → ℕ) (i) (x) :
    (∑ j, f (update A i x j)) + f (A i) = (∑ j, f (A j)) + f x := by
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase univ (fun j => f (A j)) (mem_univ i),
    update_self]
  have e : ∑ j ∈ univ.erase i, f (update A i x j) = ∑ j ∈ univ.erase i, f (A j) :=
    sum_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  rw [e]; omega

theorem spare_count (hu : UnionBound (k+l-t) D) (hr : ∀ i, Right (D i)) (ht : t ≤ k+l)
    (A : Fin r → PointSet k) (B : Fin r → PointSet l)
    (h : k - (univ.biUnion A).card < t) (g : ∀ i, glue (A i) (B i) ∈ D i) :
    (∑ i, (A i).card) + (univ.biUnion B).card ≤ k+l-t := by
  have u := hu _ g
  rw [glue_biUnion,glue_card] at u
  by_cases d : (↑(univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint A
  · rwa [← card_biUnion d]
  have dup : ∃ i j, i ≠ j ∧ ∃ x, x ∈ A i ∧ x ∈ A j := by
    by_contra! w
    exact d (fun i _ j _ ne => disjoint_left.mpr fun x a b => w i j ne x a b)
  obtain ⟨i,j,ne,x,a,b⟩ := dup
  obtain ⟨y,hy⟩ : ∃ y, y ∉ univ.biUnion B := by
    by_contra! w
    have e := card_le_card (show univ ⊆ univ.biUnion B from fun z _ => w z)
    rw [card_univ,Fintype.card_fin] at e
    omega
  let A' := update A i ((A i).erase x)
  let B' := update B i (insert y (B i))
  have g' (m) : glue (A' m) (B' m) ∈ D m := by
    by_cases e : m = i
    · subst m
      simp only [A',B',update_self,glue_move]
      apply hr i _ (g i) _ ((mem_left _ _ _).mpr a) _
      · change x.val < k+y.val; omega
      exact fun h' => hy (mem_biUnion.mpr ⟨i,mem_univ _,(mem_right _ _ _).mp h'⟩)
    simpa [A',B',e] using g m
  have h' : k - (univ.biUnion A').card < t := by rwa [show univ.biUnion A' = _ from repeat_erase A ne b]
  have f : (univ.biUnion B').card = (univ.biUnion B).card+1 := by
    unfold B'; rw [add_hole,card_insert_of_notMem hy]
  have z := spare_count hu hr ht A' B' h' g'
  have e : (∑ j, (A' j).card) + (A i).card = (∑ j, (A j).card) + ((A i).erase x).card :=
    sum_replace A card i _
  rw [card_erase_of_mem a] at e
  have := card_pos.mpr ⟨x,a⟩
  omega
termination_by l - (univ.biUnion B).card
decreasing_by
  have v := card_finset_fin_le (univ.biUnion (update B i (insert y (B i))))
  rw [add_hole,card_insert_of_notMem hy] at v ⊢
  omega

def sectionProb (p : ℝ) (U : Family (k+l)) (A : PointSet k) :=
  μ (1-p) (fiber U A)

theorem spare (hp : Parameters p) (hu : UnionBound (k+l-t) D) (hr : ∀ i, Right (D i))
    (ht : t ≤ k+l) (hl : r ≤ l) (A : Fin r → PointSet k)
    (h : k - (univ.biUnion A).card < t) (s : k+r ≤ (∑ i, (A i).card) + t) :
    Cone p (fun i => sectionProb (p i) (D i) (A i)) := by
  let U := fun i => dual (fiber (D i) (A i))
  have g : Cross r U := by
    apply (cross_iff hl U).mpr
    intro B hb
    simp only [U,dual_dual,mem_fiber] at hb
    have u := spare_count hu hr ht A B h hb
    omega
  have e (i) : μ (p i) (U i) = sectionProb (p i) (D i) (A i) := by
    unfold U; rw [← mass_dual,dual_dual]; rfl
  suffices Cone p (fun i => μ (p i) (U i)) by simpa only [e] using this
  by_cases z : ∃ i, μ (p i) (U i) = 0
  · obtain ⟨i,hi⟩ := z
    exact cone_zero hi p
  push Not at z
  have pos : 0 < score p U := prod_pos fun i _ =>
    lt_of_le_of_ne (mass_mem (hp.valid i) _).1 (z i).symm
  have P := profile_of_cross hp le_rfl hl g pos
  exact cone_real hp _ (fun i => (normal_quant hp P.interior i).symm) (P.nonpos hp)

end Critical
