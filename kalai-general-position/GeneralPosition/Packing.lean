module

public import GeneralPosition.Motion

@[expose] public section

open Set Function Module
namespace Cascade
variable {d r : ℕ} {X : Finset (Point d)} {x : Point d}

def Support (x : Point d) (A : Set (Point d)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → Point d) (w : I → ℝ),
    range p = A ∧ AffineIndependent ℝ p ∧ (∀ i, 0 < w i) ∧
    ∑ i, w i = 1 ∧ ∑ i, w i • p i = x

theorem Support.mem {A : Set (Point d)} (h : Support x A) : x ∈ convexHull ℝ A := by
  obtain ⟨I, inst, p, w, rfl, _, hw, ho, rfl⟩ := h
  exact (convex_convexHull ℝ _).sum_mem (fun j _ => (hw j).le) ho
    (fun j _ => subset_convexHull ℝ _ (mem_range_self j))

theorem Support.feasible {A : Set (Point d)} (h : Support x A) {z : Point d}
    (hz : z ∈ vectorSpan ℝ A) : Feasible A x z := by
  obtain ⟨I, inst, p, w, rfl, _, hw, ho, hx⟩ := h
  simpa using feasible_of_cone (z := z) p p w (fun _ => 0)
    hw ho hx (fun _ => le_rfl) (by simpa using hz)

theorem Support.size {A : Set (Point d)} (h : Support x A) :
    A.ncard = finrank ℝ (vectorSpan ℝ A) + 1 := by
  obtain ⟨I, inst, p, w, rfl, hi, _, ho, _⟩ := h
  have : Nonempty I := by
    by_contra! he
    simp at ho
  rw [ncard_range_of_injective hi.injective, Nat.card_eq_fintype_card,
    hi.finrank_vectorSpan_add_one]

structure Packing (X : Finset (Point d)) (x : Point d) (A : Fin r → Set (Point d)) : Prop where
  sub : ∀ i, A i ⊆ ↑X
  disj : Pairwise (Disjoint on A)
  supp : ∀ i, Support x (A i)

theorem exists_packing (hx : x ∈ T X r) : ∃ A : Fin r → _, Packing X x A := by
  obtain ⟨B,hs,hd,hb⟩ := hx
  have he (i) : ∃ A, A ⊆ B i ∧ Support x A := by
    obtain ⟨I, inst, p, w, hp, hi, hw, ho, he⟩ := eq_pos_convex_span_of_mem_convexHull (hb i)
    exact ⟨range p, hp, I, inst, p, w, rfl, hi, hw, ho, he⟩
  choose A hA ha using he
  exact ⟨A,fun i => (hA i).trans (hs i),
    fun i j hij => Disjoint.mono (hA i) (hA j) (hd hij),ha⟩

variable {A : Fin r → Set (Point d)}

theorem Packing.directions (h : Packing X x A)
    (hm : dimH (cell X x) = dimH (T X r)) :
    (⨅ i, vectorSpan ℝ (A i)) = vectorSpan ℝ (cell X x) := by
  apply le_antisymm
  · intro z hz
    rw [Submodule.mem_iInf] at hz
    exact no_motion hm A h.sub h.disj (fun i => (h.supp i).mem)
      (fun i => (h.supp i).feasible (hz i))
  · refine le_iInf fun i => ?_
    have hs : cell X x ⊆ convexHull ℝ (A i) := fun _ hy => hy _ (h.sub i) (h.supp i).mem
    have hh := vectorSpan_mono ℝ hs
    rwa [← direction_affineSpan, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan, direction_affineSpan] at hh

noncomputable def score (A : Fin r → Set (Point d)) : ℕ :=
  ∑ i, (r+1)^(A i).ncard

theorem best_packing (hx : x ∈ T X r) :
    ∃ A : Fin r → _, Packing X x A ∧ ∀ B : Fin r → _, Packing X x B → score B ≤ score A := by
  have hf : {A : Fin r → _ | Packing X x A}.Finite :=
    (Set.Finite.pi' (fun _ : Fin r => X.finite_toSet.powerset)).subset fun _ h => h.sub
  obtain ⟨A, ha, hm⟩ := Set.Finite.exists_maximalFor score _ hf (exists_packing hx)
  exact ⟨A,ha,fun B hb => le_of_not_gt fun h => h.not_ge (hm hb h.le)⟩

/-- If all changed rows originally have size at most s, the same holds
after replacement. One larger row would outweigh all losses combined. -/
theorem replacement_bound {B : Fin r → Set (Point d)} (h : score B ≤ score A)
    (J : Finset (Fin r)) (s : ℕ) (hold : ∀ i ∉ J, A i = B i)
    (hsize : ∀ i ∈ J, (A i).ncard ≤ s) (j : Fin r) (hj : j ∈ J) :
    (B j).ncard ≤ s := by
  classical
  unfold score at h
  rw [← Finset.sum_add_sum_compl J, ← Finset.sum_add_sum_compl J] at h
  have he : ∑ i ∈ Jᶜ, (r+1)^(A i).ncard = ∑ i ∈ Jᶜ, (r+1)^(B i).ncard :=
    Finset.sum_congr rfl fun i hi => by rw [hold i (Finset.mem_compl.mp hi)]
  rw [he] at h
  have hb := Nat.le_of_add_le_add_right h
  by_contra! hj'
  have hle : (r+1)^(s+1) ≤ r * (r+1)^s := calc
    _ ≤ (r+1)^(B j).ncard := Nat.pow_le_pow_right (by omega) hj'
    _ ≤ ∑ i ∈ J, (r+1)^(B i).ncard := Finset.single_le_sum (f := fun i => (r+1)^(B i).ncard) (fun _ _ => Nat.zero_le _) hj
    _ ≤ _ := hb
    _ ≤ ∑ _i ∈ J, (r+1)^s := Finset.sum_le_sum fun i hi =>
      Nat.pow_le_pow_right (by omega) (hsize i hi)
    _ ≤ r * (r+1)^s := by
      rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by simpa using J.card_le_univ)
  rw [pow_succ', Nat.succ_mul] at hle
  have hp : 0 < (r+1)^s := by positivity
  omega

end Cascade
