module
public import TreeSwitch.Cube
public import TreeSwitch.Reduction

@[expose] public section
namespace TreeSwitch
open Finset Module Matrix Cube
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma frozen_pairing (S : Finset V) (s t : Sign V) (x : V → ℝ)
    (h : ∀ v ∈ S, x v = 0) : pairing (freeze S s t) x = pairing s x := by
  apply sum_congr rfl
  intro v _
  by_cases e : v ∈ S
  · simp [h v e]
  simp [freeze,e]

lemma flip_detects (A : Matrix V V ℝ) (s : Sign V) (i : ℝ) (miss : ¬ Hits A s i)
    {v : V} (hv : v ∈ supportAt A i) : Hits A (flip v s) i := by
  unfold supportAt at hv
  obtain ⟨x,hx,n⟩ := (mem_filter.mp hv).2
  have z : pairing s x = 0 := by by_contra e; exact miss ⟨x,hx,e⟩
  refine ⟨x,hx,?_⟩
  change pairing (flip v s) x ≠ 0
  rw [Cube.flip,pairing_change,z]
  rcases Int.units_eq_one_or (s v) with e | e <;> simp [e] <;> intro a <;> apply n <;> linarith

theorem cube_bound (A : Matrix V V ℝ) (H : Finset ℝ) : CubeBound A H (supportAt A) := by
  intro B L I _ fail i hi del
  obtain ⟨b,low,high⟩ := del
  unfold Hits at high
  choose! x hx px using high
  choose! y hy by0 py using low
  let S := supportAt A i
  let J := touching (supportAt A) I i
  let K := if S ⊆ B then (∅ : Finset ℝ) else L
  have js : J ⊆ I.erase i := filter_subset _ _
  have ks : K ⊆ L := by unfold K; split <;> simp
  let g := fun s : Sign V => ∏ a ∈ J.disjSum K, pairing (freeze S b s) (Sum.elim x y a)
  have nz : g b ≠ 0 := by
    unfold g
    rw [prod_disjSum,freeze_self]
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun j hj => px j (js hj))
      (prod_ne_zero_iff.mpr fun l hl => py l (ks hl))
  have miss (s : Sign V) (hs : g s ≠ 0) : ¬ Hits A (freeze S b s) i := by
    intro hit
    apply fail
    have factors := prod_ne_zero_iff.mp hs
    refine ⟨freeze S b s,?_,?_⟩
    · intro l hl
      refine ⟨y l,hy l hl,by0 l hl,?_⟩
      by_cases sub : S ⊆ B
      · rw [frozen_pairing S b s _ (fun v hv => by0 l hl v (sub hv))]
        exact py l hl
      have hk : l ∈ K := by simp [K,sub,hl]
      exact factors (.inr l) (inr_mem_disjSum.mpr hk)
    intro j hj
    by_cases e : j = i
    · rwa [e]
    have a := mem_erase.mpr ⟨e,hj⟩
    refine ⟨x j,hx j a,?_⟩
    change pairing (freeze S b s) (x j) ≠ 0
    by_cases t : j ∈ J
    · exact factors (.inl j) (inl_mem_disjSum.mpr t)
    have z (v : V) (hv : v ∈ S) : x j v = 0 := by
      by_contra n
      have w : v ∈ supportAt A j := by
        unfold supportAt
        exact mem_filter.mpr ⟨mem_univ _,x j,hx j a,n⟩
      exact t (mem_filter.mpr ⟨a,v,mem_inter.mpr ⟨hv,w⟩⟩)
    rw [frozen_pairing S b s _ z]
    exact px j a
  have kill (s : Sign V) (hs : g s ≠ 0) (v : V) (hv : v ∈ S) : g (flip v s) = 0 := by
    by_contra e
    apply miss _ e
    rw [freeze_flip _ _ _ hv]
    exact flip_detects A _ _ (miss s hs) hv
  have result := low_independent (low_prod S b (J.disjSum K) (Sum.elim x y)) b nz kill
  rw [card_disjSum] at result
  by_cases sub : S ⊆ B
  · simpa [K,sub,S,J,show supportAt A i ⊆ B from sub] using result
  simpa [K,sub,S,J,show ¬supportAt A i ⊆ B from sub] using result
end TreeSwitch
