module
public import Loom.Covers
public import Loom.Reduction

public section
namespace Loom
open Finset

variable {r m : ℕ}

/-- Every system admits the zero lower bound, even an empty system. -/
theorem nonempty_values (r m : ℕ) : (values r m).Nonempty := by
  refine ⟨0, 0, fun _ => ∅, by simp [System], ?_⟩
  intro i y hy _
  exact sum_nonneg (fun v _ => hy v)

/-- For two or more families, either one is empty or an opposite edge
serves as a cover. In both cases r is an upper bound. -/
theorem bdd_values (r : ℕ) (hm : 2 ≤ m) : BddAbove (values r m) := by
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i,j]
  refine ⟨(r : ℝ), ?_⟩
  rintro b ⟨n, H, hs, h⟩
  by_cases he : (H j).Nonempty
  · obtain ⟨e, he⟩ := he
    simpa [hs.1 j e he] using cover_cost (h i) e (fun f hf => hs.2 i j hij f hf e he)
  · have hz := cover_cost (h j) ∅ (by simp [not_nonempty_iff_eq_empty.mp he])
    simp at hz
    exact hz.trans (Nat.cast_nonneg _)

/-- Above r−1 we can represent every feasible lower bound on one fixed
finite ground set. Pull a cover back along the embedding of the support
and give each unused vertex weight zero. -/
theorem bounded_representation (hr : 2 ≤ r) (hm : 2 ≤ m) {b : ℝ}
    (hb : (r : ℝ)-1 < b) (h : b ∈ values r m) :
    ∃ A : Fin m → Family (Fin (2*r^(r+1))), System r A ∧ ∀ i, Lower (A i) b := by
  obtain ⟨n, H, hs, h⟩ := h
  obtain ⟨P, hc, sub⟩ := reduction (by omega : 1 ≤ r) hm
    (fun i => (H i : Set (Finset (Fin n)))) hs.1 hs.2 (fun i => large_of_lower (h i) hb)
  let N := 2*r^(r+1)
  have hn : 0 < N := by unfold N; positivity
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card P ≤ Fintype.card (Fin N) by simpa [N] using hc)
  let g : Fin n → Fin N := fun v => if hv : v ∈ P then f ⟨v, hv⟩ else ⟨0, hn⟩
  have inj : Set.InjOn g (P : Set (Fin n)) := by
    intro v hv w hw he
    change v ∈ P at hv
    change w ∈ P at hw
    simp only [g, dite_eq_left hv, dite_eq_left hw] at he
    exact congrArg Subtype.val (f.injective he)
  have inj' (i) (e) (he : e ∈ H i) : Set.InjOn g (e : Set (Fin n)) :=
    inj.mono (show (e : Set (Fin n)) ⊆ P from fun _ hx => sub i e he hx)
  let A := fun i => (H i).image (fun e => e.image g)
  refine ⟨A, ⟨?_, ?_⟩, ?_⟩
  · intro i a ha
    obtain ⟨e, he, rfl⟩ := mem_image.mp ha
    exact (card_image_of_injOn (inj' i e he)).trans (hs.1 i e he)
  · intro i j hij a ha c hca
    obtain ⟨e, he, rfl⟩ := mem_image.mp ha
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hca
    obtain ⟨v, hv⟩ := hs.2 i j hij e he d hd
    obtain ⟨he', hd'⟩ := mem_inter.mp hv
    exact ⟨g v, mem_inter.mpr ⟨mem_image_of_mem _ he', mem_image_of_mem _ hd'⟩⟩
  · intro i y hy cover
    let z := fun v => if v ∈ P then y (g v) else 0
    have zn (v) : 0 ≤ z v := by unfold z; split; exact hy _; exact le_rfl
    have zc (e) (he : e ∈ H i) : 1 ≤ ∑ v ∈ e, z v := by
      have c := cover (e.image g) (mem_image_of_mem _ he)
      rw [sum_image (inj' i e he)] at c
      exact c.trans_eq (sum_congr rfl (fun v hv => (ite_eq_left (sub i e he hv)).symm))
    apply (h i z zn zc).trans
    unfold z
    rw [sum_ite_mem, univ_inter, ← sum_image inj]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => hy v)

private theorem closed_lower {n : ℕ} (A : Family (Fin n)) :
    IsClosed {b : ℝ | Lower A b} := by
  have heq : {b : ℝ | Lower A b} =
      ⋂ (y : Fin n → ℝ) (_ : ∀ v, 0 ≤ y v) (_ : ∀ e ∈ A, 1 ≤ ∑ v ∈ e, y v),
        Set.Iic (∑ v, y v) := by
    ext
    simp only [Set.mem_ofPred_eq, Lower, Set.mem_iInter, Set.mem_Iic]
  rw [heq]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_Iic

/-- A finite union of closed feasible sets contains the closure of the
values above the cutoff. Thus a supremum above the cutoff is attained. -/
theorem attainment (hr : 2 ≤ r) (hm : 2 ≤ m) (h : (r : ℝ)-1 < sSup (values r m)) :
    IsGreatest (values r m) (sSup (values r m)) := by
  let N := 2*r^(r+1)
  let S := ⋃ (A : Fin m → Family (Fin N)) (_ : System r A),
    ⋂ i, {b : ℝ | Lower (A i) b}
  have closed : IsClosed S :=
    isClosed_iUnion_of_finite fun A => isClosed_iUnion_of_finite fun _ =>
      isClosed_iInter fun i => closed_lower (A i)
  have incl : values r m ⊆ Set.Iic ((r : ℝ)-1) ∪ S := by
    intro b hb
    by_cases hle : b ≤ (r : ℝ)-1
    · exact Or.inl hle
    obtain ⟨A, hA, hall⟩ := bounded_representation hr hm (lt_of_not_ge hle) hb
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨A, hA, Set.mem_iInter.mpr hall⟩)
  have mem := closure_minimal incl (isClosed_Iic.union closed)
    (csSup_mem_closure (nonempty_values r m) (bdd_values r hm))
  have right : sSup (values r m) ∈ S := mem.resolve_left (not_le.mpr h)
  obtain ⟨A, hA, hall⟩ := Set.mem_iUnion₂.mp right
  exact ⟨⟨N, A, hA, Set.mem_iInter.mp hall⟩, fun _ hb => le_csSup (bdd_values r hm) hb⟩

end Loom
