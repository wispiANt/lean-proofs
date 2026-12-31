module
public import OneSymbol.Noise
public import OneSymbol.Certificate

@[expose] public noncomputable section
namespace OneSymbol
open Finset

variable {n L : ℕ} {p : ℝ} {K : Type} [Field K]
  {E : Submodule K (Coeff K n)} {S C : Sites n}

theorem avg_count (p : ℝ) (B : Sites n) (J : Sites n → Sites n) :
    avg p (fun W => ((B ∩ J W).card : ℝ)) =
      ∑ i ∈ B, avg p (fun W => if i ∈ J W then 1 else 0) := by
  simp_rw [inter_count]
  exact avg_sum p B (fun i W => if i ∈ J W then 1 else 0)

theorem heavy_sites (hp : 0 ≤ p) (hp1 : p ≤ 1) (hl : 10 ≤ L)
    (J : Sites n → Sites n) (_hs : ∀ W, J W ⊆ C) (hj : ∀ W, (J W).card ≤ L^2) :
    ∃ H ⊆ C, H.card ≤ L^4 ∧ ∀ B ⊆ C, B.card ≤ L → Disjoint B H →
      avg p (fun W => ((B ∩ J W).card : ℝ)) ≤ 1/10 := by
  let q := fun i => avg p (fun W => if i ∈ J W then 1 else 0)
  let H := C.filter fun i => 1/(L : ℝ)^2 < q i
  have hl' : (10 : ℝ) ≤ L := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < L := by linarith
  refine ⟨H, filter_subset _ _, ?_, ?_⟩
  · have hh : (H.card : ℝ) * (1/(L : ℝ)^2) ≤ (L : ℝ)^2 := calc
      _ = ∑ _i ∈ H, 1/(L : ℝ)^2 := by simp
      _ ≤ ∑ i ∈ H, q i := sum_le_sum fun i hi => (mem_filter.mp hi).2.le
      _ = avg p (fun W => ((H ∩ J W).card : ℝ)) := (avg_count p H J).symm
      _ ≤ avg p (fun _ : Sites n => (L : ℝ)^2) := avg_mono hp hp1 fun W => by
        exact_mod_cast (card_le_card (inter_subset_right (s₁ := H))).trans (hj W)
      _ = _ := avg_const _ _
    field_simp at hh
    exact_mod_cast (show (H.card : ℝ) ≤ (L : ℝ)^4 by nlinarith)
  intro B hb hsize hd
  rw [avg_count]
  calc
    _ ≤ ∑ _i ∈ B, 1/(L : ℝ)^2 := by
      apply sum_le_sum
      intro i hi
      exact le_of_not_gt fun hg => disjoint_left.mp hd hi (mem_filter.mpr ⟨hb hi,hg⟩)
    _ = (B.card : ℝ) * (1/(L : ℝ)^2) := by simp
    _ ≤ 1/10 := by
      have : (B.card : ℝ) ≤ L := by exact_mod_cast hsize
      field_simp
      nlinarith

/-- Once T is fixed, only a small set of second samples may support an
opposing witness. The cost function depends on T and the first record. -/
def Protected (E : Submodule K (Coeff K n)) (p : ℝ) (L : ℕ) (S C H : Sites n) :=
  ∀ T : Sites n, Disjoint S T → Disjoint H T → (C ∩ T).card ≤ L →
    ∃ cost : Sites n → ℝ, (∀ W, 0 ≤ cost W) ∧ avg p cost ≤ 1/10 ∧
      ∀ W, cost W < 1 → (S ∩ W).card ≤ L →
      ∀ D, Disjoint C D → S ∩ D ⊆ W → ¬ Witness E T (T ∪ D)

theorem protect (zero : ∀ f ∈ E, ∀ g ∈ E, mulCoeff f g = 0)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hl : 10 ≤ L)
    (hd : Disjoint S C) (hw : Witness E S (S ∪ C)) :
    ∃ H ⊆ C, H.card ≤ L^4 ∧ Protected E p L S C H := by
  obtain ⟨f,hf,hfs,_,sf⟩ := hw
  choose J sub size rule using fun W : Sites n =>
    product_lemma L hfs hd (show S ∩ W ⊆ S from inter_subset_left) sf
  let J' := fun W => if (S ∩ W).card ≤ L then J W else ∅
  have hsub : ∀ W, J' W ⊆ C := by
    intro W
    unfold J'
    split
    · exact sub W
    · exact empty_subset _
  have hsize : ∀ W, (J' W).card ≤ L^2 := by
    intro W
    unfold J'
    split
    next h => simpa [sq] using (size W).trans (Nat.mul_le_mul_left L h)
    next => simp
  obtain ⟨H,hH,hcard,hprob⟩ := heavy_sites hp hp1 hl J' hsub hsize
  refine ⟨H,hH,hcard,?_⟩
  intro T hst hht hct
  have hdis : Disjoint (C ∩ T) H := hht.symm.mono_left inter_subset_right
  refine ⟨fun W => ((C ∩ T ∩ J' W).card : ℝ), fun _ => Nat.cast_nonneg _,
    hprob _ inter_subset_left hct hdis,?_⟩
  intro W hsmall hsw D hcd hsd hbad
  obtain ⟨g,hg,hgt,hhom,sg⟩ := hbad
  have hj : Disjoint (C ∩ T) (J W) := by
    simp only [J',ite_eq_left hsw] at hsmall
    have hc : (C ∩ T ∩ J W).card < 1 := by exact_mod_cast hsmall
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  exact rule W T D g hgt hhom sg hst hcd (fun i hi => mem_inter.mpr ⟨(mem_inter.mp hi).1,hsd hi⟩)
    hct hj (zero _ hf _ hg)

end OneSymbol
