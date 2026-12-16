module

public import EK.MarksOperator
public import EK.Basic
public import EMC.MarkedCount

@[expose] public section


open Finset EMC EMC.Spec EMC.Marked
noncomputable section
namespace EK.Marks
variable {k : ℕ} {F : Family k} {i j : Point k}

private lemma apart {X Y : Finset (Point k)} (h : Disjoint X Y) (hx : 0 < X.card) :
    X ≠ Y := by
  rintro rfl
  obtain ⟨a,ha⟩ := card_pos.mp hx
  exact disjoint_left.mp h ha ha

private lemma disj {X Y s : Finset (Point k)} (hy : Y ⊆ s \ X) : Disjoint X Y :=
  disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp (hy hb)).2 ha

theorem disjoint_test (hk : 4 ≤ k) (hf : NoFour F) (hij : i ≠ j)
    {X A B C : Finset (Point k)} (hx : X ∈ layer k (ground i j)) (hX : X ∈ F)
    (ha : A ⊆ ground i j \ X) (hb : B ⊆ (ground i j \ X) \ A)
    (hc : C ⊆ ((ground i j \ X) \ A) \ B) :
    1 ≤ miss F i A + miss F j B + ind (univ \ F) C := by
  obtain ⟨hxs,hxc⟩ := mem_powersetCard.mp hx
  obtain ⟨hxi,hxj⟩ := UniformEMC.subset_pair_compl.mp hxs
  have haj := (UniformEMC.subset_pair_compl.mp (ha.trans sdiff_subset)).2
  have hbi := (UniformEMC.subset_pair_compl.mp ((hb.trans sdiff_subset).trans sdiff_subset)).1
  obtain ⟨hci,hcj⟩ := UniformEMC.subset_pair_compl.mp
    (((hc.trans sdiff_subset).trans sdiff_subset).trans sdiff_subset)
  have xa : Disjoint X (insert i A) := disjoint_insert_right.mpr ⟨hxi,disj ha⟩
  have xb : Disjoint X (insert j B) := disjoint_insert_right.mpr ⟨hxj,disj (hb.trans sdiff_subset)⟩
  have xc := disj ((hc.trans sdiff_subset).trans sdiff_subset)
  have ab : Disjoint (insert i A) (insert j B) := by
    rw [disjoint_insert_left, disjoint_insert_right]
    exact ⟨by simp [hij,hbi],haj,disj hb⟩
  have ac : Disjoint (insert i A) C := disjoint_insert_left.mpr ⟨hci,disj (hc.trans sdiff_subset)⟩
  have bc : Disjoint (insert j B) C := disjoint_insert_left.mpr ⟨hcj,disj hc⟩
  have hx0 : 0 < X.card := by omega
  have ha0 := card_pos.mpr (insert_nonempty i A)
  have hb0 := card_pos.mpr (insert_nonempty j B)
  have bad (a : insert i A ∈ F) (b : insert j B ∈ F) (c : C ∈ F) :=
    hf X hX _ a _ b _ c (apart xa hx0) (apart xb hx0) (apart xc hx0)
      (apart ab ha0) (apart ac ha0) (apart bc hb0) xa xb xc ab ac bc
  simp only [miss,ind,mem_sdiff,mem_univ,true_and]
  split_ifs <;> first | norm_num; done | tauto

private theorem triple {s : Finset (Point k)} (hs : 2*(k-1)+(k+1) ≤ s.card)
    (f g h : Finset (Point k) → ℝ)
    (p : ∀ A ∈ layer (k-1) s, ∀ B ∈ layer (k-1) (s \ A),
      ∀ C ∈ layer (k+1) ((s \ A) \ B), 1 ≤ f A + g B + h C) :
    1 ≤ avg (layer (k-1) s) f + avg (layer (k-1) s) g + avg (layer (k+1) s) h := by
  have hn : (layer (k-1) s).Nonempty := powersetCard_nonempty.mpr (by omega)
  rw [← avg_disj_marginal s (k-1) (k-1) (by omega) g,
      ← avg_disj_marginal s (k-1) (k+1) (by omega) h,← avg_add,← avg_add]
  refine le_trans (avg_const hn 1).symm.le (avg_mono ?_)
  intro A hA
  obtain ⟨has,hac⟩ := mem_powersetCard.mp hA
  have h2 : k-1+(k+1) ≤ (s \ A).card := by rw [card_sdiff_of_subset has,hac]; omega
  have hb : (layer (k-1) (s \ A)).Nonempty := powersetCard_nonempty.mpr (by omega)
  rw [← avg_disj_marginal (s \ A) (k-1) (k+1) h2 h,
    ← avg_const hb (f A),← avg_add,← avg_add]
  refine le_trans (avg_const hb 1).symm.le (avg_mono ?_)
  intro B hB
  obtain ⟨hbs,hbc⟩ := mem_powersetCard.mp hB
  have hc : (layer (k+1) ((s \ A) \ B)).Nonempty := by
    apply powersetCard_nonempty.mpr
    rw [card_sdiff_of_subset hbs,hbc]
    omega
  have hh := avg_mono (A := layer (k+1) ((s \ A) \ B)) (f := fun _ => 1)
    (g := fun C => f A + g B + h C) (p A hA B hB)
  rwa [avg_const hc, avg_add, avg_const hc] at hh

theorem partition (hk : 4 ≤ k) (hf : NoFour F) (hij : i ≠ j) :
    avg (layer k (ground i j)) (ind F) ≤
      2*dot (layer k (ground i j)) (K (k-1) (ground i j) (R F i j)) (ind F) +
      dot (layer k (ground i j)) (K (k+1) (ground i j) (ind (univ \ F))) (ind F) := by
  unfold dot K
  rw [← avg_mul_left,← avg_add]
  apply avg_mono
  intro X hx
  by_cases hX : X ∈ F
  · simp only [show ind F X = 1 by simp [ind,hX],mul_one,mean_R]
    have hs : 2*(k-1)+(k+1) ≤ (ground i j \ X).card := by
      rw [card_sdiff_of_subset (mem_powersetCard.mp hx).1,ground_card hij,(mem_powersetCard.mp hx).2]
      omega
    have hh := triple hs (miss F i) (miss F j) (ind (univ \ F))
      (fun _ ha _ hb _ hc => disjoint_test hk hf hij hx hX (mem_powersetCard.mp ha).1
        (mem_powersetCard.mp hb).1 (mem_powersetCard.mp hc).1)
    linarith only [hh]
  · simp [ind,hX]

end EK.Marks
