module

public import Joined.WindowHomogeneous.Halving
public import Joined.WindowHomogeneous.LeafState

@[expose] public section

/-! The certificates of the nodes of the tree of 18.7: rows of `supp f₀` below the first groups,
the group tests from the first groups on, and the bad event of each merge. -/

open Finset Window Window.Location WindowRepairs WindowMerge
open scoped BigOperators
namespace WindowHomogeneous
noncomputable section

variable {s : HomogeneousSequence} {i : ℕ} {η δ C₀ ε : ℝ} {q m n : ℕ}

/-- The rows of `supp f₀`. -/
def leafFam (s : HomogeneousSequence) (η δ : ℝ) (i : ℕ) : Family (s.N i) :=
  open Classical in univ.filter fun X => X.card = s.d i ∧ 0 < leaf s η δ i X

theorem mem_leafFam {X : Row (s.N i)} :
    X ∈ leafFam s η δ i ↔ X.card = s.d i ∧ 0 < leaf s η δ i X := by simp [leafFam]

theorem rowsPass_iff {U : Row (s.N i)} :
    rowsPass s η δ i n U ↔ Repairable (leafFam s η δ i) (s.d i) n U 0 := by
  constructor
  · rintro ⟨R,hR,h⟩
    exact ⟨R,R,hR,fun j => ⟨mem_leafFam.mpr ⟨hR.card j,h j⟩,hR.card j⟩,by simp⟩
  · rintro ⟨R,T,hR,hT,h⟩
    refine ⟨R,hR,fun j => ?_⟩
    have h₁ : (R j \ T j).card = 0 :=
      (sum_eq_zero_iff.mp (Nat.le_zero.mp h)) j (mem_univ j)
    have h₂ : R j ⊆ T j := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h₁)
    rw [eq_of_subset_of_card_le h₂ (by rw [hR.card,(hT j).2])]
    exact (mem_leafFam.mp (hT j).1).2

theorem leafFam_closed (h : Good s i) : RightClosed (leafFam s η δ i) := by
  intro X hX x hx y hy hxy
  obtain ⟨h₁,h₂⟩ := mem_leafFam.mp hX
  have hc : (rightShift X x y).card = s.d i := by
    unfold rightShift
    rw [card_insert_of_notMem (fun h => hy (mem_erase.mp h).2),card_erase_add_one hx,h₁]
  refine mem_leafFam.mpr ⟨hc,?_⟩
  have hV : s.V i X ≤ s.V i (rightShift X x y) := score_shift_le h.scores.1 hxy hx hy
  have ht : s.test i X ≤ s.test i (rightShift X x y) :=
    h.shifted.2 X (by unfold Window.slice; exact mem_powersetCard.mpr ⟨subset_univ _,h₁⟩)
      x hx y hy hxy
  unfold leaf at h₂ ⊢
  by_cases k₁ : s.V i X < -η
  · rw [if_pos k₁] at h₂; exact absurd h₂ (lt_irrefl _)
  rw [if_neg k₁] at h₂
  rw [if_neg (by linarith)]
  by_cases k₂ : δ < s.V i (rightShift X x y)
  · rw [if_pos k₂]; exact one_pos
  · rw [if_neg k₂]
    rw [if_neg (by linarith)] at h₂
    exact h₂.trans_le ht

theorem leafFam_low {X : Row (s.N i)} (h : X ∈ leafFam s η δ i) :
    -η ≤ score (s.coeff i) X := by
  have h₁ := (mem_leafFam.mp h).2
  by_contra! h₂
  unfold leaf at h₁
  have h₃ : s.V i X < -η := h₂
  rw [if_pos h₃] at h₁
  exact lt_irrefl _ h₁

theorem leafFam_high {X : Row (s.N i)} (h : X ∈ leafFam s η δ i) (h' : X ∉ support s i) :
    δ < score (s.coeff i) X := by
  have h₁ := (mem_leafFam.mp h).2
  by_contra! h₂
  have h₃ : ¬δ < s.V i X := not_lt.mpr h₂
  unfold leaf at h₁
  rw [if_neg h₃] at h₁
  split_ifs at h₁
  · exact lt_irrefl _ h₁
  · exact h' (mem_support.mpr h₁)

/-- The certificate of a node of `n` rows. -/
def cert (s : HomogeneousSequence) (η δ C₀ ε : ℝ) (q i n : ℕ) (U : Row (s.N i)) : Prop :=
  if n < q then rowsPass s η δ i n U else groupTest s i C₀ ε q n U

theorem cert_low (h : n < q) : cert s η δ C₀ ε q i n = rowsPass s η δ i n := by
  funext U; simp [cert,h]

theorem cert_high (h : q ≤ n) : cert s η δ C₀ ε q i n = groupTest s i C₀ ε q n := by
  funext U; simp [cert,not_lt.mpr h]

theorem cert_shift (h : Good s i) : RightShift (s.coeff i) (cert s η δ C₀ ε q i n) := by
  rcases lt_or_ge n q with hn | hn
  · rw [cert_low hn]
    intro S x y hx hy hv hS
    have hm : Monotone (s.coeff i) := h.scores.1
    have hxy : x < y := lt_of_not_ge fun h' => (hm h').not_gt hv
    exact rowsPass_iff.mpr ((rowsPass_iff.mp hS).shift (leafFam_closed h) hxy hx hy)
  · rw [cert_high hn]; exact groupTest_shift h

theorem cert_bottom (hη : η ≤ 1) {U : Row (s.N i)} (h : cert s η δ C₀ ε q i n U) :
    -(n:ℝ) ≤ score (s.coeff i) U := by
  rcases lt_or_ge n q with hn | hn
  · rw [cert_low hn] at h
    obtain ⟨R,hR,h⟩ := h
    rw [hR.score_eq]
    calc -(n:ℝ) = ∑ _j : Fin n, (-1:ℝ) := by simp
      _ ≤ _ := sum_le_sum fun j _ => by
        linarith [leafFam_low (mem_leafFam.mpr ⟨hR.card j,h j⟩)]
  · rw [cert_high hn] at h; exact h.1

/-- The bad event of the merge to `n` rows. -/
def nodeBad (s : HomogeneousSequence) (δ C₀ ε : ℝ) (q i n : ℕ) (U : Row (s.N i)) : Prop :=
  if n < q then False
  else if n ≤ q+1 then (δ/2 ≤ score (s.coeff i) U ∧ score (s.coeff i) U ≤ C₀*n) ∧
    ¬Repairable (support s i) (s.d i) n U (allowed ε q n)
  else badPool s i C₀ ε q n U

theorem nodeBad_low (h : n < q) : nodeBad s δ C₀ ε q i n = fun _ => False := by
  funext U; simp [nodeBad,h]

theorem nodeBad_first (h : q ≤ n) (h' : n ≤ q+1) : nodeBad s δ C₀ ε q i n = fun U =>
    (δ/2 ≤ score (s.coeff i) U ∧ score (s.coeff i) U ≤ C₀*n) ∧
      ¬Repairable (support s i) (s.d i) n U (allowed ε q n) := by
  funext U; simp only [nodeBad,not_lt.mpr h,h',if_true,if_false]

theorem nodeBad_above (h : q+1 < n) : nodeBad s δ C₀ ε q i n = badPool s i C₀ ε q n := by
  funext U
  simp only [nodeBad,not_lt.mpr (by omega : q ≤ n),not_le.mpr h,if_false]

theorem nodeBad_score {U : Row (s.N i)} (h : nodeBad s δ C₀ ε q i n U) :
    score (s.coeff i) U ≤ C₀*n := by
  unfold nodeBad at h
  split_ifs at h
  · exact h.1.2
  · exact h.1.2

/-- **The merge of two certificates**, outside the bad event. -/
theorem cert_merge (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hqη : ((q:ℝ)+1)*η ≤ δ/2) (hC₀ : 9 ≤ C₀)
    (hq : 3 ≤ q) (hn : 2 ≤ n)
    (ha : Admissible q n) {S T : Row (s.N i)} (hST : Disjoint S T)
    (hS : cert s η δ C₀ ε q i (upHalf n) S)
    (hT : cert s η δ C₀ ε q i (loHalf n) T) :
    cert s η δ C₀ ε q i n (S ∪ T) ∨ nodeBad s δ C₀ ε q i n (S ∪ T) := by
  have hab := halves_add n
  have hnear := halves_near n
  have rows (h₁ : upHalf n < q) (h₂ : loHalf n < q) :
      Repairable (leafFam s η δ i) (s.d i) n (S ∪ T) 0 := by
    rw [cert_low h₁] at hS; rw [cert_low h₂] at hT
    have := (rowsPass_iff.mp hS).union (rowsPass_iff.mp hT) hST
    rwa [hab] at this
  by_cases h₁ : n < q
  · left
    rw [cert_low h₁]
    exact rowsPass_iff.mpr (rows (by omega) (by omega))
  rw [not_lt] at h₁
  by_cases h₂ : n ≤ q+1
  · rw [cert_high h₁,nodeBad_first h₁ h₂]
    obtain ⟨R,hR,hpos⟩ := rowsPass_iff.mpr (rows (by unfold upHalf; omega) (by unfold loHalf; omega))
    have hnq : (n:ℝ) ≤ q+1 := by exact_mod_cast h₂
    have hmη : (n:ℝ)*η ≤ δ/2 := (mul_le_mul_of_nonneg_right hnq hη).trans hqη
    rcases first_group (A := support s i) (B := leafFam s η δ i) (C₀ := C₀)
      (k := allowed ε q n) hR (fun j => mem_leafFam.mpr ⟨hR.card j,hpos j⟩) hη
      hη₁ hmη (fun X hX => leafFam_low hX) (fun X hX h => leafFam_high hX h) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨⟨h.1,h.2.1.le⟩,h.2.2⟩
  · rw [not_le] at h₂
    have hh : q ≤ upHalf n ∧ q ≤ loHalf n := by
      rcases ha with ha | ⟨j,hj⟩
      · omega
      · cases j with
        | zero => unfold Level at hj; simp at hj; omega
        | succ j => exact ⟨hj.halves.1.le,hj.halves.2.le⟩
    rw [cert_high hh.1] at hS; rw [cert_high hh.2] at hT
    rw [cert_high h₁,nodeBad_above h₂]
    have := group_merge hC₀ (by omega) (by omega) hST hS hT
    rwa [hab] at this

end
end WindowHomogeneous
