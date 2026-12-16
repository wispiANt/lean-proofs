module

public import EMC.Basic
public import EMC.Exchange

@[expose] public section

/-!
# Families on exactly three blocks

Average over ordered partitions into equal rows. At equality the missing sets intersect.
One exchange between a missing set and a member then determines the whole family.
-/

open Finset

namespace EMC

variable {n k : ℕ} {G : Finset (Finset (Fin n))}

namespace Diagonal

private def hit (G : Finset (Finset (Fin n))) (X : Finset (Fin n)) : ℕ :=
  if X ∈ G then 1 else 0

private lemma first_sum (hn : n = 3*k) (f : Finset (Fin n) → ℕ) :
    (∑ X ∈ univ.powersetCard k, ∑ _Y ∈ Xᶜ.powersetCard k, f X) =
      (2*k).choose k * ∑ X ∈ univ.powersetCard k, f X := by
  rw [mul_sum]
  refine sum_congr rfl fun X hX => ?_
  rw [sum_const, smul_eq_mul, card_powersetCard, card_compl, Fintype.card_fin,
    (mem_powersetCard.mp hX).2, show n - k = 2*k by omega]

private lemma second_sum (f : Finset (Fin n) → ℕ) :
    (∑ X ∈ (univ : Finset (Fin n)).powersetCard k, ∑ Y ∈ Xᶜ.powersetCard k, f Y) =
      ∑ X ∈ univ.powersetCard k, ∑ _Y ∈ Xᶜ.powersetCard k, f X := by
  have hd (X : Finset (Fin n)) :
      Xᶜ.powersetCard k = (univ.powersetCard k).filter (fun Y => Disjoint X Y) := by
    ext Y
    simp [subset_compl_iff_disjoint_left, and_comm]
  simp_rw [hd, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
  simp only [disjoint_comm (a := Y) (b := X)]

private lemma third_sum (hn : n = 3*k) (f : Finset (Fin n) → ℕ) :
    (∑ X ∈ (univ : Finset (Fin n)).powersetCard k, ∑ Y ∈ Xᶜ.powersetCard k, f (Xᶜ \ Y)) =
      ∑ X ∈ (univ : Finset (Fin n)).powersetCard k, ∑ Y ∈ Xᶜ.powersetCard k, f Y := by
  refine sum_congr rfl fun X hX => ?_
  have hm (Y) (hY : Y ∈ Xᶜ.powersetCard k) : Xᶜ \ Y ∈ Xᶜ.powersetCard k := by
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hY
    refine mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩
    rw [card_sdiff_of_subset hs, card_compl, Fintype.card_fin, (mem_powersetCard.mp hX).2, hc]
    omega
  have hi (Y) (hY : Y ∈ Xᶜ.powersetCard k) : Xᶜ \ (Xᶜ \ Y) = Y :=
    Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hY).1
  exact sum_bij' (fun Y _ => Xᶜ \ Y) (fun Y _ => Xᶜ \ Y) hm hm hi hi (fun _ _ => rfl)

private lemma ratio (hn : n = 3*k) (hk : 1 ≤ k) :
    3 * (3*k-1).choose k = 2 * n.choose k := by
  have h := Nat.choose_mul_succ_eq (3*k-1) k
  rw [show 3*k-1+1 = n by omega, show n-k = 2*k by omega] at h
  rw [hn] at h ⊢
  apply Nat.eq_of_mul_eq_mul_right hk
  convert h using 1 <;> ring

private def score (G : Finset (Finset (Fin n))) (X Y : Finset (Fin n)) : ℕ :=
  hit G X + hit G Y + hit G (Xᶜ \ Y)

private lemma score_le (hG : NoThree G) (X Y : Finset (Fin n)) (hY : Y ⊆ Xᶜ) :
    score G X Y ≤ 2 := by
  have hXY := subset_compl_iff_disjoint_left.mp hY
  have hXZ : Disjoint X (Xᶜ \ Y) := subset_compl_iff_disjoint_left.mp sdiff_subset
  have hYZ : Disjoint Y (Xᶜ \ Y) := disjoint_left.mpr fun _ hm hs => (mem_sdiff.mp hs).2 hm
  unfold score hit
  split_ifs with hx hy hz <;> first | decide | exact (hG ⟨X,hx,Y,hy,_,hz,hXY,hXZ,hYZ⟩).elim

private lemma count (hn : n = 3*k) (hk : 1 ≤ k) (hu : ∀ X ∈ G, X.card = k)
    (hG : NoThree G) :
    G.card ≤ (3*k-1).choose k ∧
    (G.card = (3*k-1).choose k → ∀ X Y : Finset (Fin n), X.card = k → Y.card = k →
      Disjoint X Y → score G X Y = 2) := by
  let L := (univ : Finset (Fin n)).powersetCard k
  let F (X : Finset (Fin n)) := ∑ Y ∈ Xᶜ.powersetCard k, score G X Y
  let T (X : Finset (Fin n)) := ∑ _Y ∈ Xᶜ.powersetCard k, (2 : ℕ)
  have hs (X : Finset (Fin n)) (Y) (hY : Y ∈ Xᶜ.powersetCard k) : score G X Y ≤ 2 :=
    score_le hG X Y (mem_powersetCard.mp hY).1
  have hFT (X) (_hX : X ∈ L) : F X ≤ T X := sum_le_sum (hs X)
  have hc : (∑ X ∈ L, hit G X) = G.card := by
    have he : L.filter (fun X => X ∈ G) = G := by
      ext X
      exact ⟨fun h => (mem_filter.mp h).2,
        fun h => mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hu X h⟩, h⟩⟩
    simp only [hit, ← sum_filter, he, sum_const, smul_eq_mul, mul_one]
  have hF : (∑ X ∈ L, F X) = ((2*k).choose k * 3) * G.card := by
    unfold F score L
    simp only [sum_add_distrib]
    rw [third_sum hn, second_sum, first_sum hn, hc]
    ring
  have hT : (∑ X ∈ L, T X) = ((2*k).choose k * 3) * (3*k-1).choose k := by
    unfold T L
    rw [first_sum hn (fun _ => 2), sum_const, smul_eq_mul, card_powersetCard, card_univ,
      Fintype.card_fin, mul_assoc _ 3, ratio hn hk]
    ring
  constructor
  · have h := sum_le_sum hFT
    rw [hF, hT] at h
    exact Nat.le_of_mul_le_mul_left h (Nat.mul_pos (Nat.choose_pos (by omega)) (by decide))
  intro he X Y cx cy hd
  have hX : X ∈ L := mem_powersetCard.mpr ⟨subset_univ _, cx⟩
  have hY : Y ∈ Xᶜ.powersetCard k :=
    mem_powersetCard.mpr ⟨subset_compl_iff_disjoint_left.mpr hd, cy⟩
  have ht := (sum_eq_sum_iff_of_le hFT).mp (by rw [hF, hT, he]) X hX
  exact (sum_eq_sum_iff_of_le (hs X)).mp ht Y hY

end Diagonal

/-- Averaging over partitions bounds the family by the size of the clique. -/
theorem diagonal_le (hn : n = 3*k) (hk : 1 ≤ k) (hu : ∀ X ∈ G, X.card = k)
    (hG : NoThree G) : G.card ≤ (3*k-1).choose k :=
  (Diagonal.count hn hk hu hG).1

/-- The size of a complete layer avoiding one point. -/
theorem diagonal_card (i : Fin n) (k : ℕ) :
    ((univ.powersetCard k).filter (fun X => i ∉ X)).card = (n-1).choose k := by
  have he : (univ.powersetCard k).filter (fun X => i ∉ X) =
      ({i}ᶜ : Finset (Fin n)).powersetCard k := by
    ext X
    simp [and_comm]
  rw [he, card_powersetCard, card_compl, Fintype.card_fin, card_singleton]

/-- All sets avoiding one point form an admissible family on the diagonal. -/
theorem diagonal_example (hn : n = 3*k) (i : Fin n) :
    NoThree ((univ.powersetCard k).filter (fun X => i ∉ X)) := by
  rintro ⟨X, hX, Y, hY, Z, hZ, hXY, hXZ, hYZ⟩
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hX hY hZ
  have he : X ∪ Y ∪ Z = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hXZ, hYZ⟩),
      card_union_of_disjoint hXY, hX.1, hY.1, hZ.1, Fintype.card_fin]
    omega
  have hi : i ∈ X ∪ Y ∪ Z := he.symm ▸ mem_univ _
  simp [hX.2, hY.2, hZ.2] at hi

namespace Diagonal

private def Saturated (k : ℕ) (G : Finset (Finset (Fin n))) : Prop :=
  ∀ X Y : Finset (Fin n), X.card = k → Y.card = k → Disjoint X Y → score G X Y = 2

private lemma present_of_disjoint (hs : Saturated k G) {X Y : Finset (Fin n)}
    (hX : X.card = k) (hY : Y.card = k) (hd : Disjoint X Y) (hm : X ∉ G) :
    Y ∈ G := by
  by_contra hn
  have h := hs _ _ hX hY hd
  simp only [score, hit, ite_eq_right hm, ite_eq_right hn] at h
  split at h <;> omega

/-- Along a disjoint pair of bases, exchanging the marked points leaves the third row fixed. -/
private lemma propagate (hs : Saturated k G) (hk : 1 ≤ k) {i j : Fin n} (hij : i ≠ j)
    {A B : Finset (Fin n)}
    (hA : A ∈ (univ \ {i,j}).powersetCard (k-1))
    (hB : B ∈ (univ \ {i,j}).powersetCard (k-1)) (hd : Disjoint A B)
    (hp : insert i A ∉ G ∧ insert j A ∈ G) :
    insert i B ∉ G ∧ insert j B ∈ G := by
  have base (C : Finset (Fin n)) (hC : C ∈ (univ \ {i,j}).powersetCard (k-1)) :
      i ∉ C ∧ j ∉ C ∧ (insert i C).card = k ∧ (insert j C).card = k := by
    obtain ⟨sC, cC⟩ := mem_powersetCard.mp hC
    have hi : i ∉ C := fun hm => (mem_sdiff.mp (sC hm)).2 (by simp)
    have hj : j ∉ C := fun hm => (mem_sdiff.mp (sC hm)).2 (by simp)
    rw [card_insert_of_notMem hi, card_insert_of_notMem hj, cC]
    exact ⟨hi, hj, by omega, by omega⟩
  obtain ⟨ia, ja, cia, cja⟩ := base _ hA
  obtain ⟨ib, jb, cib, cjb⟩ := base _ hB
  have d₁ : Disjoint (insert i A) (insert j B) := by
    simp [disjoint_insert_left, disjoint_insert_right, hij.symm, ib, ja, hd]
  have d₂ : Disjoint (insert j A) (insert i B) := by
    simp [disjoint_insert_left, disjoint_insert_right, hij, jb, ia, hd]
  have he : (insert i A)ᶜ \ insert j B = (insert j A)ᶜ \ insert i B := by
    ext x
    simp only [mem_sdiff, mem_compl, mem_insert]
    tauto
  have h₁ := hs _ _ cia cjb d₁
  have h₂ := hs _ _ cja cib d₂
  unfold score at h₁ h₂
  rw [he] at h₁
  simp only [hit, ite_eq_right hp.1, ite_eq_left hp.2] at h₁ h₂
  split_ifs at h₁ h₂ <;> first | omega | exact ⟨by assumption, by assumption⟩

/-- There is a single exchange from a missing set to a member. -/
private lemma boundary (hn : n = 3*k) (hk : 1 ≤ k) (hu : ∀ X ∈ G, X.card = k)
    (he : G.card = (3*k-1).choose k) :
    ∃ (i j : Fin n) (A : Finset (Fin n)), i ≠ j ∧ A ∈ (univ \ {i,j}).powersetCard (k-1) ∧
      insert i A ∉ G ∧ insert j A ∈ G := by
  let L := (univ : Finset (Fin n)).powersetCard k
  have hs : G ⊆ L := fun X hX => mem_powersetCard.mpr ⟨subset_univ _, hu X hX⟩
  have hp : 0 < G.card := he.symm ▸ Nat.choose_pos (by omega)
  have hl : G.card < L.card := by
    unfold L
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    have := ratio hn hk
    omega
  obtain ⟨X, hX, hm⟩ := exists_of_ssubset (show G ⊂ L from ⟨hs,
    fun h => hl.not_ge (card_le_card h)⟩)
  obtain ⟨Y, hY⟩ := card_pos.mp hp
  by_contra h
  refine (exchange_prop (P := fun A => A ∉ G) ?_ hX (hs hY) hm) hY
  intro A i j hi hj hia _ hmi hmj
  have hij : i ≠ j := by rintro rfl; exact hmi hmj
  refine h ⟨i, j, A, hij, mem_powersetCard.mpr ⟨?_, ?_⟩, hmi, hmj⟩
  · intro x hx
    have xi : x ≠ i := by rintro rfl; exact hi hx
    have xj : x ≠ j := by rintro rfl; exact hj hx
    simp [xi, xj]
  · have := (mem_powersetCard.mp hia).2
    rw [card_insert_of_notMem hi] at this
    omega

end Diagonal

/-- The extremal families on the diagonal are exactly the complete layers avoiding a point. -/
theorem diagonal_eq_iff (hn : n = 3*k) (hk : 1 ≤ k) (hu : ∀ X ∈ G, X.card = k)
    (hG : NoThree G) :
    G.card = (3*k-1).choose k ↔
    ∃ i : Fin n, G = (univ.powersetCard k).filter (fun X => i ∉ X) := by
  constructor
  · intro he
    have hs : Diagonal.Saturated k G := (Diagonal.count hn hk hu hG).2 he
    obtain ⟨i, j, A, hij, hA, hp⟩ := Diagonal.boundary hn hk hu he
    let U := (univ : Finset (Fin n)) \ {i,j}
    have cU : U.card = n - 2 := by
      unfold U
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      simp [hij]
    have hU : 2*(k-1)+1 ≤ U.card := by omega
    refine ⟨i, Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
    · intro W hW
      have hi := (mem_filter.mp hW).2
      have cW := (mem_powersetCard.mp (mem_filter.mp hW).1).2
      -- Find a missing set of the form Bi disjoint from W.
      have hsize : k-1 ≤ (U \ W).card := by
        apply le_trans _ (le_card_sdiff _ _)
        omega
      obtain ⟨B, sB, cB⟩ := exists_subset_card_eq hsize
      have hB : B ∈ U.powersetCard (k-1) := mem_powersetCard.mpr ⟨sB.trans sdiff_subset, cB⟩
      have missing := disjoint_prop (P := fun C => insert i C ∉ G ∧ insert j C ∈ G) hU
        (fun _ hm _ hm' => Diagonal.propagate hs hk hij hm hm') hA hB hp
      have ib : i ∉ B := fun hm => (mem_sdiff.mp (mem_sdiff.mp (sB hm)).1).2 (by simp)
      have cib : (insert i B).card = k := by rw [card_insert_of_notMem ib, cB]; omega
      exact Diagonal.present_of_disjoint hs cib cW
        (disjoint_insert_left.mpr ⟨hi, disjoint_left.mpr fun _ hm =>
          (mem_sdiff.mp (sB hm)).2⟩) missing.1
    · rw [diagonal_card, he, hn]
  · rintro ⟨i, rfl⟩
    rw [diagonal_card, hn]

end EMC
