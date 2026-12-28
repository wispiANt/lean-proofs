module

public import Joined.RankOneLinkCounts

@[expose] public section

open Finset Window

namespace WindowRanks

/-- Removing an inside tag at rank one leaves a row whose intersection
with the old inside has size K, as long as no other moved label was
used. -/
theorem new_rank_one_base {a : Parameters} (m K moved : ℕ) (x : Fin a.n)
    (hx : x.val < m+moved) (X : Row a.n)
    (hX : X ∈ (⟨m+moved,K⟩ : Split a).rank 1) (hxX : x ∈ X)
    (hAvoid : Disjoint (X.erase x) (initialSegment a.n (m+moved) \ initialSegment a.n m)) :
    let I := initialSegment a.n m
    let J := initialSegment a.n (m+moved)
    let A := X.erase x ∩ I
    let B := X.erase x \ J
    (A,B) ∈ (I.erase x).powersetCard K ×ˢ Jᶜ.powersetCard (a.d-K-1) ∧ A ∪ B = X.erase x := by
  classical
  intro I J A B
  have hIJ : I ⊆ J := fun z hz =>
    mem_initialSegment.mpr ((mem_initialSegment.mp hz).trans_le (Nat.le_add_right ..))
  have he : X.erase x ∩ J = A := by
    ext z
    simp only [A,mem_inter]
    exact ⟨fun ⟨hX,hJ⟩ => ⟨hX,by
      by_contra hzI
      exact disjoint_left.mp hAvoid hX (mem_sdiff.mpr ⟨hJ,hzI⟩)⟩,
      fun ⟨hX,hI⟩ => ⟨hX,hIJ hI⟩⟩
  have hXj := (mem_filter.mp hX).2
  change (((X ∩ initialSegment a.n (m+moved)).card : ℤ)-K) = 1 at hXj
  have hAc : A.card = K := by
    rw [← he,erase_inter,card_erase_of_mem (mem_inter.mpr ⟨hxX,mem_initialSegment.mpr hx⟩)]
    omega
  have hBc : B.card = a.d-K-1 := by
    have H := card_sdiff_add_card_inter (X.erase x) J
    rw [he,hAc,card_erase_of_mem hxX,mem_slice.mp (mem_filter.mp hX).1] at H
    change ((X.erase x \ J).card : ℕ) = _
    omega
  have hAs : A ⊆ I.erase x := by
    intro z hz
    obtain ⟨hZ,hI⟩ := mem_inter.mp hz
    exact mem_erase.mpr ⟨(mem_erase.mp hZ).1,hI⟩
  have hBs : B ⊆ Jᶜ := fun _ hz => mem_compl.mpr (mem_sdiff.mp hz).2
  refine ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨hAs,hAc⟩,mem_powersetCard.mpr ⟨hBs,hBc⟩⟩,?_⟩
  rw [← he,show B = X.erase x \ J from rfl,union_comm,sdiff_union_inter]

/-- The inverse base representation at rank zero before moving the
interval, with a tag in the interval. -/
theorem old_rank_zero_base {a : Parameters} (m K moved : ℕ) (x y : Fin a.n)
    (hy : m ≤ y.val) (hy' : y.val < m+moved) (X : Row a.n)
    (hX : X ∈ (⟨m,K⟩ : Split a).rank 0) (hyX : y ∈ X)
    (hxX : x ∉ X.erase y)
    (hAvoid : Disjoint (X.erase y) (initialSegment a.n (m+moved) \ initialSegment a.n m)) :
    let I := initialSegment a.n m
    let J := initialSegment a.n (m+moved)
    let A := X.erase y ∩ I
    let B := X.erase y \ J
    (A,B) ∈ (I.erase x).powersetCard K ×ˢ Jᶜ.powersetCard (a.d-K-1) ∧ A ∪ B = X.erase y := by
  classical
  intro I J A B
  have hIJ : I ⊆ J := fun z hz =>
    mem_initialSegment.mpr ((mem_initialSegment.mp hz).trans_le (Nat.le_add_right ..))
  have he : X.erase y ∩ J = A := by
    ext z
    simp only [A,mem_inter]
    exact ⟨fun ⟨hX,hJ⟩ => ⟨hX,by
      by_contra hzI
      exact disjoint_left.mp hAvoid hX (mem_sdiff.mpr ⟨hJ,hzI⟩)⟩,
      fun ⟨hX,hI⟩ => ⟨hX,hIJ hI⟩⟩
  have hyI : y ∉ I := fun H => (not_lt.mpr hy) (mem_initialSegment.mp H)
  have hXj := (mem_filter.mp hX).2
  change (((X ∩ I).card : ℤ)-K) = 0 at hXj
  have hAc : A.card = K := by
    dsimp [A]
    rw [erase_inter,erase_eq_of_notMem (fun h => hyI (mem_inter.mp h).2)]
    omega
  have hBc : B.card = a.d-K-1 := by
    have H := card_sdiff_add_card_inter (X.erase y) J
    rw [he,hAc,card_erase_of_mem hyX,mem_slice.mp (mem_filter.mp hX).1] at H
    change ((X.erase y \ J).card : ℕ) = _
    omega
  have hAs : A ⊆ I.erase x := by
    intro z hz
    obtain ⟨hZ,hI⟩ := mem_inter.mp hz
    exact mem_erase.mpr ⟨fun h => hxX (h ▸ hZ),hI⟩
  have hBs : B ⊆ Jᶜ := fun _ hz => mem_compl.mpr (mem_sdiff.mp hz).2
  refine ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨hAs,hAc⟩,mem_powersetCard.mpr ⟨hBs,hBc⟩⟩,?_⟩
  rw [← he,show B = X.erase y \ J from rfl,union_comm,sdiff_union_inter]

set_option maxHeartbeats 850000 in
open Classical in
/-- On the restricted tagged samples, replacing the inside tag by the
first moved label preserves the untagged base and improves the test. -/
theorem rank_one_restricted_link {a : Parameters} (m K moved : ℕ) (D : Family a.n)
    (hD : Shifted D) (x y : Fin a.n) (hx : x.val < m+moved)
    (hy : m ≤ y.val) (hy' : y.val < m+moved)
    (hxy : x = y ∨ x.val < m) (hg : 0 < a.d-K) :
    let M := initialSegment a.n (m+moved) \ initialSegment a.n m
    let S := ((⟨m+moved,K⟩ : Split a).rank 1).filter
      (fun X => x ∈ X ∧ Disjoint (X.erase x) M)
    let T := ((⟨m,K⟩ : Split a).rank 0).filter
      (fun X => y ∈ X ∧ x ∉ X.erase y ∧ Disjoint (X.erase y) M)
    S.card = T.card ∧ density S (· ∈ D) ≤ density T (· ∈ D) := by
  classical
  intro M S T
  have hYM : y ∈ M := mem_sdiff.mpr ⟨mem_initialSegment.mpr hy',
    fun H => (not_lt.mpr hy) (mem_initialSegment.mp H)⟩
  let f (X : Row a.n) := insert y (X.erase x)
  let g (X : Row a.n) := insert x (X.erase y)
  have hF (X : Row a.n) (hX : X ∈ S) : f X ∈ T := by
    obtain ⟨hR,hxX,hAv⟩ := mem_filter.mp hX
    obtain ⟨hbase,hUnion⟩ := new_rank_one_base m K moved x hx X hR hxX hAv
    have H := (rank_one_tagged_base m K moved x y hx hy hy' hxy hg _ hbase).2
    rw [hUnion] at H
    have hyX : y ∉ X.erase x := fun H => disjoint_left.mp hAv H hYM
    have he : (f X).erase y = X.erase x := by simp [f,hyX]
    exact mem_filter.mpr ⟨H,mem_insert_self _ _,by simp [he],he ▸ hAv⟩
  have hG (X : Row a.n) (hX : X ∈ T) : g X ∈ S := by
    obtain ⟨hR,hyX,hxX,hAv⟩ := mem_filter.mp hX
    obtain ⟨hbase,hUnion⟩ := old_rank_zero_base m K moved x y hy hy' X hR hyX hxX hAv
    have H := (rank_one_tagged_base m K moved x y hx hy hy' hxy hg _ hbase).1
    rw [hUnion] at H
    have he : (g X).erase x = X.erase y := by simp [g,hxX]
    exact mem_filter.mpr ⟨H,mem_insert_self _ _,he ▸ hAv⟩
  have hGF (X : Row a.n) (hX : X ∈ S) : g (f X) = X := by
    obtain ⟨_,hxX,hAv⟩ := mem_filter.mp hX
    have hyX : y ∉ X.erase x := fun H => disjoint_left.mp hAv H hYM
    simp [f,g,hyX,hxX]
  have hFG (X : Row a.n) (hX : X ∈ T) : f (g X) = X := by
    obtain ⟨_,hyX,hxX,_⟩ := mem_filter.mp hX
    simp [f,g,hxX,hyX]
  have hcard : S.card = T.card := card_bij' (fun X _ => f X) (fun X _ => g X) hF hG hGF hFG
  have hPass (X : Row a.n) (hX : X ∈ S) (hXD : X ∈ D) : f X ∈ D := by
    obtain ⟨_,hxX,hAv⟩ := mem_filter.mp hX
    rcases hxy with rfl | hx'
    · simpa [f,hxX] using hXD
    · have hne : y ≠ x := fun he => (not_lt.mpr hy) (he ▸ hx')
      have hyX : y ∉ X := fun H => disjoint_left.mp hAv (mem_erase.mpr ⟨hne,H⟩) hYM
      exact hD X x y hXD hxX hyX (Fin.lt_def.mpr (hx'.trans_le hy))
  have hAcc : (S.filter (· ∈ D)).card ≤ (T.filter (· ∈ D)).card := by
    apply card_le_card_of_injOn f
    · intro X hX
      obtain ⟨hXS,hXD⟩ := mem_filter.mp hX
      exact mem_filter.mpr ⟨hF X hXS,hPass X hXS hXD⟩
    · intro X hX Y hY he
      have hXS := (mem_filter.mp hX).1
      have hYS := (mem_filter.mp hY).1
      exact (hGF X hXS).symm.trans (he ▸ hGF Y hYS)
  refine ⟨hcard,?_⟩
  unfold density
  rw [hcard]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hAcc) (Nat.cast_nonneg _)

end WindowRanks
