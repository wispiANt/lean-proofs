module

public import StarProof.LargeK.Reduce
public import StarProof.LargeK.Heavy
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

/-! Assembly with (4.1) as a hypothesis: the bound and the equality case. No constants are used. -/
open Finset
namespace StarProofLargeK
open UniformCross
variable {n r t s k : ℕ} {F : Fin r → Family n}

theorem star_cross (r k : ℕ) {T : PointSet n} (hT : T.card = t) :
    Uniform k (fun _ : Fin r => fullStar k T) ∧
      CrossIntersecting t (fun _ : Fin r => fullStar k T) := by
  refine ⟨fun _ X hX => (mem_star.mp hX).1, fun X hX => ?_⟩
  rw [← hT]
  exact card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, fun i => (mem_star.mp (hX i)).2 hx⟩

theorem card_family_le (hU : Uniform k F) (i : Fin r) : (F i).card ≤ n.choose k := by
  have h : F i ⊆ powersetCard k univ := fun X hX => mem_powersetCard.mpr ⟨subset_univ _, hU i X hX⟩
  have := card_le_card h
  rwa [card_powersetCard, card_univ, Fintype.card_fin] at this

/-- split the product at `H`, with the trivial bound outside -/
theorem prod_split (hU : Uniform k F) (H : Finset (Fin r)) {m : ℕ} (hH : H.card = r - m)
    (hm : m ≤ r) : ∏ i, (F i).card ≤ (∏ i ∈ H, (F i).card) * n.choose k ^ m := by
  classical
  rw [← prod_mul_prod_compl H]
  refine Nat.mul_le_mul_left _ ?_
  have : Hᶜ.card = m := by rw [card_compl, Fintype.card_fin]; omega
  rw [← this]
  exact prod_le_pow_card _ _ _ fun i _ => card_family_le hU i

/-- Lemma 2, `m = 0` with equality: full stars that are cross `t`-intersecting coincide. -/
theorem stars_eq (ht : 1 ≤ t) (hkn : k < n) (hF : CrossIntersecting t F)
    (T : Fin r → PointSet n) (hT : ∀ i, (T i).card = t) (hs : ∀ i, F i = fullStar k (T i))
    (X : Fin r → Fin r → PointSet n) (hX : ∀ i j, X i j ∈ F j)
    (hTX : ∀ i, T i = univ.filter fun x => ∀ j ∈ univ.erase i, x ∈ X i j) (i j : Fin r) :
    T i = T j := by
  classical
  by_contra hne
  have hij : j ≠ i := by rintro rfl; exact hne rfl
  -- a point of `T i` outside `T j`
  obtain ⟨x, hx, hxj⟩ : ∃ x ∈ T i, x ∉ T j := by
    by_contra h
    push Not at h
    exact hne (eq_of_subset_of_card_le h (by rw [hT, hT]))
  have hTi (l : Fin r) (hl : l ≠ i) : T i ⊆ X i l := by
    intro z hz
    rw [hTX i] at hz
    exact (mem_filter.mp hz).2 l (mem_erase.mpr ⟨hl, mem_univ _⟩)
  have hXj := hX i j
  rw [hs, mem_star] at hXj
  obtain ⟨y, -, hy⟩ := exists_mem_notMem_of_card_lt_card
    (show (X i j).card < (univ : PointSet n).card by
      rw [card_univ, Fintype.card_fin, hXj.1]; exact hkn)
  have hyi : y ∉ T i := fun h => hy (hTi j hij h)
  have hxX := hTi j hij hx
  have hxy : x ≠ y := by rintro rfl; exact hyi hx
  -- the exchanged member of `F j`
  have hB : insert y ((X i j).erase x) ∈ F j := by
    rw [hs, mem_star]
    refine ⟨?_, fun z hz => mem_insert_of_mem (mem_erase.mpr ⟨?_, hXj.2 hz⟩)⟩
    · rw [card_insert_of_notMem fun h => hy (mem_erase.mp h).2, card_erase_add_one hxX, hXj.1]
    · rintro rfl; exact hxj hz
  -- a member of `F i` without `y`
  have htk : t ≤ k := by rw [← hT j, ← hXj.1]; exact card_le_card hXj.2
  obtain ⟨A, hTA, hAy, hA⟩ := exists_subsuperset_card_eq
    (show T i ⊆ univ.erase y from fun z hz => mem_erase.mpr
      ⟨by rintro rfl; exact hyi hz, mem_univ _⟩) (n := k) (by rw [hT]; exact htk)
    (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega)
  have hAF : A ∈ F i := by rw [hs, mem_star]; exact ⟨hA, hTA⟩
  let Z : Fin r → PointSet n := Function.update (Function.update (X i) j
    (insert y ((X i j).erase x))) i A
  have hZi : Z i = A := by simp [Z]
  have hZj : Z j = insert y ((X i j).erase x) := by simp [Z, hij]
  have hZl (l : Fin r) (h1 : l ≠ i) (h2 : l ≠ j) : Z l = X i l := by simp [Z, h1, h2]
  have h1 := hF Z fun l => by
    by_cases h1 : l = i
    · subst h1; rwa [hZi]
    by_cases h2 : l = j
    · subst h2; rwa [hZj]
    rw [hZl l h1 h2]; exact hX i l
  have h2 : (univ.filter fun z => ∀ l, z ∈ Z l) ⊆ (T i).erase x := by
    intro z hz
    have hz := (mem_filter.mp hz).2
    have hzA := hz i
    have hzj := hz j
    rw [hZi] at hzA
    rw [hZj] at hzj
    have hzy : z ≠ y := by rintro rfl; exact (mem_erase.mp (hAy hzA)).1 rfl
    have hzj := mem_erase.mp ((mem_insert.mp hzj).resolve_left hzy)
    refine mem_erase.mpr ⟨hzj.1, ?_⟩
    rw [hTX i]
    refine mem_filter.mpr ⟨mem_univ _, fun l hl => ?_⟩
    by_cases h2 : l = j
    · subst h2; exact hzj.2
    · have := hz l
      rwa [hZl l (mem_erase.mp hl).1 h2] at this
  have h3 := h1.trans (card_le_card h2)
  rw [card_erase_of_mem hx, hT] at h3
  omega

/-- Nonempty families: strict inequality or a common full star. The hypothesis `hheavy` is the
conclusion of `heavy`, and is needed only for `t + s ≤ k`. -/
theorem lt_or_star (ht : 1 ≤ t) (hsr : t + s + 1 ≤ r) (hkn : k < n)
    (hheavy : t + s ≤ k → ∀ E : Fin (r-s) → Family n, Uniform k E → CrossIntersecting (t+s) E →
      (∏ i, (E i).card) * n.choose k ^ s < (n-t).choose (k-t) ^ r)
    (hU : Uniform k F) (hF : CrossIntersecting t F) (hne : ∀ i, (F i).Nonempty) :
    ∏ i, (F i).card < (n-t).choose (k-t) ^ r ∨
      ∃ T : PointSet n, T.card = t ∧ ∀ i, F i = fullStar k T := by
  classical
  choose A hA using hne
  let i0 : Fin r := ⟨0, by omega⟩
  -- a good index set bounds `k` from below
  have hle {l : ℕ} {H : Finset (Fin r)} (hG : Good F l H) (hH : 0 < H.card) : l ≤ k := by
    obtain ⟨i, hi⟩ := card_pos.mp hH
    rw [← hU i _ (hA i)]
    exact (hG A hA).trans (card_le_card fun x hx => (mem_filter.mp hx).2 i hi)
  rcases greedy hF s with ⟨H, hH, hG⟩ | ⟨m, hm, H, hH, hG, hstuck⟩
  · -- (b): `r - s` families that are cross `(t+s)`-intersecting
    left
    refine (prod_split hU H hH (by omega)).trans_lt ?_
    let e : Fin (r-s) ≃ H := (finCongr hH.symm).trans H.equivFin.symm
    have h1 := hheavy (hle hG (by omega)) (fun i => F (e i))
      (fun i X hX => hU _ X hX) (fun X hX => by
        let Y : Fin r → PointSet n := fun i => if h : i ∈ H then X (e.symm ⟨i, h⟩) else A i
        have hY : ∀ i, Y i ∈ F i := by
          intro i
          by_cases h : i ∈ H
          · have := hX (e.symm ⟨i, h⟩)
            simp only [Equiv.apply_symm_apply] at this
            simpa only [Y, dite_eq_left h] using this
          · simpa only [Y, dite_eq_right h] using hA i
        refine (hG Y hY).trans (card_le_card fun x hx => ?_)
        refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
        have := (mem_filter.mp hx).2 (e i) (e i).2
        simpa [Y] using this)
    rwa [Equiv.prod_comp e (fun i : H => (F i).card), prod_coe_sort H (fun i => (F i).card)] at h1
  · choose T X hX hTX hT hsub using fun i : H => stuck hG i.2 (hstuck i i.2)
    have hstar (i : H) : F i ⊆ fullStar k (T i) := fun B hB =>
      mem_star.mpr ⟨hU i B hB, hsub i B hB⟩
    have hmk : t + m ≤ k := hle hG (by omega)
    have hcard (i : H) : (F i).card ≤ (n-(t+m)).choose (k-(t+m)) := by
      have := card_le_card (hstar i)
      rwa [card_star (by rw [hT]; exact hmk), hT] at this
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · -- no index removed
      have hHu : H = univ := by rw [← card_eq_iff_eq_univ, hH, Fintype.card_fin]; rfl
      subst hHu
      simp only [Nat.add_zero] at hT hcard hmk
      by_cases hall : ∀ i, (F i).card = (n-t).choose (k-t)
      · right
        have hs (i : Fin r) : F i = fullStar k (T ⟨i, mem_univ i⟩) :=
          eq_of_subset_of_card_le (hstar ⟨i, mem_univ i⟩) (by
            rw [card_star (by rw [hT]; exact hmk), hT, hall])
        have h := stars_eq ht hkn hF (fun i => T ⟨i, mem_univ i⟩) (fun i => hT _) hs
          (fun i => X ⟨i, mem_univ i⟩) (fun i j => hX _ j) (fun i => hTX _)
        exact ⟨T ⟨i0, mem_univ _⟩, hT _, fun i => by rw [hs i]; exact congrArg _ (h i i0)⟩
      · left
        push Not at hall
        obtain ⟨i, hi⟩ := hall
        have h1 : ∀ j, (F j).card ≤ (n-t).choose (k-t) := fun j => hcard ⟨j, mem_univ j⟩
        have := prod_lt_prod₀ (s := univ) (f := fun j => (F j).card)
          (g := fun _ => (n-t).choose (k-t)) (fun j _ => card_pos.mpr ⟨_, hA j⟩)
          (fun j _ => h1 j) ⟨i, mem_univ _, lt_of_le_of_ne (h1 i) hi⟩
        simpa using this
    · left
      refine (prod_split hU H hH (by omega)).trans_lt
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) (stuck_lt hm0 (by omega) hmk hkn))
      rw [← hH]
      exact prod_le_pow_card _ _ _ fun i hi => hcard ⟨i, hi⟩

/-- The bound and the equality case for all families, empty ones included. -/
theorem bound_eq (ht : 1 ≤ t) (htk : t ≤ k) (hsr : t + s + 1 ≤ r) (hkn : k < n)
    (hheavy : t + s ≤ k → ∀ E : Fin (r-s) → Family n, Uniform k E → CrossIntersecting (t+s) E →
      (∏ i, (E i).card) * n.choose k ^ s < (n-t).choose (k-t) ^ r)
    (hU : Uniform k F) (hF : CrossIntersecting t F) :
    ∏ i, (F i).card ≤ (n-t).choose (k-t) ^ r ∧
      (∏ i, (F i).card = (n-t).choose (k-t) ^ r ↔
        ∃ T : PointSet n, T.card = t ∧ ∀ i, F i = fullStar k T) := by
  have hback : (∃ T : PointSet n, T.card = t ∧ ∀ i, F i = fullStar k T) →
      ∏ i, (F i).card = (n-t).choose (k-t) ^ r := by
    rintro ⟨T, hT, h⟩
    simp [h, card_star (show T.card ≤ k by omega), hT]
  have h : ∏ i, (F i).card < (n-t).choose (k-t) ^ r ∨
      ∃ T : PointSet n, T.card = t ∧ ∀ i, F i = fullStar k T := by
    by_cases hne : ∀ i, (F i).Nonempty
    · exact lt_or_star ht hsr hkn hheavy hU hF hne
    · left
      push Not at hne
      obtain ⟨i, hi⟩ := hne
      rw [prod_eq_zero (mem_univ i) (by rw [hi]; rfl)]
      exact pow_pos (Nat.choose_pos (by omega)) _
  rcases h with h | h
  · exact ⟨h.le, fun he => absurd he h.ne, hback⟩
  · exact ⟨(hback h).le, fun _ => h, hback⟩

end StarProofLargeK
