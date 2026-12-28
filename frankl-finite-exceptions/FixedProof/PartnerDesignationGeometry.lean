module

public import FixedProof.TerminalGroupExclusion
public import FixedProof.Scores.Greedy

@[expose] public section

open Finset
open scoped BigOperators

namespace Last

set_option maxHeartbeats 900000 in
/-- Inside holes are the gap between the prefix and suffix, and outside
repeats are their overlap. Successful partner groups force a large
difference of the scores of these two designation sets. -/
theorem partner_designation_score {r n m d K L t u a a' : ℕ} {h η D : ℝ}
    {F : Finset (Finset (Fin n))} {c : Fin n → ℝ}
    (cut : Cut r n t u d m K h η F)
    (hD : 0 ≤ D) (hc : Centred m c)
    (cross : ∀ i j : Fin n, i.val < m → m ≤ j.val → c i - c j ≤ 1)
    (groups : a + a' = r - 3) (ht : 1 ≤ t) {j z z' : ℤ} (offset : j + z + z' = 1)
    {X Y : Finset (Fin n)} (hX : X ⊆ IU n m) (hY : Y ⊆ OV n m)
    (szX : (X.card : ℤ) = K + j) (szY : (Y.card : ℤ) = (d : ℤ) - K - j)
    (w : Od (IU n m \ X)) (v : Od (OV n m \ Y))
    (fits :
      let M := ((IU n m \ X).card : ℤ)
      let N := ((OV n m \ Y).card : ℤ)
      let i := ((a : ℤ) + 1) * K + z
      let i' := M - ((a' : ℤ) + 1) * K - z'
      let o := ((a : ℤ) + 1) * ((d : ℤ) - K) - z
      let o' := N - ((a' : ℤ) + 1) * ((d : ℤ) - K) + z'
      (0 ≤ i ∧ i' ≤ M) ∧ (0 ≤ o' ∧ o ≤ N)) :
    let f := Test.scoreClip r m d K L D c F cut.shifted cross
    let H := w.im (iv _ (((a : ℤ) + 1) * K + z)
      ((IU n m \ X).card - ((a' : ℤ) + 1) * K - z'))
    let R := v.im (iv _ ((OV n m \ Y).card - ((a' : ℤ) + 1) * ((d : ℤ) - K) + z')
      (((a : ℤ) + 1) * ((d : ℤ) - K) - z))
    f.onOrders j X Y →
      Pre f.onOrders K ((d : ℤ) - K) a z w v →
      Suf f.onOrders K ((d : ℤ) - K) a' z' w v →
      (H.card = t - 1 ∧ R.card = u + t - 1 ∧ D / 2 < lin c R - lin c H) := by
  intro f H R term pre suf
  let I := IU n m
  let O := OV n m
  let I₀ := I \ X
  let O₀ := O \ Y
  let M : ℤ := I₀.card
  let N : ℤ := O₀.card
  let i := ((a : ℤ) + 1) * K + z
  let i' := M - ((a' : ℤ) + 1) * K - z'
  let o := ((a : ℤ) + 1) * ((d : ℤ) - K) - z
  let o' := N - ((a' : ℤ) + 1) * ((d : ℤ) - K) + z'
  let P := w.im (iv I₀.card 0 i)
  let P' := w.im (iv I₀.card i' M)
  let Q := v.im (iv O₀.card 0 o)
  let Q' := v.im (iv O₀.card o' N)
  have iCard : M = (m : ℤ) - K - j := by
    dsimp [M, I₀, I]
    rw [card_sdiff_of_subset hX, Nat.cast_sub (card_le_card hX), card_IU cut.mn, szX]
    ring
  have oCard : N = (n : ℤ) - m - ((d : ℤ) - K - j) := by
    dsimp [N, O₀, O]
    rw [card_sdiff_of_subset hY, Nat.cast_sub (card_le_card hY), card_OV cut.mn,
      Nat.cast_sub cut.mn, szY]
  have hm : (m : ℤ) = t + r * K := by exact_mod_cast cut.hm
  have hu : (u : ℤ) + n = r * d := by exact_mod_cast cut.hu
  have sumG : (a : ℤ) + a' + 3 = r := by have := cut.hr; omega
  have iGap : i' - i = (t : ℤ) - 1 := by
    dsimp [i', i]
    rw [iCard]
    linear_combination hm - sumG * (K : ℤ) - offset
  have oGap : o - o' = (u : ℤ) + t - 1 := by
    dsimp [o', o]
    rw [oCard]
    linear_combination -hu + hm + sumG * ((d : ℤ) - K) - offset
  have ifit : 0 ≤ i ∧ i ≤ i' ∧ i' ≤ M := ⟨fits.1.1, by omega, fits.1.2⟩
  have ofit : 0 ≤ o' ∧ o' ≤ o ∧ o ≤ N := ⟨fits.2.1, by omega, fits.2.2⟩
  have hH : H.card = t - 1 := by
    change (w.im (iv I₀.card i i')).card = _
    rw [w.card_im]
    have H := card_iv (N := I₀.card) (lo := i) (hi := i') ifit.1 ifit.2.1 ifit.2.2
    omega
  have hR : R.card = u + t - 1 := by
    change (v.im (iv O₀.card o' o)).card = _
    rw [v.card_im]
    have H := card_iv (N := O₀.card) (lo := o') (hi := o) ofit.1 ofit.2.1 ofit.2.2
    omega
  refine ⟨hH, hR, ?_⟩
  by_contra! score
  have hin : P ∪ P' = I₀ \ H := by
    change w.im (iv I₀.card 0 i) ∪ w.im (iv I₀.card i' M) =
      I₀ \ w.im (iv I₀.card i i')
    have eq := congrArg (· \ w.im (iv I₀.card i i')) w.im_univ
    rw [← w.im_union, ← eq, ← w.im_sdiff]
    congr 1
    ext j
    simp only [mem_union, mem_sdiff, mem_univ, true_and, mem_iv]
    have hi : (0 : ℤ) ≤ (j : ℕ) := by positivity
    have hj : ((j : ℕ) : ℤ) < M := by change _ < (I₀.card : ℤ); exact_mod_cast j.isLt
    omega
  have iDisj : Disjoint P P' := by
    rw [disjoint_iff_inter_eq_empty]
    change w.im (iv I₀.card 0 i) ∩ w.im (iv I₀.card i' M) = ∅
    rw [← w.im_inter]
    have E : iv I₀.card 0 i ∩ iv I₀.card i' M = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      simp only [mem_inter, mem_iv] at hj
      omega
    rw [E]
    rfl
  have hout : Q ∪ Q' = O₀ := by
    change v.im (iv O₀.card 0 o) ∪ v.im (iv O₀.card o' N) = _
    rw [← v.im_union]
    trans v.im univ
    · congr 1
      ext j
      simp only [mem_union, mem_univ, mem_iv, iff_true]
      have hi : (0 : ℤ) ≤ (j : ℕ) := by positivity
      have hj : ((j : ℕ) : ℤ) < N := by change _ < (O₀.card : ℤ); exact_mod_cast j.isLt
      omega
    · exact v.im_univ
  have oInter : Q ∩ Q' = R := by
    change v.im (iv O₀.card 0 o) ∩ v.im (iv O₀.card o' N) = v.im (iv O₀.card o' o)
    rw [← v.im_inter]
    congr 1
    ext j
    simp only [mem_inter, mem_iv]
    have hi : (0 : ℤ) ≤ (j : ℕ) := by positivity
    have hj : ((j : ℕ) : ℤ) < N := by change _ < (O₀.card : ℤ); exact_mod_cast j.isLt
    omega
  have cardP : (P.card : ℤ) = i := by
    dsimp only [P]
    rw [w.card_im, card_iv le_rfl ifit.1 (ifit.2.1.trans ifit.2.2), sub_zero]
  have cardP' : (P'.card : ℤ) = ((a' : ℤ) + 1) * K + z' := by
    dsimp only [P']
    rw [w.card_im, card_iv (ifit.1.trans ifit.2.1) ifit.2.2 le_rfl]
    dsimp [i']; ring
  have cardQ : (Q.card : ℤ) = o := by
    dsimp only [Q]
    rw [v.card_im, card_iv le_rfl (ofit.1.trans ofit.2.1) ofit.2.2, sub_zero]
  have cardQ' : (Q'.card : ℤ) = ((a' : ℤ) + 1) * ((d : ℤ) - K) - z' := by
    dsimp only [Q']
    rw [v.card_im, card_iv ofit.1 (ofit.2.1.trans ofit.2.2) le_rfl]
    dsimp [o']; ring
  have allUnion : (X ∪ Y) ∪ (P ∪ Q) ∪ (P' ∪ Q') = univ \ H := by
    have aX : X ∪ (P ∪ P') = I \ H := by
      rw [hin]
      have hHsub : H ⊆ I₀ := Od.im_sub _ _
      ext x
      simp only [mem_union, mem_sdiff, I₀]
      have hx : x ∈ X → x ∈ I := @hX x
      have h' : x ∈ H → x ∈ I ∧ x ∉ X := fun hx => mem_sdiff.mp (hHsub hx)
      constructor
      · rintro (h | ⟨⟨h, _⟩, nh⟩)
        · exact ⟨hx h, fun hh => (h' hh).2 h⟩
        · exact ⟨h, nh⟩
      · rintro ⟨h, nh⟩
        by_cases hX' : x ∈ X
        · exact Or.inl hX'
        · exact Or.inr ⟨⟨h, hX'⟩, nh⟩
    have aY : Y ∪ (Q ∪ Q') = O := by
      rw [hout]
      ext x
      simp only [O₀, mem_union, mem_sdiff]
      have hy := @hY x
      tauto
    have disjH : H ⊆ I := (Od.im_sub w _).trans sdiff_subset
    ext x
    have h₁ : x ∈ X ∪ (P ∪ P') ↔ x ∈ I ∧ x ∉ H := by rw [aX, mem_sdiff]
    have h₂ : x ∈ Y ∪ (Q ∪ Q') ↔ x ∉ I := by rw [aY]; exact mem_compl
    simp only [mem_union] at h₁ h₂
    simp only [mem_union, mem_sdiff, mem_univ, true_and]
    have Hx : x ∈ H → x ∈ I := @disjH x
    have ass : (x ∈ X ∨ x ∈ P ∨ x ∈ P') ∨ (x ∈ Y ∨ x ∈ Q ∨ x ∈ Q') ↔
        x ∉ H := by
      rw [h₁, h₂]
      constructor
      · rintro (⟨_, nh⟩ | ni)
        · exact nh
        · exact fun hx => ni (Hx hx)
      · intro nh
        by_cases hi : x ∈ I
        · exact Or.inl ⟨hi, nh⟩
        · exact Or.inr hi
    rw [← ass]
    constructor
    · rintro (((a | b) | (c | d)) | (e | f))
      · exact Or.inl (Or.inl a)
      · exact Or.inr (Or.inl b)
      · exact Or.inl (Or.inr (Or.inl c))
      · exact Or.inr (Or.inr (Or.inl d))
      · exact Or.inl (Or.inr (Or.inr e))
      · exact Or.inr (Or.inr (Or.inr f))
    · rintro ((a | c | e) | (b | d | f))
      · exact Or.inl (Or.inl (Or.inl a))
      · exact Or.inl (Or.inr (Or.inl c))
      · exact Or.inr (Or.inl e)
      · exact Or.inl (Or.inl (Or.inr b))
      · exact Or.inl (Or.inr (Or.inr d))
      · exact Or.inr (Or.inr f)
  have allCard : ((X ∪ Y) ∪ (P ∪ Q) ∪ (P' ∪ Q')).card + t > n := by
    rw [allUnion, card_sdiff_of_subset (subset_univ H), card_univ, Fintype.card_fin, hH]
    have sz := card_le_univ H
    rw [Fintype.card_fin, hH] at sz
    omega
  have insideScore : lin c X + lin c P + lin c P' = -lin c H := by
    have h1 : lin c P + lin c P' = lin c (I₀ \ H) := by
      rw [← hin]
      exact (sum_union iDisj).symm
    have h2 : lin c (I₀ \ H) + lin c H = lin c I₀ := sum_sdiff (Od.im_sub w _)
    have h3 : lin c I₀ + lin c X = lin c I := sum_sdiff hX
    exact (by linarith only [h1, h2, h3, hc.1])
  have outsideScore : lin c Y + lin c Q + lin c Q' = lin c R := by
    have h1 := sum_union_inter (s₁ := Q) (s₂ := Q') (f := c)
    change lin c (Q ∪ Q') + lin c (Q ∩ Q') = lin c Q + lin c Q' at h1
    rw [hout, oInter] at h1
    have h2 : lin c O₀ + lin c Y = lin c O := sum_sdiff hY
    exact (by linarith only [h1, h2, hc.2])
  exact score_clip_terminal_groups cut.hr hD cut.shifted cut.feasible cross groups offset
    X Y P Q P' Q' ⟨cardP, cardQ, cardP', cardQ'⟩ allCard
    (by linarith only [score, insideScore, outsideScore]) term ⟨pre, suf⟩

end Last
