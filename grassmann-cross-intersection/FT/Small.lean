module

public import FT.StarSmall
public import FT.MinPair

@[expose] public section

/-! The small-rank alternative in informal-proof.md §3. -/

noncomputable section
open Module Finset
open scoped Classical
namespace FT

variable {K V ι : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {k : ι → ℕ} {S : Finset ι} {F : ∀ i, Finset (Gr K V (k i))}
  {i j s : ι} {d : ℕ}

local notation "n" => finrank K V
local notation "q" => (Fintype.card K : ℝ)

namespace Small

lemma plane_bound {l : ℕ} (G : Finset (Gr K V l)) (hl : 0 < l) (hln : l < n)
    (hd : 0 < d) (hld : l ≤ n - d) {D : Submodule K V}
    (hD : 2 ≤ finrank K D) (hg : ∀ B ∈ G, D ≤ B.val) :
    ratio G ≤ (q^d)⁻¹ := by
  obtain ⟨L,hL⟩ := Rigid.below D hD
  obtain ⟨P,hP⟩ := Rigid.below L.val (show 1 ≤ finrank K L.val by rw [L.property]; omega)
  let T := star l P.val
  have card : (G.card : ℝ) * (qnum q n - 1) ≤ (T.card : ℝ) * (qnum q l - 1) := by
    calc
      _ = ∑ _X ∈ (univ : Finset (Gr K V 1)).erase P, (G.card : ℝ) := by
        rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _),
          Nat.cast_sub (card_pos.mpr ⟨P,mem_univ _⟩), card_univ, gr_one_card, Nat.cast_one, mul_comm]
      _ ≤ ∑ X ∈ (univ : Finset (Gr K V 1)).erase P,
          ∑ B ∈ T, if X.val ≤ B.val then (1:ℝ) else 0 := by
        apply sum_le_sum
        intro X hx
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
        have hx' : ¬ X.val ≤ P.val := fun h => (mem_erase.mp hx).1 (Rigid.point_le h)
        have hst : T.filter (fun B => X.val ≤ B.val) = star l (P.val ⊔ X.val) := by
          ext B
          simp [T,star,sup_le_iff]
        rw [hst, ← incidence_uniform L.val _ l
          (show finrank K L.val = finrank K (P.val ⊔ X.val : Submodule K V) by
            rw [Rigid.join_pt hx',P.property,L.property])]
        exact card_le_card (fun B hb => mem_filter.mpr ⟨mem_univ _,hL.trans (hg B hb)⟩)
      _ = _ := by
        rw [sum_comm]
        have hrow (B : Gr K V l) (hb : B ∈ T) :
            (∑ X ∈ (univ : Finset (Gr K V 1)).erase P,
              if X.val ≤ B.val then (1:ℝ) else 0) = qnum q l - 1 := by
          have h := points_sum B.val
          rw [← sum_erase_add _ _ (mem_univ P), ite_eq_left ((star_iff _ _).mp hb), B.property] at h
          exact eq_sub_of_add_eq h
        rw [sum_congr rfl hrow, sum_const, nsmul_eq_mul]
  have hq := field_gt_one K
  have hpow : q^d * (qnum q l - 1) ≤ qnum q n - 1 := by
    have hh := qnum_mono hq (show d+l ≤ n by omega)
    rw [qnum_add hq] at hh
    linarith [qnum_pos hq hd, one_lt_pow₀ hq hd.ne']
  have hnp : 0 < qnum q n - 1 := by
    apply sub_pos.mpr
    rw [← qnum_one hq]
    exact qnum_strictMono hq (by omega)
  have hq' : 0 < q^d := by positivity
  rw [ratio_card G hln.le P, div_le_iff₀ (star_pos P hl hln.le),
    inv_mul_eq_div, le_div_iff₀ hq']
  change (G.card : ℝ) * q^d ≤ T.card
  apply le_of_mul_le_mul_right _ hnp
  linarith only [mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α := ℝ) T.card),
    mul_le_mul_of_nonneg_left card hq'.le]

lemma third (hr : 3 ≤ S.card) (i j : ι) : ∃ s ∈ S, s ≠ i ∧ s ≠ j := by
  have he : 0 < ((S.erase i).erase j).card := by
    rw [card_erase_eq_ite, card_erase_eq_ite]
    split_ifs <;> omega
  obtain ⟨s,hs⟩ := card_pos.mp he
  simp only [mem_erase] at hs
  exact ⟨s,hs.2.2,hs.2.1,hs.1⟩

lemma ratio_le_one {l : ℕ} {G : Finset (Gr K V l)} (hl : 0 < l) (hln : l < n)
    (P : Gr K V 1) (h : ∀ B ∈ G, P.val ≤ B.val) : ratio G ≤ 1 := by
  rw [ratio_card G hln.le P, div_le_iff₀ (star_pos P hl hln.le), one_mul, Nat.cast_le]
  exact card_le_card (fun B hb => (star_iff _ _).mpr (h B hb))

end Small
open _root_.FT.Small

lemma Critical.line_forces (H : Critical F S) (hi : i ∈ S) (hj : j ∈ S) (hne : j ≠ i)
    {A : Gr K V (k i)} {B : Gr K V (k j)} (ha : A ∈ F i) (hb : B ∈ F j)
    (hd : finrank K (A.val ⊓ B.val : Submodule K V) ≤ 1)
    (hs : s ∈ S) (hsi : s ≠ i) (hsj : s ≠ j) :
    ∀ X ∈ F s, A.val ⊓ B.val ≤ X.val := by
  intro X hX
  have hx := (H.pair hi hj hne ha hb).fix
    (mem_erase.mpr ⟨hsj,mem_erase.mpr ⟨hsi,hs⟩⟩) hX
  have hpos := hx.pos fun t ht => H.ne (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase ht)))
  have he := Submodule.eq_of_le_of_finrank_le
    (inf_le_left : (A.val ⊓ B.val) ⊓ X.val ≤ A.val ⊓ B.val) (hd.trans hpos)
  exact inf_eq_left.mp he

lemma Critical.forces (H : Critical F S) (hi : i ∈ S) (hj : j ∈ S) (hne : j ≠ i)
    (h : ratio (F i) ≤ 1) (hrank : k i + k j ≤ n + 1)
    (hs : s ∈ S) (hsi : s ≠ i) (hsj : s ≠ j) :
    0 < finrank K (common F s) ∧ ratio (F s) ≤ 1 := by
  obtain ⟨A,ha,B,hb,hle⟩ := H.min_pair hi hj hne h
  have hpos := (H.pair_bounds hi hj hne ha hb).1
  have hd : finrank K (A.val ⊓ B.val : Submodule K V) = 1 := by omega
  let P : Gr K V 1 := ⟨A.val ⊓ B.val,hd⟩
  have hp := H.line_forces hi hj hne ha hb hd.le hs hsi hsj
  have hle' : P.val ≤ common F s := Finset.le_inf hp
  exact ⟨hpos.trans_le (Submodule.finrank_mono hle'),
    ratio_le_one (H.rank _ hs).1 (H.rank _ hs).2 P hp⟩

lemma Critical.others (H : Critical F S) (hr : 3 ≤ S.card)
    (hi : i ∈ S) (hl : ∀ j ∈ S, k i + k j ≤ n + 1)
    (hlo : ∃ j ∈ S, ratio (F j) < 1) (hhi : ∃ j ∈ S, 1 < ratio (F j)) :
    1 < ratio (F i) ∧ ∀ j ∈ S, j ≠ i → 0 < finrank K (common F j) ∧ ratio (F j) ≤ 1 := by
  have hex : ∃ j ∈ S, j ≠ i ∧ ratio (F j) ≤ 1 := by
    obtain ⟨a,ha,hra⟩ := hlo
    by_cases e : a = i
    · subst a
      obtain ⟨b,hb,hbi,_⟩ := third hr i i
      obtain ⟨c,hc,hci,hcb⟩ := third hr i b
      exact ⟨c,hc,hci,(H.forces hi hb hbi hra.le (hl b hb) hc hci hcb).2⟩
    · exact ⟨a,ha,e,hra.le⟩
  obtain ⟨a,ha,hai,hra⟩ := hex
  have hall (j : ι) (hj : j ∈ S) (hji : j ≠ i) : ratio (F j) ≤ 1 := by
    by_cases hja : j = a
    · rwa [hja]
    · exact (H.forces ha hi hai.symm hra (by rw [add_comm]; exact hl a ha) hj hja hji).2
  constructor
  · obtain ⟨j,hj,hj'⟩ := hhi
    by_cases e : j = i
    · rwa [← e]
    · exact False.elim (hj'.not_ge (hall j hj e))
  · intro j hj hji
    obtain ⟨s,hs,hsi,hsj⟩ := third hr i j
    exact H.forces hs hi hsi.symm (hall _ hs hsi) (by rw [add_comm]; exact hl s hs) hj hsj.symm hji

lemma Critical.single_point (H : Critical F S) (hr : 3 ≤ S.card)
    (hd : 2 ≤ d) (hn : n ≤ S.card * d) (hk : ∀ i ∈ S, k i ≤ n - d)
    (hi : i ∈ S) (hall : ∀ j ∈ S, j ≠ i → 0 < finrank K (common F j)) :
    ∃ j ∈ S, j ≠ i ∧ finrank K (common F j) = 1 := by
  by_contra! h
  obtain ⟨a,ha,hai,_⟩ := third hr i i
  obtain ⟨A,hA⟩ := H.ne ha
  have hX : ratio (F i) < q ^ ((S.erase i).card * d) := by
    have hg := incidence_bound (C := A.val) (l := 1) (F i)
      (H.rank _ hi).1 (H.rank _ hi).2.le (fun B hb => (H.pair_bounds ha hi hai.symm hA hb).1)
    rw [qnum_one (field_gt_one K), mul_one,A.property] at hg
    have hd' : k a ≤ (S.erase i).card * d := by
      rw [card_erase_of_mem hi, Nat.sub_mul, one_mul]
      have := hk a ha
      omega
    apply hg.trans_lt
    apply lt_of_lt_of_le _ (pow_le_pow_right₀ (field_gt_one K).le hd')
    rw [qnum, div_lt_iff₀ (by linarith [card_ge_two K])]
    nlinarith [card_ge_two K, show 0 ≤ q^(k a) by positivity]
  have hrest : (∏ j ∈ S.erase i, ratio (F j)) ≤ (q ^ ((S.erase i).card * d))⁻¹ := by
    rw [Nat.mul_comm, pow_mul, ← inv_pow, ← prod_const]
    apply prod_le_prod₀ (fun j _ => ratio_nonneg _)
    intro j hj
    obtain ⟨hji,hj'⟩ := mem_erase.mp hj
    have h2 : 2 ≤ finrank K (common F j) :=
      lt_of_le_of_ne (hall _ hj' hji) (Ne.symm (h j hj' hji))
    exact plane_bound (F j) (H.rank _ hj').1 (H.rank _ hj').2 (by omega)
      (hk j hj') h2 fun B hb => Finset.inf_le hb
  have htot := H.large
  rw [← mul_prod_erase _ _ hi] at htot
  have h' := htot.trans (mul_le_mul_of_nonneg_left hrest (H.pos hi).le)
  rw [← div_eq_mul_inv, one_le_div (by positivity)] at h'
  exact hX.not_ge h'

lemma Critical.avoid_point (H : Critical F S) (hi : i ∈ S) (hj : j ∈ S)
    (hs : s ∈ S) (hsi : s ≠ i) (hji : j ≠ i) (hjs : j ≠ s)
    (P : Gr K V 1) (hp : common F j = P.val) :
    ∀ A ∈ F s, ∀ B ∈ F i, ¬ P.val ≤ B.val →
      2 ≤ finrank K (A.val ⊓ B.val : Submodule K V) := by
  intro A hA B hB hP
  by_contra! hn
  have he := H.line_forces hs hi hsi.symm hA hB (Nat.le_of_lt_succ hn) hj hjs hji
  have hle : A.val ⊓ B.val ≤ P.val := hp ▸ (show A.val ⊓ B.val ≤ common F j from Finset.le_inf he)
  have eq := Submodule.eq_of_le_of_finrank_le hle
    (P.property.le.trans (H.pair_bounds hs hi hsi.symm hA hB).1)
  exact hP (eq ▸ inf_le_right)

lemma avoiding_ratio {l : ℕ} (G : Finset (Gr K V l)) (P : Gr K V 1) (hl : 0 < l)
    (hln : l < n) : ratio G - 1 ≤ ratio (G \ star l P.val) := by
  rw [ratio_card G hln.le P, ratio_card _ hln.le P]
  have h := star_pos P hl hln.le
  rw [sub_le_iff_le_add, div_le_iff₀ h, add_mul, one_mul, div_mul_cancel₀ _ h.ne', ← Nat.cast_add,
    Nat.cast_le]
  exact card_le_card_sdiff_add_card

/-- The mixed-ratio case forces every rank to exceed the minimum codimension by at least two. -/
theorem Critical.small (H : Critical F S) (hr : 3 ≤ S.card) {d : ℕ}
    (hd : 2 ≤ d) (hn : n ≤ S.card * d) (hk : ∀ i ∈ S, k i ≤ n - d)
    (hlo : ∃ i ∈ S, ratio (F i) < 1) (hhi : ∃ i ∈ S, 1 < ratio (F i))
    (hs : ∃ i ∈ S, k i ≤ d + 1) : False := by
  obtain ⟨i,hi,hki⟩ := hs
  have hnd : d < n := by have := (H.rank _ hi).1; have := hk i hi; omega
  have hl (j : ι) (hj : j ∈ S) : k i + k j ≤ n + 1 := by have := hk j hj; omega
  obtain ⟨hx,hall⟩ := H.others hr hi hl hlo hhi
  obtain ⟨j,hj,hji,hj'⟩ := H.single_point hr hd hn hk hi (fun t ht hti => (hall t ht hti).1)
  let P : Gr K V 1 := ⟨common F j,hj'⟩
  obtain ⟨s,hs,hsi,hsj⟩ := third hr i j
  obtain ⟨hdim,hsmall⟩ := hall _ hs hsi
  obtain ⟨h1i,hni⟩ := H.rank _ hi
  obtain ⟨h1s,hns⟩ := H.rank _ hs
  have hproduct : 1 ≤ ratio (F s) * ratio (F i) := by
    have hsy : i ∈ S.erase s := mem_erase.mpr ⟨hsi.symm,hi⟩
    have h := H.large
    rw [← mul_prod_erase _ _ hs, ← mul_prod_erase _ _ hsy, ← mul_assoc] at h
    apply h.trans
    apply mul_le_of_le_one_right (mul_nonneg (ratio_nonneg _) (ratio_nonneg _))
    exact prod_le_one₀ (fun _ _ => ratio_nonneg _) (fun t ht =>
      (hall t (mem_of_mem_erase (mem_of_mem_erase ht)) (mem_erase.mp ht).1).2)
  let G := F i \ star (k i) P.val
  have hG := avoiding_ratio (F i) P h1i hni
  change ratio (F i) - 1 ≤ ratio G at hG
  have hGpos := lt_of_lt_of_le (sub_pos.mpr hx) hG
  obtain ⟨C,hC⟩ : G.Nonempty := by
    by_contra! he
    simp [he,ratio,dens] at hGpos
  have hpair : ∀ A ∈ F s, ∀ B ∈ G, 2 ≤ finrank K (A.val ⊓ B.val : Submodule K V) := by
    intro A ha B hb
    obtain ⟨hb',hnp⟩ := mem_sdiff.mp hb
    exact H.avoid_point hi hj hs hsi hji hsj.symm P rfl A ha B hb'
      (fun h => hnp ((star_iff P B).mpr h))
  obtain ⟨A,hA⟩ := H.ne hs
  have hki2 : 2 ≤ k i := (hpair A hA C hC).trans
    ((Submodule.finrank_mono inf_le_right).trans C.property.le)
  have hsbound := pair_ratio_bound (F s) G h1s h1i hns hni (t := 2)
    le_rfl hki2 (by have := hl _ hs; omega) hsmall hpair
  have hq : (4:ℝ) ≤ q^(2*((2:ℕ)-1)) := by
    norm_num
    nlinarith [card_ge_two K]
  have hlow : 3/4 ≤ ratio (F s) := by
    have hq' := (mul_le_mul_of_nonneg_left hq (mul_nonneg (ratio_nonneg (F s)) hGpos.le)).trans hsbound
    linarith only [hproduct,hq', mul_le_mul_of_nonneg_left hG (ratio_nonneg (F s))]
  obtain ⟨R,hR⟩ := Rigid.below (common F s) hdim
  exact hlow.not_gt (star_small R C (F s) h1i h1s hni hns (by have := hl _ hs; omega)
    (fun B hb => hR.trans (Finset.inf_le hb)) (fun B hb => hpair B hb C hC))

end FT
