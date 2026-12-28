module

public import BoundProof.First45.Rows

@[expose] public section

open Finset LastStretch One31
namespace First45
variable {α ε δ : ℝ} {z₀ r t n K g P₀ b P : ℕ} {D : Finset (Finset ℕ)}

namespace Bd
variable (B : Bd α ε δ z₀ r t n K g P₀ b P D)
include B

theorem dP : (P₀-1).choose (g-1) * (1 - 2*δ) ≤ (P.choose (g-1) : ℝ) := by
  have hg := B.hg; have hb := B.hb; have gP := B.gP'
  rcases Nat.eq_zero_or_pos b with h0 | h0
  · subst h0
    have : P₀ = P := by omega
    subst this
    have h1 : ((P₀-1).choose (g-1) : ℝ) ≤ P₀.choose (g-1) := by exact_mod_cast Nat.choose_le_choose _ (Nat.sub_le _ _)
    have := B.d0
    have h2 : (0:ℝ) ≤ (P₀-1).choose (g-1) := Nat.cast_nonneg _
    nlinarith
  have h := choose_avoid (P₀-1) (g-1) (b-1) (by omega)
  rw [show P₀ - 1 - (b-1) = P by omega] at h
  refine le_trans ?_ h
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h1 : ((b-1 : ℕ):ℝ) * (g-1 : ℕ) / (P₀-1 : ℕ) ≤ b * g / P₀ := by
    rcases Nat.eq_zero_or_pos (P₀-1) with h2 | h2
    · rw [h2]; simp; positivity
    have h2' : (0:ℝ) < (P₀-1 : ℕ) := by exact_mod_cast h2
    rw [div_le_div_iff₀ h2' B.p0, Nat.cast_sub hg, Nat.cast_sub (by omega : 1 ≤ P₀), Nat.cast_sub (by omega : 1 ≤ b)]
    have k1 : (g:ℝ) ≤ P₀ := by exact_mod_cast B.gP
    have k2 : (1:ℝ) ≤ b := by exact_mod_cast h0
    have k3 := B.g1
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr k2) (sub_nonneg.mpr k1), mul_nonneg (sub_nonneg.mpr k2) (sub_nonneg.mpr k3)]
  have h2 : (b:ℝ) * g / P₀ ≤ 2*δ := by rw [div_le_iff₀ B.p0]; exact B.bg
  linarith

/-- the members of rank `K + 1` with a second label among the bad ones -/
theorem two_bad (i : ℕ) (hi : i ∈ Ico P n) :
    (((rk n (K+g) P (K+1)).filter fun E => i ∈ E ∧ ∃ x ∈ Ico P P₀, x ≠ i ∧ x ∈ E).card : ℝ) ≤
      2*δ * ((n-P).choose K * P.choose (g-1)) := by
  classical
  have hg := B.hg; have hb := B.hb; have hPn : P ≤ n := by have := B.Pn; omega
  have hM : (0:ℝ) < (n-P : ℕ) := by
    have := mem_Ico.mp hi; exact_mod_cast (by omega : 0 < n - P)
  rcases K with _ | L
  · have : (rk n (0+g) P (0+1)).filter (fun E => i ∈ E ∧ ∃ x ∈ Ico P P₀, x ≠ i ∧ x ∈ E) = ∅ := by
      refine filter_eq_empty_iff.mpr fun E hE h => ?_
      obtain ⟨h1, x, hx, hxi, hxE⟩ := h
      obtain ⟨-, -, h2⟩ := mem_rk.mp hE
      have h3 : ({x, i} : Finset ℕ) ⊆ E \ range P := by
        intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact mem_sdiff.mpr ⟨hxE, by have := mem_Ico.mp hx; rw [mem_range]; omega⟩
        · rw [mem_singleton.mp hy]; exact mem_sdiff.mpr ⟨h1, by have := mem_Ico.mp hi; rw [mem_range]; omega⟩
      have := card_le_card h3
      rw [card_pair hxi] at this; omega
    rw [this]; have := B.d0; simp; positivity
  have hcov : ((rk n (L+1+g) P (L+1+1)).filter fun E => i ∈ E ∧ ∃ x ∈ Ico P P₀, x ≠ i ∧ x ∈ E) ⊆
      ((Ico P P₀).erase i).biUnion fun x => (rk n (L+2+(g-1)) P (L+2)).filter fun E => {x, i} ⊆ E \ range P := by
    intro E hE
    obtain ⟨h0, h1, x, hx, hxi, hxE⟩ := mem_filter.mp hE
    refine mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hxi, hx⟩, mem_filter.mpr ⟨by rwa [show L+2+(g-1) = L+1+g by omega], ?_⟩⟩
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact mem_sdiff.mpr ⟨hxE, by have := mem_Ico.mp hx; rw [mem_range]; omega⟩
    · rw [mem_singleton.mp hy]; exact mem_sdiff.mpr ⟨h1, by have := mem_Ico.mp hi; rw [mem_range]; omega⟩
  have hone : ∀ x ∈ (Ico P P₀).erase i, (((rk n (L+2+(g-1)) P (L+2)).filter fun E => {x, i} ⊆ E \ range P).card : ℝ) ≤
      (n-P-1).choose L * P.choose (g-1) := by
    intro x hx
    obtain ⟨hxi, hx⟩ := mem_erase.mp hx
    rw [card_filter_ind, sum_rk hPn]
    have h1 : ∀ G ∈ (range P).powersetCard (g-1), ∑ A ∈ (Ico P n).powersetCard (L+2), ind ({x, i} ⊆ (A ∪ G) \ range P) ≤ (n-P-1).choose L := by
      intro G hG
      have h2 : ∑ A ∈ (Ico P n).powersetCard (L+2), ind ({x, i} ⊆ (A ∪ G) \ range P) =
          ∑ A ∈ (Ico P n).powersetCard (L+2), ind ({x, i} ⊆ A) :=
        sum_congr rfl fun A hA => by rw [un_sdiff (mem_powersetCard.mp hA).1 (mem_powersetCard.mp hG).1]
      rw [h2, ← card_filter_ind, card_super ?_ (by rw [card_pair hxi]; omega), card_pair hxi, Nat.card_Ico]
      · exact_mod_cast Nat.choose_le_choose _ (by omega)
      · intro y hy
        have hP₀ : P₀ ≤ n := by have := B.hn; omega
        rcases mem_insert.mp hy with rfl | hy
        · have := mem_Ico.mp hx; exact mem_Ico.mpr ⟨this.1, by omega⟩
        · rw [mem_singleton.mp hy]; exact hi
    refine (sum_le_sum h1).trans_eq ?_
    rw [sum_const, card_powersetCard, card_range, nsmul_eq_mul, mul_comm]
  have h1 : (((rk n (L+1+g) P (L+1+1)).filter fun E => i ∈ E ∧ ∃ x ∈ Ico P P₀, x ≠ i ∧ x ∈ E).card : ℝ) ≤
      ∑ x ∈ (Ico P P₀).erase i, (((rk n (L+2+(g-1)) P (L+2)).filter fun E => {x, i} ⊆ E \ range P).card : ℝ) := by
    exact_mod_cast (card_le_card hcov).trans card_biUnion_le
  refine h1.trans ((sum_le_sum hone).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  have h2 : (((Ico P P₀).erase i).card : ℝ) ≤ b := by
    have := card_le_card (erase_subset i (Ico P P₀))
    rw [Nat.card_Ico, show P₀ - P = b by omega] at this; exact_mod_cast this
  have h3 := choose_pred (n-P) L (by exact_mod_cast hM)
  have h4 := B.avoidK
  have h5 : ((n-P-1).choose L : ℝ) = (L+1) / (n-P : ℕ) * (n-P).choose (L+1) := by field_simp; linarith
  push_cast at h4
  calc _ ≤ (b:ℝ) * ((n-P-1).choose L * P.choose (g-1)) := by gcongr
    _ = (b * (L+1) / (n-P : ℕ)) * ((n-P).choose (L+1) * P.choose (g-1)) := by rw [h5]; ring
    _ ≤ _ := by gcongr

/-- the members of rank `K + 1` through `i` without a second bad label -/
theorem one_bad (hb1 : 1 ≤ b) (i : ℕ) (hi : i ∈ Ico P n) :
    (((rk n (K+g) P (K+1)).filter fun E => E ∈ D ∧ i ∈ E ∧ ∀ x ∈ Ico P P₀, x ∈ E → x = i).card : ℝ) ≤
      ε * ((n-P₀).choose K * (P₀-1).choose (g-1)) := by
  classical
  have hg := B.hg; have hb := B.hb; have hP₀n : P₀ ≤ n := by have := B.hn; omega
  obtain ⟨i1, i2⟩ := mem_Ico.mp hi
  -- the bad label that replaces `i`
  obtain ⟨y, y1, y2, y3⟩ : ∃ y, P ≤ y ∧ y < P₀ ∧ (y = i ∨ (y < i ∧ P₀ ≤ i)) := by
    rcases Nat.lt_or_ge i P₀ with h | h
    · exact ⟨i, i1, h, .inl rfl⟩
    · exact ⟨P₀ - 1, by omega, by omega, .inr ⟨by omega, h⟩⟩
  have hbad := B.bad y y1 y2
  have hK := B.Kn
  have hc1 : g - 1 ≤ ((range P₀).erase y).card := by
    rw [card_erase_of_mem (mem_range.mpr y2), card_range]; have := B.gP; omega
  have hc2 : K ≤ (Ico P₀ n).card := by rwa [Nat.card_Ico]
  -- `dgr` as a count of pairs
  let Q := (((range P₀).erase y).powersetCard (g-1) ×ˢ (Ico P₀ n).powersetCard K).filter fun p => p.2 ∪ insert y p.1 ∈ D
  have hQ : (Q.card : ℝ) = ((n-P₀).choose K * (P₀-1).choose (g-1)) * dgr n P₀ K g D y := by
    have h1 := choose_pos' hc1; have h2 := choose_pos' hc2
    have e : (Q.card : ℝ) = ∑ G ∈ ((range P₀).erase y).powersetCard (g-1), ∑ A ∈ (Ico P₀ n).powersetCard K, ind (A ∪ insert y G ∈ D) := by
      simp only [Q]
      rw [← sum_product', card_filter]; push_cast
      refine sum_congr rfl fun p _ => ?_
      by_cases h : p.2 ∪ insert y p.1 ∈ D
      · rw [ind_of h, ite_eq_left h]
      · rw [ind_not h, ite_eq_right h]
    rw [e, dgr]; unfold avg
    rw [card_erase_of_mem (mem_range.mpr y2), card_range] at h1 ⊢
    rw [Nat.card_Ico] at h2 ⊢
    rw [← sum_div]; field_simp
  have hle : (((rk n (K+g) P (K+1)).filter fun E => E ∈ D ∧ i ∈ E ∧ ∀ x ∈ Ico P P₀, x ∈ E → x = i).card) ≤ Q.card := by
    refine card_le_card_of_injOn (fun E => (E ∩ range P, (E \ range P).erase i)) ?_ ?_
    · intro E hE
      obtain ⟨h0, h1, h2, h3⟩ := mem_filter.mp (mem_coe.mp hE)
      obtain ⟨h4, h5, h6⟩ := mem_rk.mp h0
      have hiE : i ∈ E \ range P := mem_sdiff.mpr ⟨h2, by rw [mem_range]; omega⟩
      have h7 := card_sdiff_add_card_inter E (range P)
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, mem_powersetCard.mpr ⟨?_, ?_⟩⟩, ?_⟩)
      · intro x hx
        have := mem_range.mp (mem_inter.mp hx).2
        exact mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
      · change (E ∩ range P).card = g - 1; omega
      · intro x hx
        obtain ⟨hx1, hx2⟩ := mem_erase.mp hx
        obtain ⟨hx3, hx4⟩ := mem_sdiff.mp hx2
        rw [mem_range] at hx4
        refine mem_Ico.mpr ⟨?_, mem_range.mp (h4 hx3)⟩
        by_contra h
        exact hx1 (h3 x (mem_Ico.mpr ⟨by omega, by omega⟩) hx3)
      · change ((E \ range P).erase i).card = K
        rw [card_erase_of_mem hiE]; omega
      · have e : ∀ z, (E \ range P).erase i ∪ insert z (E ∩ range P) = insert z (E.erase i) := by
          intro z
          rw [union_insert]; congr 1
          ext x; simp only [mem_union, mem_erase, mem_sdiff, mem_inter, mem_range]
          constructor
          · rintro (⟨h, h', -⟩ | ⟨h, h'⟩)
            · exact ⟨h, h'⟩
            · exact ⟨by omega, h⟩
          · rintro ⟨h, h'⟩; by_cases hx : x < P
            · exact .inr ⟨h', hx⟩
            · exact .inl ⟨h, h', hx⟩
        change (E \ range P).erase i ∪ insert y (E ∩ range P) ∈ D
        rw [e]
        rcases y3 with rfl | ⟨y3, y4⟩
        · rwa [insert_erase h2]
        · refine B.F.left E h1 i h2 y y3 fun h => ?_
          have := h3 y (mem_Ico.mpr ⟨y1, y2⟩) h; omega
    · intro E hE E' hE' h
      have a1 := (mem_filter.mp (mem_coe.mp hE)).2.2.1
      have a2 := (mem_filter.mp (mem_coe.mp hE')).2.2.1
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
      simp only at h1 h2
      have hiP : i ∉ range P := by rw [mem_range]; omega
      have h3 : E \ range P = E' \ range P := by
        rw [← insert_erase (mem_sdiff.mpr ⟨a1, hiP⟩), h2, insert_erase (mem_sdiff.mpr ⟨a2, hiP⟩)]
      rw [← sdiff_union_inter E (range P), h1, h3, sdiff_union_inter]
  calc _ ≤ (Q.card : ℝ) := by exact_mod_cast hle
    _ = _ := hQ
    _ ≤ ((n-P₀).choose K * (P₀-1).choose (g-1)) * ε := by gcongr
    _ = _ := mul_comm _ _

/-- **Claim**: few members of rank `K + 1` contain a given label of the block -/
theorem claim (hb1 : 1 ≤ b) (i : ℕ) (hi : i ∈ Ico P n) :
    (((rk n (K+g) P (K+1)).filter fun E => E ∈ D ∧ i ∈ E).card : ℝ) ≤ 2*ε * ((n-P).choose K * P.choose (g-1)) := by
  classical
  have h1 := B.two_bad i hi
  have h2 := B.one_bad hb1 i hi
  have h3 : ((rk n (K+g) P (K+1)).filter fun E => E ∈ D ∧ i ∈ E) ⊆
      ((rk n (K+g) P (K+1)).filter fun E => i ∈ E ∧ ∃ x ∈ Ico P P₀, x ≠ i ∧ x ∈ E) ∪
      ((rk n (K+g) P (K+1)).filter fun E => E ∈ D ∧ i ∈ E ∧ ∀ x ∈ Ico P P₀, x ∈ E → x = i) := by
    intro E hE
    obtain ⟨h0, h1, h2⟩ := mem_filter.mp hE
    by_cases h : ∃ x ∈ Ico P P₀, x ≠ i ∧ x ∈ E
    · exact mem_union_left _ (mem_filter.mpr ⟨h0, h2, h⟩)
    · push Not at h
      exact mem_union_right _ (mem_filter.mpr ⟨h0, h1, h2, fun x hx hxE => by_contra fun hn => h x hx hn hxE⟩)
  have h4 := (Nat.cast_le (α := ℝ)).mpr ((card_le_card h3).trans (card_union_le _ _))
  rw [Nat.cast_add] at h4
  refine h4.trans ((add_le_add h1 h2).trans ?_)
  have h5 : ((n-P₀).choose K : ℝ) ≤ (n-P).choose K := by
    exact_mod_cast Nat.choose_le_choose _ (by have := B.hb; omega)
  have h6 := B.dP
  have h7 := B.d3; have h8 := B.e0; have h9 := B.d0; have h10 := B.d4
  have h11 : ((P₀-1).choose (g-1) : ℝ) ≤ 1.001 * P.choose (g-1) := by
    have : (0:ℝ) ≤ (P₀-1).choose (g-1) := Nat.cast_nonneg _
    nlinarith
  calc _ ≤ 2*δ * ((n-P).choose K * P.choose (g-1)) + ε * ((n-P).choose K * (1.001 * P.choose (g-1))) := by gcongr
    _ = (2*δ + 1.001*ε) * ((n-P).choose K * P.choose (g-1)) := by ring
    _ ≤ _ := by gcongr; linarith

/-- the size lost by the larger block -/
theorem size_gain : ((model n (K+g) P K).card : ℝ) + (1 - 2*δ) * (b * (g/P)) * ((n-P).choose K * P.choose g) ≤
    (model n (K+g) P₀ K).card := by
  classical
  have hg := B.hg; have hb := B.hb; have hP₀n : P₀ ≤ n := by have := B.hn; omega
  let T := (Ico P P₀) ×ˢ ((Ico P₀ n).powersetCard K ×ˢ (range P).powersetCard (g-1))
  let e : ℕ × Finset ℕ × Finset ℕ → Finset ℕ := fun p => insert p.1 (p.2.1 ∪ p.2.2)
  have hT : T.card = b * ((n-P₀).choose K * P.choose (g-1)) := by
    simp only [T]; rw [card_product, card_product, card_powersetCard, card_powersetCard, Nat.card_Ico, Nat.card_Ico, card_range]
    congr 1; omega
  have key : ∀ p ∈ T, e p \ range P₀ = p.2.1 ∧ (e p ∩ Ico P P₀) = {p.1} ∧ e p ∩ range P = p.2.2 := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    obtain ⟨h2, h3⟩ := mem_product.mp h2
    have h1 := mem_Ico.mp h1
    have h2 := (mem_powersetCard.mp h2).1
    have h3 := (mem_powersetCard.mp h3).1
    have k2 : ∀ x ∈ p.2.1, P₀ ≤ x := fun x hx => (mem_Ico.mp (h2 hx)).1
    have k3 : ∀ x ∈ p.2.2, x < P := fun x hx => mem_range.mp (h3 hx)
    refine ⟨?_, ?_, ?_⟩ <;> ext x <;> simp only [e, mem_sdiff, mem_inter, mem_insert, mem_union, mem_range, mem_Ico, mem_singleton]
    · constructor
      · rintro ⟨h | h | h, h'⟩
        · omega
        · exact h
        · have := k3 x h; omega
      · intro h; exact ⟨.inr (.inl h), by have := k2 x h; omega⟩
    · constructor
      · rintro ⟨h | h | h, h'⟩
        · exact h
        · have := k2 x h; omega
        · have := k3 x h; omega
      · rintro rfl; exact ⟨.inl rfl, h1⟩
    · constructor
      · rintro ⟨h | h | h, h'⟩
        · omega
        · have := k2 x h; omega
        · exact h
      · intro h; exact ⟨.inr (.inr h), k3 x h⟩
  have h1 : (T.image e).card = T.card := by
    refine card_image_of_injOn fun p hp q hq h => ?_
    obtain ⟨p1, p2, p3⟩ := key p hp
    obtain ⟨q1, q2, q3⟩ := key q hq
    change e p = e q at h
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [h, q2] at p2; exact (singleton_inj.mp p2).symm
    · rw [← p1, h, q1]
    · rw [← p3, h, q3]
  have h2 : Disjoint (model n (K+g) P K) (T.image e) := by
    refine disjoint_left.mpr fun X hX hX' => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hX'
    obtain ⟨p1, p2, -⟩ := key p hp
    obtain ⟨-, -, h3⟩ := mem_model.mp hX
    obtain ⟨h4, h5⟩ := mem_product.mp hp
    have h5 := (mem_powersetCard.mp (mem_product.mp h5).1).2
    have h6 := cut_low (v := P) (P := P₀) (by omega) (e p)
    rw [p1, p2, h5, card_singleton] at h6; omega
  have h3 : model n (K+g) P K ∪ T.image e ⊆ model n (K+g) P₀ K := by
    refine union_subset (fun X hX => ?_) fun X hX => ?_
    · obtain ⟨x1, x2, x3⟩ := mem_model.mp hX
      exact mem_model.mpr ⟨x1, x2, (card_le_card (sdiff_subset_sdiff Subset.rfl (range_mono (by omega)))).trans x3⟩
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hX
      obtain ⟨p1, p2, p3⟩ := key p hp
      obtain ⟨h4, h5⟩ := mem_product.mp hp
      obtain ⟨h5, h6⟩ := mem_product.mp h5
      obtain ⟨h5, h5'⟩ := mem_powersetCard.mp h5
      obtain ⟨h6, h6'⟩ := mem_powersetCard.mp h6
      have h4 := mem_Ico.mp h4
      refine mem_model.mpr ⟨?_, ?_, by rw [p1]; omega⟩
      · refine insert_subset (mem_range.mpr (by omega)) (union_subset (fun x hx => ?_) (h6.trans (range_mono (by omega))))
        exact mem_range.mpr (mem_Ico.mp (h5 hx)).2
      · have h7 := cut_low (v := P) (P := P₀) (by omega) (e p)
        have h8 := card_sdiff_add_card_inter (e p) (range P)
        rw [p1, p2, h5', card_singleton] at h7
        rw [p3, h6'] at h8; omega
  have h4 := card_le_card h3
  rw [card_union_of_disjoint h2, h1, hT] at h4
  have h4' : ((model n (K+g) P K).card : ℝ) + b * ((n-P₀).choose K * P.choose (g-1)) ≤ (model n (K+g) P₀ K).card := by exact_mod_cast h4
  refine le_trans ?_ h4'
  have h5 := choose_avoid (n-P) K b (by omega)
  rw [show n - P - b = n - P₀ by omega] at h5
  have h6 := B.avoidK
  have h7 : (1 - 2*δ) * (n-P).choose K ≤ ((n-P₀).choose K : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) h5
  have h8 : (g:ℝ)/P * P.choose g ≤ P.choose (g-1) := by
    have hd := choose_down (N := P) (k := g-1) (by have := B.gP'; omega)
    have e1 : ((g-1 : ℕ):ℝ) = g - 1 := by rw [Nat.cast_sub hg]; push_cast; ring
    rw [Nat.sub_add_cancel hg, e1] at hd
    rw [div_mul_eq_mul_div, div_le_iff₀ B.Ppos]
    have : (0:ℝ) ≤ P.choose (g-1) := Nat.cast_nonneg _
    have := B.g1
    nlinarith
  have h9 := B.d4
  refine add_le_add le_rfl ?_
  calc _ = b * (((1 - 2*δ) * (n-P).choose K) * ((g:ℝ)/P * P.choose g)) := by ring
    _ ≤ _ := by gcongr

end Bd
end First45
