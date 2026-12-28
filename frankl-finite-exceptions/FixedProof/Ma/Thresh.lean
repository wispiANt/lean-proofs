module

public import FixedProof.Ma.Third

@[expose] public section

/-! Ma, arXiv:2612.29659, Section 5: (5.11) and (5.6), by thresholds. -/
open Finset
namespace Ma
variable {n d m p r t s i : ℕ}

/-- the numerical conditions (5.9) and (5.10) on the weights `α_j`, with `τ = t - (r - 1)` -/
structure Alp (r t s : ℕ) (α : ℕ → ℝ) : Prop where
  ht : r ≤ t + 1
  pos : ∀ j < r - 1, 0 < α j
  le : ∀ j < r - 1, α j * s ≤ 1
  zero : (r : ℝ) - 1 ≤ α 0 * (t - (r - 1))
  mid : ∀ i, 2 ≤ i → i ≤ r - 2 → i ≤ s → 1 ≤ α (i - 1) * (t - (r - 1))
  last : 1 ≤ α (r - 2) * (t - 1 + (r - 1) * s)
  tau : (s : ℝ) ≤ t - (r - 1)

namespace Stage
variable {e : Fin n} {D : Family n}

/-- Ma's `R_z` -/
noncomputable def Rz (p : ℕ) (e : Fin n) (D : Family n) (z : Fin n) : Family n := (Rs p e D).filter (z ∈ ·)

theorem mem_Rz {z : Fin n} {F : PointSet n} : F ∈ Rz p e D z ↔ F ∈ Rs p e D ∧ z ∈ F := by simp [Rz]

/-- if a selected family is replaced by a marked one, count with one extra copy of `F₀` -/
theorem extra {I J : Family n} (F₀ : PointSet n) (h : I.Nonempty → I.card < J.card) :
    ∑ F ∈ I, (if F = F₀ then (2 : ℝ) else 1) ≤ J.card := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp
  have h1 : ∑ F ∈ I, (if F = F₀ then (2 : ℝ) else 1) = I.card + ∑ F ∈ I, (if F = F₀ then (1 : ℝ) else 0) := by
    rw [card_eq_sum_ones, Nat.cast_sum, ← sum_add_distrib]
    exact sum_congr rfl fun F _ => by split_ifs <;> norm_num
  have h2 : ∑ F ∈ I, (if F = F₀ then (1 : ℝ) else 0) ≤ 1 := by
    rw [sum_ite_eq']; split_ifs <;> norm_num
  have h3 : (I.card : ℝ) + 1 ≤ J.card := by exact_mod_cast h hne
  linarith

theorem tr_pos {z : Fin n} (hz : z ∈ Tp p e) {W : PointSet n} (h : z ∈ W) : 1 ≤ tr p e W :=
  card_pos.mpr ⟨z, mem_inter.mpr ⟨h, hz⟩⟩

theorem tr_lt (S : Stage r t m p s e D) {z : Fin n} (hz : z ∈ Tp p e) {F : PointSet n} (h : z ∉ F) : tr p e F < r - 1 := by
  rw [← S.card_Tp]
  exact card_lt_card ⟨inter_subset_right, fun h' => h (mem_inter.mp (h' hz)).1⟩

/-- the additional deletions, summed over `B` -/
theorem ee_sum (z : Fin n) (hz : z ∈ Tp p e) : ∑ B ∈ (Gout p e D z).filter (fun F => tr p e F = 0), (ee r t p e D z B : ℝ) =
    ∑ W ∈ Gin p e D z, if tr p e W = 1 ∧ t - (r - 1) ≤ mu p e D z W then ((seg n p \ W).card : ℝ) - mu p e D z W else 0 := by
  have h := swap (D := D) z hz fun F U => if tr p e F = 0 ∧ t - (r - 1) ≤ mu p e D z U then 1 else 0
  have e1 : ∀ F, ∑ x ∈ (F ∩ seg n p).filter (fun x => insert z (F.erase x) ∈ Gs p e D),
      (if tr p e F = 0 ∧ t - (r - 1) ≤ mu p e D z (insert z (F.erase x)) then (1 : ℝ) else 0) =
      if tr p e F = 0 then (ee r t p e D z F : ℝ) else 0 := fun F => by
    by_cases h0 : tr p e F = 0
    · simp only [h0, true_and, ite_true]
      rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_one, ee]
    · simp [h0]
  rw [sum_filter, ← sum_congr rfl fun F _ => e1 F, h]
  refine sum_congr rfl fun W hW => ?_
  have h2 := (mem_Gin.mp hW).2
  have e2 : ∀ y ∈ (seg n p \ W).filter (fun y => insert y (W.erase z) ∈ Gs p e D),
      (if tr p e (insert y (W.erase z)) = 0 ∧ t - (r - 1) ≤ mu p e D z W then (1 : ℝ) else 0) =
      if tr p e W = 1 ∧ t - (r - 1) ≤ mu p e D z W then 1 else 0 := fun y hy => by
    have h3 := (trace_out (mem_sdiff.mp (mem_filter.mp hy).1).1 hz h2).1
    congr 1
    rw [← h3]; simp
  rw [sum_congr rfl e2, sum_const, nsmul_eq_mul, mu_add]
  split_ifs <;> simp

/-- **(5.11)**, with one extra copy of a chosen `F₀` on the left -/
theorem five_eleven (S : Stage r t m p s e D) {α : ℕ → ℝ} (hα : Alp r t s α) {z : Fin n} (hz : z ∈ Tp p e) (F₀ : PointSet n) :
    ∑ F ∈ Gout p e D z, (if F = F₀ then (2 : ℝ) else 1) * (α (tr p e F) * el p e D z F) ≤
    (Rz p e D z).card + ∑ W ∈ Gin p e D z, α (tr p e W - 1) * mu p e D z W := by
  classical
  have hr := S.G.hr; have hs := S.hs
  have rR : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have sR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have tau := hα.tau
  set H : ℝ := t - 1 + (r - 1) * s with hH
  have hτ : ((t - (r - 1) : ℕ) : ℝ) = t - (r - 1) := by
    rw [Nat.cast_sub (by have := hα.ht; omega), Nat.cast_sub (by omega)]; simp
  have hHs : (r - 1) * (s : ℝ) ≤ H - s := by rw [hH]; linarith
  have hHs' : 0 < H - s := by nlinarith
  let θ : PointSet n → ℝ := fun F => α (tr p e F) * el p e D z F
  let lam : PointSet n → ℝ := fun W => α (tr p e W - 1) * mu p e D z W
  let η : PointSet n → ℝ := fun B => (r - 2) * ee r t p e D z B / (H - s)
  let y : PointSet n → ℝ := fun W => if W ∈ Gs p e D then min 1 (lam W) else 1
  have apos : ∀ F ∈ Gout p e D z, 0 < α (tr p e F) := fun F hF => hα.pos _ (S.tr_lt hz (mem_Gout.mp hF).2)
  have lpos : ∀ W ∈ Gin p e D z, 0 < α (tr p e W - 1) := fun W _ => hα.pos _ (by have := S.tr_le W; omega)
  have θ0 : ∀ F ∈ Gout p e D z, 0 ≤ θ F := fun F hF => mul_nonneg (apos F hF).le (Nat.cast_nonneg _)
  have θ1 : ∀ F ∈ Gout p e D z, θ F ≤ 1 := fun F hF => by
    have h1 : el p e D z F ≤ s := by
      rw [← S.size F (gs_piv (mem_Gout.mp hF).1)]
      exact card_le_card ((filter_subset _ _).trans inter_subset_left)
    have h2 : (el p e D z F : ℝ) ≤ s := by exact_mod_cast h1
    exact (mul_le_mul_of_nonneg_left h2 (apos F hF).le).trans (hα.le _ (S.tr_lt hz (mem_Gout.mp hF).2))
  have lam0 : ∀ W ∈ Gin p e D z, 0 ≤ lam W := fun W hW => mul_nonneg (lpos W hW).le (Nat.cast_nonneg _)
  have η0 : ∀ B, 0 ≤ η B := fun B => div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hHs'.le
  have dRG : Disjoint (Rz p e D z) (Gin p e D z) := disjoint_left.mpr fun F h1 h2 =>
    (mem_Rs.mp (mem_Rz.mp h1).1).2 (mem_Gs.mp (mem_Gin.mp h2).1).2
  -- the pivots that contain `z`
  have cases : ∀ F ∈ Piv e D, z ∈ F → F ∈ Rz p e D z ∨ F ∈ Gin p e D z := fun F hF hzF => by
    by_cases h : Gd p e D F
    · exact Or.inr (mem_Gin.mpr ⟨mem_Gs.mpr ⟨hF, h⟩, hzF⟩)
    · exact Or.inl (mem_Rz.mpr ⟨mem_Rs.mpr ⟨hF, h⟩, hzF⟩)
  have key := cake (Gout p e D z) (Rz p e D z ∪ Gin p e D z) ((Gout p e D z).filter fun F => tr p e F = 0)
    (fun F => if F = F₀ then (2 : ℝ) else 1) θ (fun _ => 1) y (fun B => min 1 (η B)) 1 zero_le_one
    (fun F hF => ⟨θ0 F hF, θ1 F hF⟩)
    (fun W hW => by
      simp only [y]; split_ifs with h
      · refine ⟨le_min zero_le_one (lam0 W ?_), min_le_left _ _⟩
        rcases mem_union.mp hW with h1 | h1
        · exact absurd (mem_Gs.mp h).2 (mem_Rs.mp (mem_Rz.mp h1).1).2
        · exact h1
      · exact ⟨zero_le_one, le_rfl⟩)
    (fun B _ => ⟨le_min zero_le_one (η0 B), min_le_left _ _⟩) (fun u hu hu1 => by
      set I := (Gout p e D z).filter fun F => u < θ F with hI
      set J₁ := (Rz p e D z ∪ Gin p e D z).filter fun W => u < y W with hJ₁
      set J₂ := (((Gout p e D z).filter fun F => tr p e F = 0).filter fun B => 1 - min 1 (η B) < u).filter fun B => θ B ≤ u with hJ₂
      have main : I.Nonempty → I.card < (J₁ ∪ J₂).card := fun hne => by
        refine S.exch I (fun F hF => gs_piv (mem_Gout.mp (mem_filter.mp hF).1).1) (J₁ ∪ J₂) (fun F hF => ?_) ?_ hne ?_
        · rcases mem_union.mp hF with h1 | h1
          · rcases mem_union.mp (mem_filter.mp h1).1 with h2 | h2
            · exact (mem_Rs.mp (mem_Rz.mp h2).1).1
            · exact gs_piv (mem_Gin.mp h2).1
          · exact gs_piv (mem_Gout.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp h1).1).1).1).1
        · refine disjoint_left.mpr fun F h1 h2 => ?_
          obtain ⟨h3, h4⟩ := mem_filter.mp h1
          rcases mem_union.mp h2 with h5 | h5
          · have hzF := (mem_Gout.mp h3).2
            rcases mem_union.mp (mem_filter.mp h5).1 with h6 | h6
            · exact hzF (mem_Rz.mp h6).2
            · exact hzF (mem_Gin.mp h6).2
          · exact absurd h4 (not_lt.mpr (mem_filter.mp h5).2)
        · rintro X hX ⟨i, hi⟩
          obtain ⟨h1, h2⟩ := mem_filter.mp hi
          obtain ⟨hF, hzF⟩ := mem_Gout.mp h1
          have hel : 0 < el p e D z (X i) := by
            by_contra h0
            have : θ (X i) = 0 := by simp only [θ]; rw [show el p e D z (X i) = 0 by omega]; simp
            linarith
          obtain ⟨j, hij, hzj, hmu, hout⟩ := S.mu_ge hX hF hz hzF hel
          rcases cases _ (S.G.crt_piv hX j) hzj with h3 | h3
          · refine ⟨j, mem_union_left _ (mem_filter.mpr ⟨mem_union_left _ h3, ?_⟩)⟩
            simp only [y]; rw [ite_eq_right fun h => (mem_Rs.mp (mem_Rz.mp h3).1).2 (mem_Gs.mp h).2]; exact hu1
          have hW := (mem_Gin.mp h3).1
          by_cases hlam : u < lam (X j)
          · refine ⟨j, mem_union_left _ (mem_filter.mpr ⟨mem_union_right _ h3, ?_⟩)⟩
            simp only [y]; rw [ite_eq_left hW]; exact lt_min hu1 hlam
          have hlam := not_lt.mp hlam
          have t1 := tr_pos hz hzj
          have t2 := S.tr_le (X j)
          have t3 : tr p e (X j) ≤ s := by have := S.piv_card (gs_piv hW); omega
          have hmu' : (t : ℝ) - (r - 1) ≤ mu p e D z (X j) := by rw [← hτ]; exact_mod_cast le_trans (Nat.le_add_left _ _) hmu
          have hlow := mul_le_mul_of_nonneg_left hmu' (lpos _ h3).le
          have htr : tr p e (X j) = r - 1 := by
            by_contra hne
            rcases t1.eq_or_lt with h4 | h4
            · have := hα.zero; rw [← h4] at hlow
              have : lam (X j) = α (1 - 1) * mu p e D z (X j) := by simp only [lam]; rw [← h4]
              rw [this] at hlam; simp only [Nat.sub_self] at hlam hlow; linarith
            · have := hα.mid _ h4 (by omega) t3
              have h5 : lam (X j) = α (tr p e (X j) - 1) * mu p e D z (X j) := rfl
              rw [h5] at hlam; linarith
          have trF : tr p e (X i) = 0 := by
            have hT : Tp p e ⊆ X j := by
              have h1 : X j ∩ Tp p e = Tp p e := eq_of_subset_of_card_le inter_subset_right (by rw [S.card_Tp]; exact htr.ge)
              rw [← h1]; exact inter_subset_left
            exact (S.low (S.G.crt_piv hX i) ((S.G.crt_disj hX hij).mono_right hT)).2.1
          have hθi : θ (X i) = α 0 * el p e D z (X i) := by simp only [θ]; rw [trF]
          obtain ⟨l, l1, l2, l3, l4, l5⟩ := S.third hX hij hz hzj hF hW htr hel hout (a₀ := α 0) (aH := α (r - 2)) (u := u) hH
            (hα.pos 0 (by omega)) (hα.le 0 (by omega)) hα.last hu1 (by rw [← hθi]; exact h2)
            (by have h5 : lam (X j) = α (tr p e (X j) - 1) * mu p e D z (X j) := rfl
                rw [h5, htr, show r - 1 - 1 = r - 2 by omega] at hlam; exact hlam)
          refine ⟨l, mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Gout.mpr ⟨l1, l3⟩, l2⟩, ?_⟩, ?_⟩)⟩
          · have l5 : 1 - u < η (X l) := l5
            rcases min_choice 1 (η (X l)) with h5 | h5 <;> rw [h5] <;> linarith
          · simp only [θ]; rw [l2]; exact l4
      rw [← sum_filter, ← sum_filter, ← sum_filter]
      refine (extra F₀ main).trans ?_
      rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
      have h1 : (J₁ ∪ J₂).card ≤ J₁.card + J₂.card := card_union_le _ _
      have h2 := card_le_card (filter_subset (fun B => θ B ≤ u) (((Gout p e D z).filter fun F => tr p e F = 0).filter fun B => 1 - min 1 (η B) < u))
      exact_mod_cast h1.trans (Nat.add_le_add_left h2 _))
  refine key.trans ?_
  rw [sum_union dRG]
  have e1 : ∑ W ∈ Rz p e D z, 1 * y W = (Rz p e D z).card := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl fun W hW => ?_
    simp only [y]; rw [ite_eq_right fun h => (mem_Rs.mp (mem_Rz.mp hW).1).2 (mem_Gs.mp h).2]; simp
  have e2 : ∑ W ∈ Gin p e D z, 1 * y W = ∑ W ∈ Gin p e D z, min 1 (lam W) := sum_congr rfl fun W hW => by
    simp only [y]; rw [ite_eq_left (mem_Gin.mp hW).1, one_mul]
  have e3 : ∑ B ∈ (Gout p e D z).filter (fun F => tr p e F = 0), min 1 (η B) ≤
      ∑ W ∈ Gin p e D z, (r - 2) / (H - s) *
        if tr p e W = 1 ∧ t - (r - 1) ≤ mu p e D z W then ((seg n p \ W).card : ℝ) - mu p e D z W else 0 := by
    rw [← mul_sum, ← ee_sum z hz, mul_sum]
    refine sum_le_sum fun B _ => (min_le_right _ _).trans (le_of_eq ?_)
    simp only [η]; ring
  rw [e1, e2, add_assoc]
  refine add_le_add le_rfl ((add_le_add le_rfl e3).trans ?_)
  rw [← sum_add_distrib]
  refine sum_le_sum fun W hW => ?_
  change min 1 (lam W) + _ ≤ lam W
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    have h3 : (t : ℝ) - (r - 1) ≤ mu p e D z W := by rw [← hτ]; exact_mod_cast h2
    have h4 : ((seg n p \ W).card : ℝ) - mu p e D z W ≤ (r - 1) * s := by
      have pR : (p : ℝ) = t + r * (s - 1) := by
        have := congrArg (Nat.cast : ℕ → ℝ) S.p_eq
        push_cast [Nat.cast_sub hs] at this; exact this
      rw [S.gs_out (mem_Gin.mp hW).1, h1, pR]
      push_cast; linarith
    have h5 : (r - 2) / (H - s) * (((seg n p \ W).card : ℝ) - mu p e D z W) ≤ r - 2 := by
      have h6 := mul_le_mul_of_nonneg_left (h4.trans hHs) (show 0 ≤ (r - 2) / (H - s) from div_nonneg (by linarith) hHs'.le)
      rwa [div_mul_cancel₀ _ hHs'.ne'] at h6
    have h6 : lam W = α 0 * mu p e D z W := by simp only [lam]; rw [h1]
    have h7 : (r : ℝ) - 1 ≤ lam W := by
      rw [h6]; exact hα.zero.trans (mul_le_mul_of_nonneg_left h3 (hα.pos 0 (by omega)).le)
    have := min_le_left 1 (lam W)
    linarith
  · rw [mul_zero, add_zero]; exact min_le_right _ _

/-- **(5.6)**, with one extra copy of `F₀` -/
theorem five_six (S : Stage r t m p s e D) {z : Fin n} (hz : z ∈ Tp p e) (F₀ : PointSet n) :
    ∑ F ∈ (Gout p e D z).filter (fun F => tr p e F = 0), (if F = F₀ then (2 : ℝ) else 1) * (el p e D z F / s) ≤
    (Rz p e D z).card + ∑ W ∈ Gin p e D z, if tr p e W = 1 then (mu p e D z W : ℝ) / s else 1 := by
  classical
  have hs := S.hs
  have sR : (0 : ℝ) < s := by exact_mod_cast hs
  let y : PointSet n → ℝ := fun W => if W ∈ Gs p e D ∧ tr p e W = 1 then min 1 ((mu p e D z W : ℝ) / s) else 1
  have dRG : Disjoint (Rz p e D z) (Gin p e D z) := disjoint_left.mpr fun F h1 h2 =>
    (mem_Rs.mp (mem_Rz.mp h1).1).2 (mem_Gs.mp (mem_Gin.mp h2).1).2
  have key := cake ((Gout p e D z).filter fun F => tr p e F = 0) (Rz p e D z ∪ Gin p e D z) (∅ : Family n)
    (fun F => if F = F₀ then (2 : ℝ) else 1) (fun F => (el p e D z F : ℝ) / s) (fun _ => 1) y (fun _ => 0) 1 zero_le_one
    (fun F hF => ⟨by positivity, by
      have h1 : el p e D z F ≤ s := by
        rw [← S.size F (gs_piv (mem_Gout.mp (mem_filter.mp hF).1).1)]
        exact card_le_card ((filter_subset _ _).trans inter_subset_left)
      rw [div_le_one sR]; exact_mod_cast h1⟩)
    (fun W _ => by
      simp only [y]; split_ifs with h
      · exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
      · exact ⟨zero_le_one, le_rfl⟩) (by simp) (fun u hu hu1 => by
      set I := ((Gout p e D z).filter fun F => tr p e F = 0).filter fun F => u < (el p e D z F : ℝ) / s with hI
      set J := (Rz p e D z ∪ Gin p e D z).filter fun W => u < y W with hJ
      have main : I.Nonempty → I.card < J.card := fun hne => by
        refine S.exch I (fun F hF => gs_piv (mem_Gout.mp (mem_filter.mp (mem_filter.mp hF).1).1).1) J (fun F hF => ?_) ?_ hne ?_
        · rcases mem_union.mp (mem_filter.mp hF).1 with h2 | h2
          · exact (mem_Rs.mp (mem_Rz.mp h2).1).1
          · exact gs_piv (mem_Gin.mp h2).1
        · refine disjoint_left.mpr fun F h1 h5 => ?_
          have hzF := (mem_Gout.mp (mem_filter.mp (mem_filter.mp h1).1).1).2
          rcases mem_union.mp (mem_filter.mp h5).1 with h6 | h6
          · exact hzF (mem_Rz.mp h6).2
          · exact hzF (mem_Gin.mp h6).2
        · rintro X hX ⟨i, hi⟩
          obtain ⟨h1, h2⟩ := mem_filter.mp hi
          obtain ⟨hF, hzF⟩ := mem_Gout.mp (mem_filter.mp h1).1
          have hel : 0 < el p e D z (X i) := by
            by_contra h0
            rw [show el p e D z (X i) = 0 by omega] at h2; simp at h2; linarith
          obtain ⟨j, hij, hzj, hmu, -⟩ := S.mu_ge hX hF hz hzF hel
          have hmu' : (el p e D z (X i) : ℝ) ≤ mu p e D z (X j) := by exact_mod_cast le_trans (Nat.le_add_right _ _) hmu
          refine ⟨j, mem_filter.mpr ⟨?_, ?_⟩⟩
          · by_cases h : Gd p e D (X j)
            · exact mem_union_right _ (mem_Gin.mpr ⟨mem_Gs.mpr ⟨S.G.crt_piv hX j, h⟩, hzj⟩)
            · exact mem_union_left _ (mem_Rz.mpr ⟨mem_Rs.mpr ⟨S.G.crt_piv hX j, h⟩, hzj⟩)
          · simp only [y]; split_ifs
            · exact lt_min hu1 (h2.trans_le (div_le_div_of_nonneg_right hmu' sR.le))
            · exact hu1
      rw [← sum_filter, ← sum_filter, sum_empty, add_zero]
      refine (extra F₀ main).trans ?_
      rw [sum_const, nsmul_eq_mul, mul_one])
  refine key.trans ?_
  rw [sum_union dRG, sum_empty, add_zero]
  refine add_le_add (le_of_eq ?_) (sum_le_sum fun W hW => ?_)
  · rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl fun W hW => ?_
    simp only [y]; rw [ite_eq_right fun h => (mem_Rs.mp (mem_Rz.mp hW).1).2 (mem_Gs.mp h.1).2]; simp
  · simp only [y, one_mul]
    by_cases h : tr p e W = 1
    · rw [ite_eq_left ⟨(mem_Gin.mp hW).1, h⟩, ite_eq_left h]; exact min_le_right _ _
    · rw [ite_eq_right fun h' => h h'.2, ite_eq_right h]

end Stage
end Ma
