module

public import FixedProof.Ma.Count

@[expose] public section

/-! Ma, arXiv:2612.29659, proof of (5.11), the case `T' ⊆ W`: a third entry `B` of the critical tuple. -/
open Finset
namespace Ma
variable {n d m p r t s i : ℕ}

/-- Ma's `e(B)` with the threshold `τ = t - (r - 1)` -/
noncomputable def ee (r t p : ℕ) (e : Fin n) (D : Family n) (z : Fin n) (B : PointSet n) : ℕ :=
  ((B ∩ seg n p).filter fun y => insert z (B.erase y) ∈ Gs p e D ∧ t - (r - 1) ≤ mu p e D z (insert z (B.erase y))).card

namespace Stage
variable {e : Fin n} {D : Family n}

/-- entries disjoint from a set with all of `T'` lie in `[p]` and are good -/
theorem low (S : Stage r t m p s e D) {B : PointSet n} (hB : B ∈ Piv e D) (hT : Disjoint B (Tp p e)) :
    B ∈ Gs p e D ∧ tr p e B = 0 ∧ B ⊆ seg n p := by
  obtain ⟨h1, h2, -⟩ := mem_Piv.mp hB
  have h0 : B ∩ Tp p e = ∅ := disjoint_iff_inter_eq_empty.mp hT
  have hP : B ⊆ seg n p := fun x hx => (S.split_mem h1 h2 hx).resolve_right (disjoint_left.mp hT hx)
  refine ⟨mem_Gs.mpr ⟨hB, fun Y _ hc => ?_⟩, by rw [tr, h0, card_empty], hP⟩
  rw [h0, card_empty, card_eq_zero] at hc
  rw [hc, union_empty, inter_eq_left.mpr hP]; exact h1

/-- successful reverse exchanges of `W` with points of `B` -/
noncomputable def gg' (p : ℕ) (e : Fin n) (D : Family n) (z : Fin n) (W B : PointSet n) : ℕ :=
  (B.filter fun y => insert y (W.erase z) ∈ Gs p e D).card

/-- `g_B ≤ s - ℓ_z(B)` -/
theorem gg_le (S : Stage r t m p s e D) {X : Fin r → PointSet n} (hX : Crt (m - t) e D X) {l j : Fin r} (hlj : l ≠ j)
    {z : Fin n} (hz : z ∈ Tp p e) (hzj : z ∈ X j) (hB : X l ∈ Gs p e D) : gg' p e D z (X j) (X l) + el p e D z (X l) ≤ s := by
  have hzl : z ∉ X l := fun h => disjoint_left.mp (S.G.crt_disj hX hlj) h hzj
  rw [← S.size _ (gs_piv hB), gg', el, ← card_union_of_disjoint]
  · refine card_le_card (union_subset (filter_subset _ _) ((filter_subset _ _).trans inter_subset_left))
  · refine disjoint_left.mpr fun x h1 h2 => ?_
    obtain ⟨h3, h4⟩ := mem_filter.mp h2
    obtain ⟨h5, h6⟩ := mem_inter.mp h3
    exact S.no_back hX hlj hzj (S.fail_ext hB h5 h6 hz hzl h4) (Or.inl rfl) (mem_Piv.mp (gs_piv (mem_filter.mp h1).2)).1

/-- `e(B) ≥ g_B` -/
theorem ee_ge (S : Stage r t m p s e D) {X : Fin r → PointSet n} (hX : Crt (m - t) e D X) {i l j : Fin r} (hij : i ≠ j) (hlj : l ≠ j)
    (hil : i ≠ l) {z : Fin n} (hz : z ∈ Tp p e) (hzj : z ∈ X j) (hF : X i ∈ Gs p e D) (hB : X l ∈ Gs p e D) (hBP : X l ⊆ seg n p)
    (hl : 0 < el p e D z (X i)) : gg' p e D z (X j) (X l) ≤ ee r t p e D z (X l) := by
  refine card_le_card fun y hy => ?_
  obtain ⟨hyB, hV⟩ := mem_filter.mp hy
  have hyP := hBP hyB
  have hzl : z ∉ X l := fun h => disjoint_left.mp (S.G.crt_disj hX hlj) h hzj
  have hzi : z ∉ X i := fun h => disjoint_left.mp (S.G.crt_disj hX hij) h hzj
  have hyj : y ∉ X j := disjoint_left.mp (S.G.crt_disj hX hlj) hyB
  have hyz : y ≠ z := fun h => hzl (h ▸ hyB)
  have hU : insert z ((X l).erase y) ∈ D := S.in_shift (mem_D hX l) hyB hyP (mem_insert_of_mem hz) hzl
  obtain ⟨v1, v2, -⟩ := mem_Piv.mp (gs_piv hV)
  have hYD : ∀ a, Function.update (Function.update X l (insert z ((X l).erase y))) j (insert y ((X j).erase z)) a ∈ D :=
    Good.upd_mem (Good.upd_mem (mem_D hX) l hU) j v1
  have hYl : Function.update (Function.update X l (insert z ((X l).erase y))) j (insert y ((X j).erase z)) l =
      insert z ((X l).erase y) := by rw [Function.update_of_ne hlj, Function.update_self]
  have hYj : Function.update (Function.update X l (insert z ((X l).erase y))) j (insert y ((X j).erase z)) j =
      insert y ((X j).erase z) := by rw [Function.update_self]
  have hYo : ∀ a, a ≠ l → a ≠ j →
      Function.update (Function.update X l (insert z ((X l).erase y))) j (insert y ((X j).erase z)) a = X a :=
    fun a h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
  generalize Function.update (Function.update X l (insert z ((X l).erase y))) j (insert y ((X j).erase z)) = Y
    at hYD hYl hYj hYo
  have hez : e ≠ z := fun h => e_nT (h ▸ hz)
  have hcY : Crt (m - t) e D Y := by
    refine ⟨fun a => ⟨hYD a, ?_⟩, ?_⟩
    · by_cases h1 : a = l
      · subst h1; rw [hYl, mem_insert]; rintro (h | h)
        · exact hez h
        · exact (hX.1 a).2 (mem_of_mem_erase h)
      by_cases h2 : a = j
      · subst h2; rw [hYj]; exact v2
      · rw [hYo a h1 h2]; exact (hX.1 a).2
    · rw [← hX.2]; congr 1; ext w
      rw [mem_union', mem_union']
      constructor
      · rintro ⟨a, ha⟩
        by_cases h1 : a = l
        · subst h1; rw [hYl] at ha
          rcases mem_insert.mp ha with rfl | h
          · exact ⟨j, hzj⟩
          · exact ⟨a, mem_of_mem_erase h⟩
        by_cases h2 : a = j
        · subst h2; rw [hYj] at ha
          rcases mem_insert.mp ha with rfl | h
          · exact ⟨l, hyB⟩
          · exact ⟨a, mem_of_mem_erase h⟩
        · rw [hYo a h1 h2] at ha; exact ⟨a, ha⟩
      · rintro ⟨a, ha⟩
        by_cases h3 : w = z
        · exact ⟨l, by rw [hYl, h3]; exact mem_insert_self _ _⟩
        by_cases h4 : w = y
        · exact ⟨j, by rw [hYj, h4]; exact mem_insert_self _ _⟩
        by_cases h1 : a = l
        · exact ⟨l, by rw [hYl]; exact mem_insert_of_mem (mem_erase.mpr ⟨h4, h1 ▸ ha⟩)⟩
        by_cases h2 : a = j
        · exact ⟨j, by rw [hYj]; exact mem_insert_of_mem (mem_erase.mpr ⟨h3, h2 ▸ ha⟩)⟩
        · exact ⟨a, by rw [hYo a h1 h2]; exact ha⟩
  have hYi : Y i = X i := hYo i hil hij
  have g1 : insert z ((X l).erase y) ∈ Gs p e D :=
    mem_Gs.mpr ⟨hYl ▸ S.G.crt_piv hcY l, S.gd_in hB hyB hyP hz hzl⟩
  obtain ⟨j', h1, h2, h3, -⟩ := S.mu_ge hcY (i := i) (by rw [hYi]; exact hF) hz (by rw [hYi]; exact hzi) (by rw [hYi]; exact hl)
  have h4 : j' = l := by
    by_contra hne
    exact disjoint_left.mp (S.G.crt_disj hcY hne) h2 (by rw [hYl]; exact mem_insert_self _ _)
  rw [h4, hYl] at h3
  exact mem_filter.mpr ⟨mem_inter.mpr ⟨hyB, hyP⟩, g1, by omega⟩

/-- The third entry. `H = |[p] \ W|`. -/
theorem third (S : Stage r t m p s e D) {X : Fin r → PointSet n} (hX : Crt (m - t) e D X) {i j : Fin r} (hij : i ≠ j)
    {z : Fin n} (hz : z ∈ Tp p e) (hzj : z ∈ X j) (hF : X i ∈ Gs p e D) (hW : X j ∈ Gs p e D) (htr : tr p e (X j) = r - 1)
    (hl : 0 < el p e D z (X i)) (hout : ∀ y ∈ seg n p \ univ.biUnion X, insert y ((X j).erase z) ∉ D)
    {a₀ aH u H : ℝ} (hH : H = t - 1 + (r - 1) * s) (ha : 0 < a₀) (has : a₀ * s ≤ 1) (haH : 1 ≤ aH * H) (hu : u < 1)
    (hF' : u < a₀ * el p e D z (X i)) (hW' : aH * mu p e D z (X j) ≤ u) :
    ∃ l, X l ∈ Gs p e D ∧ tr p e (X l) = 0 ∧ z ∉ X l ∧ a₀ * el p e D z (X l) ≤ u ∧
      1 - u < (r - 2) * ee r t p e D z (X l) / (H - s) := by
  have hr := S.G.hr; have ht := S.G.ht; have hs := S.hs
  have hT : Tp p e ⊆ X j := by
    have h1 : X j ∩ Tp p e = Tp p e := eq_of_subset_of_card_le inter_subset_right (by rw [S.card_Tp]; exact htr.ge)
    rw [← h1]; exact inter_subset_left
  have low : ∀ l, l ≠ j → X l ∈ Gs p e D ∧ tr p e (X l) = 0 ∧ X l ⊆ seg n p := fun l hl =>
    S.low (S.G.crt_piv hX l) ((S.G.crt_disj hX hl).mono_right hT)
  -- the points of `[p] \ W`
  have h1 : (seg n p \ X j).card - mu p e D z (X j) ≤ ∑ l ∈ univ.erase j, gg' p e D z (X j) (X l) := by
    have h2 : ((seg n p \ X j).filter fun y => insert y ((X j).erase z) ∈ Gs p e D) ⊆
        (univ.erase j).biUnion fun l => (X l).filter fun y => insert y ((X j).erase z) ∈ Gs p e D := by
      intro y hy
      obtain ⟨h3, h4⟩ := mem_filter.mp hy
      obtain ⟨h5, h6⟩ := mem_sdiff.mp h3
      have h7 : y ∈ univ.biUnion X := by
        by_contra hn; exact hout y (mem_sdiff.mpr ⟨h5, hn⟩) (mem_Piv.mp (gs_piv h4)).1
      obtain ⟨l, h8⟩ := mem_union'.mp h7
      exact mem_biUnion.mpr ⟨l, mem_erase.mpr ⟨fun h => h6 (h ▸ h8), mem_univ _⟩, mem_filter.mpr ⟨h8, h4⟩⟩
    have h3 := (card_le_card h2).trans card_biUnion_le
    have h4 := card_filter_add_card_filter_not (s := seg n p \ X j) (fun y => insert y ((X j).erase z) ∈ Gs p e D)
    rw [mu]; exact le_trans (by omega) h3
  have h2 : (H : ℝ) - mu p e D z (X j) ≤ ∑ l ∈ univ.erase j, (gg' p e D z (X j) (X l) : ℝ) := by
    have h3 : ((seg n p \ X j).card : ℝ) = H := by
      rw [S.gs_out hW, htr, hH, S.p_eq, Nat.cast_sub (show 1 ≤ r by omega)]
      push_cast [Nat.cast_sub hs]; ring
    have h4 : (seg n p \ X j).card ≤ mu p e D z (X j) + ∑ l ∈ univ.erase j, gg' p e D z (X j) (X l) := by omega
    have h5 : ((seg n p \ X j).card : ℝ) ≤ mu p e D z (X j) + ∑ l ∈ univ.erase j, (gg' p e D z (X j) (X l) : ℝ) := by exact_mod_cast h4
    rw [h3] at h5; linarith
  have rR : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have tR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have sR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hHs : (r - 2) * (s : ℝ) ≤ H - s := by rw [hH]; nlinarith
  have hHs' : 0 < H - s := by nlinarith
  have hH0 : 0 < H := by linarith
  have hmu : (mu p e D z (X j) : ℝ) ≤ u * H := by
    have h3 : (0 : ℝ) ≤ mu p e D z (X j) := Nat.cast_nonneg _
    have h4 := mul_le_mul_of_nonneg_right hW' hH0.le
    have h5 := mul_le_mul_of_nonneg_right haH h3
    nlinarith
  have hgF : (gg' p e D z (X j) (X i) : ℝ) < s * (1 - u) := by
    have h3 : (gg' p e D z (X j) (X i) : ℝ) + el p e D z (X i) ≤ s := by exact_mod_cast S.gg_le hX hij hz hzj hF
    have h4 : (0 : ℝ) < el p e D z (X i) := by exact_mod_cast hl
    have h5 : u * s < el p e D z (X i) := by
      have := mul_lt_mul_of_pos_right hF' (show (0 : ℝ) < s by linarith)
      nlinarith
    linarith
  rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hij, mem_univ i⟩)] at h2
  obtain ⟨l, hl1, hl2⟩ : ∃ l ∈ (univ.erase j).erase i, (H - s) * (1 - u) < (r - 2) * (gg' p e D z (X j) (X l) : ℝ) := by
    by_contra hn
    push Not at hn
    have h3 := sum_le_sum hn
    rw [← mul_sum, sum_const, card_erase_of_mem (mem_erase.mpr ⟨hij, mem_univ i⟩), card_erase_of_mem (mem_univ j), card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.sub_sub, Nat.cast_sub (by omega)] at h3
    push_cast at h3
    have h4 : (0 : ℝ) < r - 2 := by linarith
    have h5 := le_of_mul_le_mul_left (by linarith) h4 (b := ∑ l ∈ (univ.erase j).erase i, (gg' p e D z (X j) (X l) : ℝ)) (c := (H - s) * (1 - u))
    nlinarith
  have hli : l ≠ i := (mem_erase.mp hl1).1
  have hlj : l ≠ j := (mem_erase.mp (mem_erase.mp hl1).2).1
  obtain ⟨g1, g2, g3⟩ := low l hlj
  refine ⟨l, g1, g2, fun h => disjoint_left.mp (S.G.crt_disj hX hlj) h hzj, ?_, ?_⟩
  · have h3 : (gg' p e D z (X j) (X l) : ℝ) + el p e D z (X l) ≤ s := by exact_mod_cast S.gg_le hX hlj hz hzj g1
    have h4 : s * (1 - u) < gg' p e D z (X j) (X l) := by
      have h5 : (r - 2) * (s * (1 - u)) ≤ (H - s) * (1 - u) := by
        have := mul_le_mul_of_nonneg_right hHs (show 0 ≤ 1 - u by linarith); linarith
      exact lt_of_mul_lt_mul_left (h5.trans_lt hl2) (by linarith)
    have h5 : (el p e D z (X l) : ℝ) ≤ s * u := by linarith
    have hu0 : 0 ≤ u := le_trans (by
      have : (0 : ℝ) < aH := by
        by_contra hn; nlinarith [mul_nonneg (neg_nonneg.mpr (not_lt.mp hn)) hH0.le]
      positivity) hW'
    have h6 := mul_le_mul_of_nonneg_left h5 ha.le
    nlinarith
  · rw [lt_div_iff₀ hHs']
    have h3 : (gg' p e D z (X j) (X l) : ℝ) ≤ ee r t p e D z (X l) := by
      exact_mod_cast S.ee_ge hX hij hlj hli.symm hz hzj hF g1 g3 hl
    have := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ r - 2 by linarith)
    linarith

end Stage
end Ma
