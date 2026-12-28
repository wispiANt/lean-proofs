module

public import FixedProof.Ma.Cfs
public import FixedProof.Ma.Four

@[expose] public section

/-! Ma, arXiv:2612.29659, the last part of Section 5: the minimal counterexample does not exist. -/
open Finset
namespace Ma
variable {n d m p r t s i : ℕ}

namespace Stage
variable {e : Fin n} {D : Family n}

/-- the pivot sum of Lemma 4.1 by types -/
theorem gn_sum (_S : Stage r t m p s e D) : ∑ F ∈ Piv e D, gn n d m p r s e D F =
    (Rs p e D).card * (wt n d m (s + 1) : ℝ) + ∑ F ∈ (Gs p e D).filter (fun F => 1 ≤ tr p e F),
      (cc r (wt n d m) s (tr p e F) : ℝ) / (r - 1).choose (tr p e F) -
      wt n d m s * ((Gs p e D).filter fun F => tr p e F = 0).card := by
  classical
  have h1 : ∑ F ∈ Piv e D, gn n d m p r s e D F = ∑ F ∈ Gs p e D, gn n d m p r s e D F + ∑ F ∈ Rs p e D, gn n d m p r s e D F := by
    rw [Gs, Rs, sum_filter_add_sum_filter_not]
  have h2 : ∑ F ∈ Rs p e D, gn n d m p r s e D F = (Rs p e D).card * (wt n d m (s + 1) : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun F hF => by rw [gn, ite_eq_right fun h => (mem_Rs.mp hF).2 (mem_Gs.mp h).2]
  have h3 : ∑ F ∈ Gs p e D, gn n d m p r s e D F = ∑ F ∈ (Gs p e D).filter (fun F => tr p e F = 0), gn n d m p r s e D F +
      ∑ F ∈ (Gs p e D).filter (fun F => 1 ≤ tr p e F), gn n d m p r s e D F := by
    rw [← sum_filter_add_sum_filter_not (Gs p e D) (fun F => tr p e F = 0)]
    congr 1
    exact sum_congr (filter_congr fun F _ => by omega) fun _ _ => rfl
  have h4 : ∑ F ∈ (Gs p e D).filter (fun F => tr p e F = 0), gn n d m p r s e D F =
      -(wt n d m s * ((Gs p e D).filter fun F => tr p e F = 0).card : ℝ) := by
    rw [mul_comm, ← mul_neg, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun F hF => ?_
    obtain ⟨a, b⟩ := mem_filter.mp hF
    rw [gn, ite_eq_left a, ite_eq_left b]
  have h5 : ∑ F ∈ (Gs p e D).filter (fun F => 1 ≤ tr p e F), gn n d m p r s e D F =
      ∑ F ∈ (Gs p e D).filter (fun F => 1 ≤ tr p e F), (cc r (wt n d m) s (tr p e F) : ℝ) / (r - 1).choose (tr p e F) := by
    refine sum_congr rfl fun F hF => ?_
    obtain ⟨a, b⟩ := mem_filter.mp hF
    rw [gn, ite_eq_left a, ite_eq_right (by omega)]
  rw [h1, h2, h3, h4, h5]; ring

/-- without unsuccessful exchanges, `G_0` consists of all `s`-subsets of `[p]` -/
theorem all_P (S : Stage r t m p s e D) (hN : NoFail p e D) {F₀ : PointSet n} (h0 : F₀ ∈ Gs p e D) (h1 : tr p e F₀ = 0) :
    ∀ A ⊆ seg n p, A.card = s → A ∈ D := by
  classical
  intro A hA hc
  have hr := S.G.hr
  obtain ⟨z, hz⟩ : (Tp p e).Nonempty := card_pos.mp (by rw [S.card_Tp]; omega)
  obtain ⟨F, hF, hmax⟩ := exists_max_image ((Gs p e D).filter fun F => tr p e F = 0) (fun F => (F ∩ A).card) ⟨F₀, mem_filter.mpr ⟨h0, h1⟩⟩
  obtain ⟨hF, hF0⟩ := mem_filter.mp hF
  have Fs := S.size F (gs_piv hF)
  have FP : F ⊆ seg n p := by
    obtain ⟨a1, a2, -⟩ := mem_Piv.mp (gs_piv hF)
    exact fun x hx => (S.split_mem a1 a2 hx).resolve_right fun h => tr0_out hF0 h hx
  by_cases hFA : F ⊆ A
  · rw [← eq_of_subset_of_card_le hFA (by omega)]; exact (mem_Piv.mp (gs_piv hF)).1
  exfalso
  obtain ⟨x, hxF, hxA⟩ := not_subset.mp hFA
  obtain ⟨y, hyA, hyF⟩ : ∃ y ∈ A, y ∉ F := by
    by_contra hn
    push Not at hn
    exact hFA (eq_of_subset_of_card_le hn (by omega)).ge
  have hzF : z ∉ F := tr0_out hF0 hz
  have xP := FP hxF
  have yP := hA hyA
  have g1 : insert z (F.erase x) ∈ Gs p e D := by
    by_contra hn
    have := card_eq_zero.mp (hN.1 z hz F hF hF0)
    exact absurd (mem_filter.mpr ⟨mem_inter.mpr ⟨hxF, xP⟩, hn⟩ : x ∈ (F ∩ seg n p).filter fun x => insert z (F.erase x) ∉ Gs p e D) (by
      rw [this]; exact notMem_empty _)
  have t1 : tr p e (insert z (F.erase x)) = 1 := by rw [(trace_in xP hz hzF).2.2, hF0]
  have zE : z ∉ F.erase x := fun h => hzF (mem_of_mem_erase h)
  have yz : y ≠ z := fun h => disjoint_left.mp PT yP (h ▸ hz)
  have yn : y ∉ insert z (F.erase x) := fun h => (mem_insert.mp h).elim yz fun h => hyF (mem_of_mem_erase h)
  have g2 : insert y ((insert z (F.erase x)).erase z) ∈ Gs p e D := by
    by_contra hn
    have := card_eq_zero.mp (hN.2 z hz _ g1 (mem_insert_self _ _) t1)
    exact absurd (mem_filter.mpr ⟨mem_sdiff.mpr ⟨yP, yn⟩, hn⟩ :
      y ∈ (seg n p \ insert z (F.erase x)).filter fun y => insert y ((insert z (F.erase x)).erase z) ∉ Gs p e D) (by
      rw [this]; exact notMem_empty _)
  have t2 := (trace_out (W := insert z (F.erase x)) yP hz (mem_insert_self _ _)).1
  rw [t1] at t2
  rw [erase_insert zE] at g2 t2
  have h3 := hmax _ (mem_filter.mpr ⟨g2, by omega⟩)
  have h4 : insert y (F.erase x) ∩ A = insert y (F ∩ A) := by
    rw [insert_inter_of_mem hyA, erase_inter, erase_eq_of_notMem fun h => hxA (mem_inter.mp h).2]
  rw [h4, card_insert_of_notMem fun h => hyF (mem_inter.mp h).1] at h3
  omega

/-- then `D` contains all `s`-subsets of `[m]` -/
theorem all_m (S : Stage r t m p s e D) (h : ∀ A ⊆ seg n p, A.card = s → A ∈ D) :
    ∀ (k : ℕ) (A : PointSet n), A ⊆ seg n m → A.card = s → (A \ seg n p).card = k → A ∈ D := by
  intro k
  induction k with
  | zero => intro A _ hc h0; exact h A (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h0)) hc
  | succ k ih =>
    intro A hA hc h0
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (A \ seg n p).card by omega)
    obtain ⟨hzA, hzP⟩ := mem_sdiff.mp hz
    have h1 := card_sdiff_add_card_inter A (seg n p)
    obtain ⟨y, hyP, hyA⟩ : ∃ y ∈ seg n p, y ∉ A := by
      by_contra hn
      push Not at hn
      rw [inter_eq_right.mpr hn, S.card_P] at h1
      have := S.s_le; omega
    have hzT := (S.seg_split (hA hzA)).resolve_left hzP
    have yn : y ∉ A.erase z := fun h => hyA (mem_of_mem_erase h)
    have hyz : y ≠ z := fun h => hyA (h ▸ hzA)
    have h2 := ih (insert y (A.erase z)) (insert_subset (seg_mono (by have := S.hp; omega) hyP) ((erase_subset _ _).trans hA))
      (by rw [card_insert_of_notMem yn, card_erase_add_one hzA, hc]) (by
        rw [insert_sdiff_of_mem _ hyP, erase_sdiff_comm, card_erase_of_mem hz, h0]; rfl)
    have h3 := S.in_shift h2 (mem_insert_self _ _) hyP hzT (fun h => by
      rcases mem_insert.mp h with h | h
      · exact hyz h.symm
      · exact notMem_erase _ _ h)
    rwa [erase_insert yn, insert_erase hzA] at h3

/-- and `D` is the family of all sets of at most `s` points -/
theorem model (S : Stage r t m p s e D) (h : ∀ A ⊆ seg n m, A.card = s → A ∈ D) : IsModel r t d m (lift d m D) := by
  have hr := S.G.hr; have ht := S.G.ht; have hm := S.hm; have hmn := S.G.mn; have hs := S.hs
  have sm : s ≤ (seg n m).card := by rw [card_seg hmn]; have := S.s_le; have := S.hp; omega
  have low : ∀ A ⊆ seg n m, A.card ≤ s → A ∈ D := fun A hA hc => by
    obtain ⟨B, b1, b2, b3⟩ := exists_subsuperset_card_eq hA hc sm
    exact S.G.down _ (h B b2 b3) _ b1
  have up : ∀ A ∈ D, A.card ≤ s := by
    intro A hA
    by_contra hn
    have hAm := S.G.sub A hA
    obtain ⟨A', a1, a2⟩ := exists_subset_card_eq (show s + 1 ≤ A.card by omega)
    have hA' := S.G.down _ hA _ a1
    have hAm' := a1.trans hAm
    let o : Fin r := ⟨0, by omega⟩
    obtain ⟨Q, q1, q2, q3, q4⟩ := distribute (univ.erase o) (fun _ => s) (seg n m \ A')
    have h1 : ∑ _i ∈ univ.erase o, s = (r - 1) * s := by
      rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul]
    have h2 : r * s = (r - 1) * s + s := by
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [Nat.add_sub_cancel]; ring
    rw [h1, card_sdiff_of_subset hAm', card_seg hmn, a2, min_eq_left (by omega)] at q4
    let X : Fin r → PointSet n := fun i => if i = o then A' else Q i
    have hX : ∀ i, X i ∈ D := fun i => by
      simp only [X]; split_ifs
      · exact hA'
      · exact low _ ((q1 i).1.trans sdiff_subset) (q1 i).2
    have hd : ∀ i ∈ (univ : Finset (Fin r)), ∀ j ∈ (univ : Finset (Fin r)), i ≠ j → Disjoint (X i) (X j) := fun i _ j _ hij => by
      simp only [X]; split_ifs with h3 h4 h4
      · exact absurd (h3.trans h4.symm) hij
      · exact (disjoint_sdiff_self_left.mono_left (q1 j).1).symm
      · exact disjoint_sdiff_self_left.mono_left (q1 i).1
      · exact q2 i j hij
    have h3 := S.G.cov X hX
    rw [card_biUnion hd, ← add_sum_erase univ _ (mem_univ o)] at h3
    have h4 : ∑ i ∈ univ.erase o, (X i).card = ∑ i ∈ univ.erase o, (Q i).card := sum_congr rfl fun i hi => by
      simp only [X]; rw [ite_eq_right (mem_erase.mp hi).1]
    have h5 : (X o).card = s + 1 := by simp only [X, ite_true]; exact a2
    rw [h4, h5] at h3
    omega
  refine ⟨s, seg n m, Subset.rfl, by rw [card_seg hmn, hm], ?_⟩
  ext B
  rw [mem_lift, mem_modl]
  exact and_congr_right fun _ => ⟨fun h => up _ h, fun h => low _ inter_subset_right h⟩

end Stage

/-- one step of the induction -/
theorem Par.no_bad (h : Par r t n d) (htm : t < m) (hmn : m ≤ n) (IH : ∀ p < m, t ≤ p → Holds r t n d p) {D₀ : Family n}
    (h0 : Bad r t d m D₀) : False := by
  classical
  have hr := h.hr; have ht := h.ht
  let e : Fin n := ⟨m - 1, by omega⟩
  obtain ⟨D, s, G, hB, hs, hm, hf, hsz, ⟨F₁, hF₁⟩, ex⟩ := h.same_size (e := e) (by simp only [e]; omega) htm h0 (IH (m - 1) (by omega) (by omega))
  have hrs : r ≤ r * s := Nat.le_mul_of_pos_right _ (by omega)
  have S : Stage r t m (m - r) s e D := ⟨G, hs, hm, by omega, hsz, ex⟩
  generalize m - r = p at S
  have hp := S.hp; have hpe := S.p_eq
  have tp : t ≤ p := by rw [hpe]; exact Nat.le_add_right _ _
  have h1 := S.four_one h.h2 hf fun A hA => (IH p (by omega) tp A hA).1
  rw [S.gn_sum] at h1
  have w0 : (0 : ℝ) < wt n d m s := by exact_mod_cast hf
  have hmn' : t + r * s ≤ n := hm ▸ hmn
  have hf' : 0 < wt n d (t + r * s) s := hm ▸ hf
  have w1 : (wt n d m s : ℝ) ≤ wt n d m (s + 1) := by
    have := h.wt_le hmn' (u := 1) le_rfl (by omega) hs
    rw [← hm] at this; exact_mod_cast this
  obtain ⟨f1, f2⟩ := S.five_one (h.cf hs hmn' hf') fun i hi => h.cj_low hs hmn' hf' hi
  set γ := Stage.gamma r s p (cj r t n d s) with hγ
  set N := (((Gs p e D).filter fun F => tr p e F = 0).card : ℝ) with hN
  set V := ∑ F ∈ (Gs p e D).filter (fun F => 1 ≤ tr p e F), cj r t n d s (tr p e F) / (r - 1).choose (tr p e F) with hV
  have eV : ∑ F ∈ (Gs p e D).filter (fun F => 1 ≤ tr p e F), (cc r (wt n d m) s (tr p e F) : ℝ) / (r - 1).choose (tr p e F) = wt n d m s * V := by
    rw [hV, mul_sum]
    refine sum_congr rfl fun F _ => ?_
    rw [cj, ← hm]; field_simp
  rw [eV] at h1
  have R0 : (0 : ℝ) ≤ (Rs p e D).card := Nat.cast_nonneg _
  -- `|G_0| ≤ C(p,s)`
  have hNp : N ≤ p.choose s := by
    have : ((Gs p e D).filter fun F => tr p e F = 0).card ≤ p.choose s := by
      have h5 : ((seg n p).powersetCard s).card = p.choose s := by rw [card_powersetCard, S.card_P]
      rw [← h5]
      refine card_le_card fun F hF => ?_
      obtain ⟨a, b⟩ := mem_filter.mp hF
      obtain ⟨a1, a2, -⟩ := mem_Piv.mp (Stage.gs_piv a)
      exact mem_powersetCard.mpr ⟨fun x hx => (S.split_mem a1 a2 hx).resolve_right fun h => Stage.tr0_out b h hx, S.size F (Stage.gs_piv a)⟩
    rw [hN]; exact_mod_cast this
  -- the step of the model
  have hstep : (bmax r t n d p : ℝ) + wt n d m s * ((1 - min 1 γ) * p.choose s) ≤ bmax r t n d m := by
    have a1 := h.bmax_step hs hmn' hf'
    have a2 := gamma_eq h hs hf'
    rw [← hpe] at a1 a2
    rw [← hm] at a1
    have a3 : (gain r t n d s : ℝ) = wt n d m s * p.choose s := by rw [gain, ← hpe, ← hm]; push_cast; ring
    have a4 : (bmax r t n d p : ℝ) + ((gain r t n d s - lossAt r t n d s : ℕ) : ℝ) ≤ bmax r t n d m := by exact_mod_cast a1
    refine le_trans (add_le_add le_rfl ?_) a4
    rcases le_total 1 γ with h3 | h3
    · rw [min_eq_left h3, sub_self, zero_mul, mul_zero]; exact Nat.cast_nonneg _
    · rw [min_eq_right h3]
      have a5 : (gain r t n d s : ℝ) - lossAt r t n d s ≤ ((gain r t n d s - lossAt r t n d s : ℕ) : ℝ) := by
        rw [sub_le_iff_le_add]; exact_mod_cast (le_tsub_add : gain r t n d s ≤ gain r t n d s - lossAt r t n d s + lossAt r t n d s)
      refine le_trans (le_of_eq ?_) a5
      rw [← a2, a3]; ring
  have hW : (bmax r t n d m : ℝ) ≤ W n d m D := by exact_mod_cast hB.2.1
  have m1 := min_le_left 1 γ
  have b1 : (1 - min 1 γ) * N ≤ (1 - min 1 γ) * p.choose s := mul_le_mul_of_nonneg_left hNp (by linarith)
  have b2 := mul_le_mul_of_nonneg_left b1 w0.le
  have b3 := mul_le_mul_of_nonneg_left w1 R0
  have b4 := mul_le_mul_of_nonneg_left f1 w0.le
  have heq : min 1 γ * N = (Rs p e D).card + V := by
    refine le_antisymm f1 (le_of_mul_le_mul_left (a := (wt n d m s : ℝ)) ?_ w0)
    linarith
  have hNF := f2 heq
  -- `G_0` is not empty
  have cpos : ∀ F ∈ (Gs p e D).filter (fun F => 1 ≤ tr p e F), 0 < cj r t n d s (tr p e F) / (r - 1).choose (tr p e F) := fun F _ => by
    have j1 := S.tr_le F
    refine div_pos (lt_of_lt_of_le ?_ (h.cj_low hs hmn' hf' j1)) (by exact_mod_cast Nat.choose_pos j1)
    exact_mod_cast Nat.choose_pos (by omega)
  have hne : ((Gs p e D).filter fun F => tr p e F = 0).Nonempty := by
    by_contra hn
    have h3 : N = 0 := by rw [hN, not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
    have V0 : 0 ≤ V := sum_nonneg fun F hF => (cpos F hF).le
    rw [h3, mul_zero] at heq
    have h4 : V = 0 := by linarith
    have h5 : ((Rs p e D).card : ℝ) = 0 := by linarith
    have h5 : Rs p e D = ∅ := card_eq_zero.mp (by exact_mod_cast h5)
    by_cases hg : Gd p e D F₁
    · have h6 := mem_Gs.mpr ⟨hF₁, hg⟩
      have h7 : 1 ≤ tr p e F₁ := by
        by_contra h8; exact hn ⟨F₁, mem_filter.mpr ⟨h6, by omega⟩⟩
      have h8 : F₁ ∈ (Gs p e D).filter fun F => 1 ≤ tr p e F := mem_filter.mpr ⟨h6, h7⟩
      exact (sum_pos cpos ⟨F₁, h8⟩).ne' h4
    · have := mem_Rs.mpr ⟨hF₁, hg⟩
      rw [h5] at this; exact notMem_empty _ this
  obtain ⟨F₀, hF₀⟩ := hne
  obtain ⟨g1, g2⟩ := mem_filter.mp hF₀
  exact hB.2.2 (S.model fun A hA hc => S.all_m (S.all_P hNF g1 g2) _ A hA hc rfl)

/-- **Theorem 1.2** for families on `[m]`, `t ≤ m ≤ n`, by induction on `m` -/
theorem Par.holds (h : Par r t n d) : ∀ m, t ≤ m → m ≤ n → Holds r t n d m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro htm hmn D hD
    have hr := h.hr
    rcases htm.eq_or_lt with rfl | htm
    · -- only the empty set
      have h0 : D ⊆ {∅} := fun A hA => by
        have h1 := hD.2 (fun _ => A) fun _ => hA
        have h2 : A ⊆ univ.biUnion fun _ : Fin r => A := fun x hx => mem_union'.mpr ⟨⟨0, by omega⟩, hx⟩
        have h3 := card_le_card h2
        rw [mem_singleton]; exact card_eq_zero.mp (by omega)
      have hb : bs r t n d 0 = wt n d t 0 := by simp [bs, ms]
      have hle := bs_le (n := n) (d := d) (show 1 ≤ r by omega) (show t + r * 0 ≤ t by omega)
      rcases subset_singleton_iff.mp h0 with rfl | rfl
      · have hp := h.bmax_pos (m := t) le_rfl
        refine ⟨by simp [W], fun h' => ?_⟩
        simp [W] at h'; omega
      · refine ⟨by rw [W, sum_singleton, card_empty, ← hb]; exact hle, fun _ => ⟨0, seg n t, Subset.rfl, by rw [card_seg hmn]; simp, ?_⟩⟩
        ext B
        rw [mem_lift, mem_modl, mem_singleton, Nat.le_zero, card_eq_zero]
    · by_contra hn
      have hB : Bad r t d m D := by
        have hl := card_lift (d := d) hmn hD.1
        refine ⟨hD, ?_, fun hM => ?_⟩
        · by_contra h1
          exact hn ⟨by omega, fun h2 => absurd h2 (by omega)⟩
        · have h1 := hM.card_le hmn (by omega)
          rw [hl] at h1
          exact hn ⟨h1, fun _ => hM⟩
      exact h.no_bad htm hmn (fun p hp htp => ih p hp htp (by omega)) hB

end Ma
