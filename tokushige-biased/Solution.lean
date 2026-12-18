module

public import TB

@[expose] public section

open Finset
namespace TB
variable {t n : ℕ} {p : ℝ}

theorem two : P 2 = FW.P := by
  norm_num [P, FW.P]
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)
  apply (div_eq_iff (by nlinarith : Real.sqrt 17 - 1 ≠ 0)).mpr
  nlinarith

theorem three : P 3 = TT.P := by
  norm_num [P, TT.P]
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 21)
  apply (div_eq_iff (by nlinarith : Real.sqrt 21 - 1 ≠ 0)).mpr
  nlinarith

theorem half (ht : 4 ≤ t) : P t ≤ 1/2 := by
  have h : (5:ℝ) ≤ Real.sqrt (4 * (t:ℝ) + 9) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [show (4:ℝ) ≤ t by exact_mod_cast ht]
  exact (div_le_iff₀ (by linarith : 0 < Real.sqrt (4 * (t:ℝ) + 9) - 1)).mpr (by linarith)

theorem transition (hp : 0 < p) (hu : p ≤ P t) (hh : p ≤ 1/2) :
    (t:ℝ) ≤ EF.threshold p 3 ∧ ((t:ℝ) = EF.threshold p 3 ↔ p = P t) := by
  let s := Real.sqrt (4 * (t:ℝ) + 9)
  have hs : s ^ 2 = 4 * (t:ℝ) + 9 := Real.sq_sqrt (by positivity)
  have hs' : 0 ≤ s := Real.sqrt_nonneg _
  have hd : 0 < s - 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) t]
  have hq : 0 < 1-p := by linarith
  have iden : (1 + 2/p)^2 = 4 * EF.threshold p 3 + 9 := by
    unfold EF.threshold EF.odds
    push_cast
    field_simp
    ring
  have hle : s ≤ 1 + 2/p := by
    have := (le_div_iff₀ hd).mp hu
    rw [← sub_le_iff_le_add', le_div_iff₀ hp]
    linarith
  have hsq := pow_le_pow_left₀ hs' hle 2
  refine ⟨by linarith, ?_⟩
  rw [show P t = 2 / (s - 1) by rfl, eq_div_iff hd.ne']
  constructor
  · intro e
    have eq : s = 1 + 2/p := by nlinarith [show 0 < 2/p by positivity]
    rw [eq]
    field_simp
    ring
  · intro e
    have eq : s = 1 + 2/p := by
      rw [← sub_eq_iff_eq_add', eq_div_iff hp.ne']
      linarith
    rw [← eq] at iden
    linarith

open EF.Weighted in
theorem winners (ht : 4 ≤ t) (hn : t ≤ n) (hp : 0 < p) (hu : p ≤ P t) (l : ℕ) :
    l ∈ peaks (n-t) (EF.score (EF.odds p) 3 n t) ↔
      l = n-t ∨ (p = P t ∧ t+3 ≤ n ∧ l = n-t-3) := by
  have hh := hu.trans (half ht)
  obtain ⟨hle,he⟩ := transition hp hu hh
  have ht1 : 1 ≤ t := by omega
  by_cases h : 3 ≤ n-t
  · have opt := (EF.optimizers 3 n t le_rfl ht1 hn p hp hh).2.2.2 h
    have hn3 : t+3 ≤ n := by omega
    by_cases eq : p = P t
    · unfold peaks
      rw [(opt.2.2.2.1 (he.mpr eq)).1]
      simp [eq,hn3]
    · unfold peaks
      rw [(opt.2.2.1 (lt_of_le_of_ne hle (mt he.mp eq))).1]
      simp [eq]
  -- Here the exceptional zero winner would force a positive first difference.
  have hw := EF.odds_ge_one hp hh
  have hk : (n-t)/3 = 0 := by omega
  have hd : diff (EF.odds p) 3 t ((n-t)/3) ≤ 0 := by
    rw [hk,diff_zero le_rfl (by linarith : 0 < EF.odds p)]
    exact sub_nonpos.mpr hle
  rw [peak_sets le_rfl ht1 hn hw hd,hk]
  have hz (f : ℕ → ℝ) : peaks 0 f = {0} := by
    obtain ⟨i,hi⟩ := exists_peak 0 f
    have e := (peak_iff.mp hi).1
    refine eq_singleton_iff_unique_mem.mpr ⟨by simpa only [show i = 0 by omega] using hi, ?_⟩
    intro j hj
    exact Nat.eq_zero_of_le_zero (peak_iff.mp hj).1
  simp [hz,show ¬ t+3 ≤ n by omega]

theorem zero_cap (C : Finset (Fin n)) : EF.omissions C 0 = star C := by
  ext X
  simp [EF.omissions,star,sdiff_eq_empty_iff_subset]

theorem block {l a : ℕ} (hl : l ≤ n-t) (hn : t ≤ n) (ha : n-t-l = 3*a)
    (F : Fin 3 → Family n) :
    EF.Block t l F ↔ ∃ C : Finset (Fin n), C.card = t+3*a ∧
      ∀ i, F i = EF.omissions C a := by
  have hs : n-l = t+3*a := by omega
  unfold EF.Block
  rw [hs,ha]
  constructor
  · rintro ⟨C,hC,b,hb,hF⟩
    obtain ⟨H,hH,e⟩ := hb.describe (by decide)
    have emp : H = ∅ := card_eq_zero.mp (by simpa using hH)
    exact ⟨C,hC,fun i => by simpa [e i,emp] using hF i⟩
  · rintro ⟨C,hC,hF⟩
    exact ⟨C,hC,fun _ => a,⟨by simp,fun _ _ => by simp⟩,hF⟩

theorem star_block (hn : t ≤ n) (F : Fin 3 → Family n) :
    EF.Block t (n-t) F ↔ ∃ C : Finset (Fin n), C.card = t ∧ ∀ i, F i = star C := by
  simpa [zero_cap] using block (a := 0) (l := n-t) le_rfl hn (by simp) F

theorem one_block (hn : t+3 ≤ n) (F : Fin 3 → Family n) :
    EF.Block t (n-t-3) F ↔ ∃ C : Finset (Fin n), C.card = t+3 ∧ ∀ i, F i = omitOne C :=
  block (a := 1) (by omega) (by omega) (by omega) F

theorem scaled (hn : t ≤ n) (hp : 0 < p) :
    p^(n*3) * EF.score (EF.odds p) 3 n t (n-t) = p^(3*t) := by
  obtain ⟨C,_,hC⟩ := exists_subset_card_eq
    (show t ≤ (univ : Finset (Fin n)).card by simpa using hn)
  have hb := (star_block hn (fun _ => star C)).mpr ⟨C,hC,fun _ => rfl⟩
  rw [← hb.measure (by decide) (by omega) hp,prod_const,card_univ,Fintype.card_fin]
  change TT.mass p (TT.star C) ^ 3 = _
  rw [TT.mass_star,hC,← pow_mul,Nat.mul_comm]

theorem large (ht : 4 ≤ t) (hn : t ≤ n) (hp : 0 < p) (hu : p ≤ P t)
    (F : Fin 3 → Family n) (hc : Cross t F) :
    (∏ i, mass p (F i)) ≤ p ^ (3*t) ∧
    ((∏ i, mass p (F i)) = p ^ (3*t) ↔ Extremal t p F) := by
  have h := (EF.biased_theorem 3 n t le_rfl (by omega) hn p hp (hu.trans (half ht))).1 F hc
  have win := winners ht hn hp hu
  unfold EF.Weighted.peaks at win
  simp only [mem_filter,mem_range,Nat.lt_succ_iff] at win
  have eq := ((win (n-t)).mpr (.inl rfl)).2
  have val := scaled hn hp
  rw [eq] at val
  rw [val] at h
  refine ⟨h.1,h.2.trans ⟨?_,?_⟩⟩
  · rintro ⟨l,hl,e,hb⟩
    rcases (win l).mp ⟨hl,e⟩ with rfl|⟨ep,h3,rfl⟩
    · exact .inl ((star_block hn F).mp hb)
    · exact .inr ⟨ep,h3,(one_block h3 F).mp hb⟩
  · rintro (hs|⟨ep,h3,ho⟩)
    · exact ⟨_,le_rfl,eq,(star_block hn F).mpr hs⟩
    · exact ⟨_,by omega,((win _).mpr (.inr ⟨ep,h3,rfl⟩)).2,(one_block h3 F).mpr ho⟩

theorem product_bound (ht : 2 ≤ t) (hn : t ≤ n) (hp : 0 < p) (hu : p ≤ P t)
    (F : Fin 3 → Family n) (hc : Cross t F) :
    (∏ i, mass p (F i)) ≤ p ^ (3*t) ∧
    ((∏ i, mass p (F i)) = p ^ (3*t) ↔ Extremal t p F) := by
  by_cases h2 : t = 2
  · subst t
    unfold Extremal
    rw [two] at hu ⊢
    exact FW.product_bound hn hp hu F hc
  by_cases h3 : t = 3
  · subst t
    unfold Extremal
    rw [three] at hu ⊢
    exact TT.product_bound hn hp hu F hc
  exact large (by omega) hn hp hu F hc

theorem attainment (ht : 2 ≤ t) (hn : t ≤ n) (hp : 0 < p) (hu : p ≤ P t)
    (F : Fin 3 → Family n) (he : Extremal t p F) :
    Cross t F ∧ (∏ i, mass p (F i)) = p ^ (3*t) := by
  have hc : Cross t F := by
    rcases he with hs|⟨_,h3,ho⟩
    · exact ((star_block hn F).mpr hs).cross hn le_rfl
    · exact ((one_block h3 F).mpr ho).cross hn (by omega)
  exact ⟨hc,(product_bound ht hn hp hu F hc).2.mpr he⟩

theorem diagonal_bound (ht : 2 ≤ t) (hn : t ≤ n) (hp : 0 < p) (hu : p ≤ P t)
    (G : Family n) (hg : ThreeWise t G) :
    mass p G ≤ p ^ t ∧ (mass p G = p ^ t ↔
      (∃ C : Finset (Fin n), C.card = t ∧ G = star C) ∨
      (p = P t ∧ t + 3 ≤ n ∧ ∃ C : Finset (Fin n), C.card = t + 3 ∧ G = omitOne C)) := by
  have h := product_bound ht hn hp hu (fun _ => G) hg
  simp only [prod_const,card_univ,Fintype.card_fin,Extremal,forall_const] at h
  rw [Nat.mul_comm 3 t,pow_mul] at h
  have h1 : p ≤ 1 := by
    rcases lt_or_ge t 4 with hl|hl
    · interval_cases t
      · rw [two] at hu
        exact hu.trans FW.P_lt_one.le
      · rw [three] at hu
        exact hu.trans TT.P_lt_one.le
    · exact (hu.trans (half hl)).trans (by norm_num)
  have hx : 0 ≤ mass p G := TT.mass_nonneg hp.le h1 G
  have hb : mass p G ≤ p^t := by
    by_contra! hlt
    exact (pow_lt_pow_left₀ hlt (pow_nonneg hp.le t) (by decide : 3 ≠ 0)).not_ge h.1
  refine ⟨hb,⟨fun eq => h.2.mp (by rw [eq]),fun hm => ?_⟩⟩
  exact le_antisymm hb (le_of_not_gt fun hlt =>
    (pow_lt_pow_left₀ hlt hx (by decide : 3 ≠ 0)).ne (h.2.mpr hm))

theorem conjecture (ht : 2 ≤ t) (ht' : t ≤ 14) (hn : t ≤ n) (hp : 0 < p) (hu : p ≤ P t)
    (G : Family n) (hg : ThreeWise t G) :
    mass p G ≤ p ^ t ∧ (mass p G = p ^ t ↔
      (∃ C : Finset (Fin n), C.card = t ∧ G = star C) ∨
      (p = P t ∧ t + 3 ≤ n ∧ ∃ C : Finset (Fin n), C.card = t + 3 ∧ G = omitOne C)) := diagonal_bound ht hn hp hu G hg

theorem critical_two (hn : 2 ≤ n) (F : Fin 3 → Family n)
    (hc : Cross 2 F) (hne : ∀ i, (F i).Nonempty) :
    (∑ i, (mass (P 2) (F i) / P 2 ^ 2) ^ ((9 : ℝ) / 20)) ≤ (3 : ℝ) := by
  rw [two]
  exact FW.critical_sum hn F hc hne

theorem critical_three (hn : 3 ≤ n) (F : Fin 3 → Family n)
    (hc : Cross 3 F) (hne : ∀ i, (F i).Nonempty) :
    (∑ i, (mass (P 3) (F i) / P 3 ^ 3) ^ ((1 : ℝ) / 5)) ≤ (3 : ℝ) := by
  rw [three]
  exact TT.critical_sum hn F hc hne

end TB
