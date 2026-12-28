module

public import FixedProof.Locate.Near

@[expose] public section

/-!
# One round of Lemma 53 (c)
-/

open Finset LastTools
open scoped BigOperators

namespace Locate

/-- `4 exp(-Q / 24576) ≤ κ / Q⁸` for large `Q` -/
lemma exp_small {κ : ℝ} (hκ : 0 < κ) : ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → 4 * Real.exp (-((Q : ℝ) / 24576)) * (Q : ℝ) ^ 8 ≤ κ := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8).comp
    (Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 24576) tendsto_natCast_atTop_atTop)
  have h2 : 0 < κ / (4 * 24576 ^ 8) := by positivity
  obtain ⟨Q₀, h3⟩ := Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds h2))
  refine ⟨Q₀, fun Q hQ => ?_⟩
  have := (h3 Q hQ).le
  simp only [Function.comp] at this
  rw [le_div_iff₀ (by positivity)] at this
  refine le_trans (le_of_eq ?_) this
  rw [div_pow]; field_simp

set_option maxHeartbeats 1000000 in
theorem round {r : ℕ} (hr : 3 ≤ r) {p₀ : ℝ} (hp : 0 < p₀) : ∃ (C ε : ℝ) (Q₀ : ℕ), 1 ≤ C ∧ 0 < ε ∧ 2 ≤ Q₀ ∧
    ∀ {n d t u t' s Q : ℕ} {q θ : ℝ} (_ : Reg r n d t u p₀ q θ) (F : Finset (Finset (Fin n))) (c₀ : Fin n → ℝ) (γ₀ τ B : ℝ),
      Last.Shifted F → Last.Feasible r t' F → t' ≤ t → r * s < t' → 1 ≤ s → s ≤ Q → Q₀ ≤ Q → C ≤ s → q ≤ ε → 1 ≤ n * θ ^ 2 →
      Dir c₀ γ₀ → 0 ≤ γ₀ → γ₀ ≤ ε → (E d fun X => |Last.ind F X - half c₀ X|) ≤ ε →
      Dir (dir d (Last.ind F)) τ → (Q : ℝ) ^ 4 * τ ≤ 1 → 1 ≤ 16 * (Q : ℝ) ^ 4 * τ →
      0 ≤ B → 1 / 2 - B ≤ E d (Last.ind F) → E d (Last.ind (nbi F s)) - E d (Last.ind F) ≤ ε →
      ∃ (ϑ : ℝ) (c : Fin n → ℝ), 0 ≤ ϑ ∧ Dir c (4 * ϑ) ∧ ∑ x, (c x - dir d (Last.ind F) x) ^ 2 ≤ 2 * ((s : ℝ) ^ 2 * Q * τ ^ 2) ∧
        ϑ ≤ τ ^ 2 + θ + C / s * ((s : ℝ) ^ 2 * Q * τ ^ 2 + θ + B) ∧
        ∀ x, |dir d (Last.ind F) x| ≤ C * (ϑ + (s : ℝ) ^ 2 * Q * τ ^ 2 + θ + B) := by
  obtain ⟨C₁, ε₁, C11, ε10, M⟩ := nbd_mean hr hp
  obtain ⟨δ, δ0, NR⟩ := near_dir hp ε10
  have ph := phi_zero_bounds
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = p₀ * phi 0 / 2 := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; exact half_pos (mul_pos hp ph.1)
  obtain ⟨Q₁, hQ₁⟩ := exp_small (κ := κ / 1024) (by positivity)
  obtain ⟨Q₂, hQ₂⟩ := exists_nat_gt (max (4 / ε₁) (2 / δ))
  refine ⟨max (64 * C₁ / κ + 1) (4 * C₁ / κ + 1), min δ ε₁, max 4 (max Q₁ Q₂), le_max_of_le_left (le_add_of_nonneg_left (by positivity)), by positivity,
    le_max_of_le_left (by norm_num), fun {n d t u t' s Q q θ} R F c₀ γ₀ τ B hs hf ht hst s1 sQ hQ hCs hq hnθ hc₀ g0 hg hζ ha q4 q4' B0 hB he => ?_⟩
  obtain ⟨d0, dn⟩ := (R.num (s := t') ht).d0 hp
  obtain ⟨kl, -, near⟩ := NR d0 dn R.lo R.hi F c₀ γ₀ hs hc₀ g0 (hg.trans (min_le_left _ _)) (hζ.trans (min_le_left _ _))
  rw [← hκ] at kl
  have Q4 : 4 ≤ Q := (le_max_left _ _).trans hQ
  have QQ1 : Q₁ ≤ Q := (le_max_left _ _).trans ((le_max_right _ _).trans hQ)
  have QQ2 : (Q₂ : ℝ) ≤ Q := by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hQ)
  have Q4' : (4 : ℝ) ≤ Q := by exact_mod_cast Q4
  have Qp : (0 : ℝ) < Q := by linarith
  have Qε : 4 ≤ ε₁ * Q := by
    have := ((le_max_left _ _).trans_lt hQ₂).le.trans QQ2; rwa [div_le_iff₀ ε10, mul_comm] at this
  have Qδ : 2 ≤ δ * Q := by
    have := ((le_max_right _ _).trans_lt hQ₂).le.trans QQ2; rwa [div_le_iff₀ δ0, mul_comm] at this
  have n0 : (0 : ℝ) < n := (R.num (s := t') ht).n0
  have τ0 : 0 < τ := by
    by_contra h; have : 16 * (Q : ℝ) ^ 4 * τ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h); linarith
  -- `n ≥ Q⁸`
  have nτ : 1 ≤ n * τ ^ 2 := by
    rw [← ha.norm]
    refine (sum_le_sum fun x _ => (?_ : _ ≤ τ ^ 2)).trans_eq (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ha.le x) 2
  have nQ : (Q : ℝ) ^ 8 ≤ n := by
    have h1 : ((Q : ℝ) ^ 4 * τ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) q4
    have h2 : (Q : ℝ) ^ 8 * τ ^ 2 ≤ n * τ ^ 2 := by
      have e : ((Q : ℝ) ^ 4 * τ) ^ 2 = (Q : ℝ) ^ 8 * τ ^ 2 := by ring
      linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  obtain ⟨L, hL⟩ : ∃ L, L = s ^ 2 * Q := ⟨_, rfl⟩
  have Lc : (L : ℝ) = (s : ℝ) ^ 2 * Q := by rw [hL]; push_cast; ring
  have s1' : (1 : ℝ) ≤ s := by exact_mod_cast s1
  have sQ' : (s : ℝ) ≤ Q := by exact_mod_cast sQ
  have L3 : (L : ℝ) ≤ Q ^ 3 := by rw [Lc, pow_succ (Q : ℝ) 2]; gcongr
  have L1 : 4 ≤ L := by rw [hL]; nlinarith [Nat.one_le_pow 2 s s1]
  have Q38 : 4 * (Q : ℝ) ^ 3 ≤ Q ^ 8 := by
    have : (4 : ℝ) ≤ Q ^ 5 := Q4'.trans (le_self_pow₀ (by linarith) (by norm_num))
    calc 4 * (Q : ℝ) ^ 3 ≤ Q ^ 5 * Q ^ 3 := by gcongr
      _ = _ := by ring
  have Ln : 4 * (L : ℝ) ≤ n := by linarith
  have Ln' : L ≤ n := by have : (L : ℝ) ≤ n := by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
                         exact_mod_cast this
  have Lτ : (L : ℝ) * τ ^ 2 * Q ≤ 1 := by
    calc (L : ℝ) * τ ^ 2 * Q ≤ Q ^ 3 * τ ^ 2 * Q := by gcongr
      _ = Q ^ 4 * τ * τ := by ring
      _ ≤ 1 * τ := by gcongr
      _ ≤ 1 := by
        rw [one_mul]
        have : 1 * τ ≤ Q ^ 4 * τ := by gcongr; exact one_le_pow₀ (by linarith)
        linarith
  have τQ : τ * Q ≤ 1 := by
    refine le_trans ?_ q4; rw [mul_comm]; gcongr; exact le_self_pow₀ (by linarith) (by norm_num)
  have Lτ16 : (L : ℝ) * τ ^ 2 ≤ 1 / 16 := by
    have h1 : (L : ℝ) * τ ^ 2 ≤ Q ^ 3 * τ ^ 2 := by gcongr
    have h2 : (Q : ℝ) ^ 3 * τ ^ 2 * 16 ≤ Q ^ 3 * τ ^ 2 * Q ^ 2 := by gcongr; nlinarith
    have h3 : (Q : ℝ) ^ 3 * τ ^ 2 * Q ^ 2 = Q ^ 4 * τ * (τ * Q) := by ring
    have h4 : (Q : ℝ) ^ 4 * τ * (τ * Q) ≤ 1 := mul_le_one₀ q4 (by positivity) τQ
    linarith
  obtain ⟨ϑ, c, ϑ0, ϑτ, cnt, hc, hca⟩ := clip ha (by omega) Ln' Lτ16
  -- the neighbourhoods
  have γε : 4 * ϑ ≤ ε₁ := by
    have : 4 * ϑ * Q ≤ ε₁ * Q := by nlinarith
    exact le_of_mul_le_mul_right this Qp
  have cl := near c hc.sum (by
    refine hca.trans ?_
    have : 2 * (L * τ ^ 2) * Q ≤ δ * Q := by linarith
    exact le_of_mul_le_mul_right this Qp)
  have es := M R F c (4 * ϑ) (2 * (L * τ ^ 2)) B hs hf ht hst hc (by positivity) γε (hq.trans (min_le_right _ _)) cl
    (by simpa only [← neg_sub (c _), neg_sq] using hca) B0 hB (he.trans (min_le_right _ _))
  obtain ⟨e, hed⟩ : ∃ e, e = E d (Last.ind (nbi F s)) - E d (Last.ind F) := ⟨_, rfl⟩
  rw [← hed] at es
  rw [Lc] at es hca
  obtain ⟨G, hG⟩ : ∃ G, G = (s : ℝ) ^ 2 * Q * τ ^ 2 := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; positivity
  rw [← hG] at es hca ⊢
  have θ0 := R.θ0
  have es' : e ≤ 4 * C₁ * (ϑ + G + θ + B) := es.trans (by nlinarith)
  have C0 : 0 < C₁ := by linarith
  refine ⟨ϑ, c, ϑ0, hc, hca, ?_, fun x => ?_⟩
  · by_contra hcon; push Not at hcon
    have Cb : 64 * C₁ / κ ≤ max (64 * C₁ / κ + 1) (4 * C₁ / κ + 1) := le_max_of_le_left (by linarith)
    have r0 : 0 ≤ max (64 * C₁ / κ + 1) (4 * C₁ / κ + 1) / s * (G + θ + B) := by positivity
    have h1 : τ ^ 2 < ϑ := by linarith
    have h2 : θ < ϑ := by linarith [sq_nonneg τ]
    have ϑp : 0 < ϑ := by linarith [sq_nonneg τ]
    have nϑ : 1 ≤ n * ϑ ^ 2 := hnθ.trans (by gcongr)
    -- the exceptional probability
    obtain ⟨m, hm⟩ : ∃ m, m = (L + 1) / 2 := ⟨_, rfl⟩
    have m1 : 1 ≤ m := by omega
    have m2 : (L : ℝ) / 2 ≤ m := by
      have : L ≤ 2 * m := by omega
      have : (L : ℝ) ≤ 2 * m := by exact_mod_cast this
      linarith
    have m3 : (m : ℝ) ≤ n / 6 := by
      have : 2 * m ≤ L + 1 := by omega
      have h3 : (2 * m : ℝ) ≤ L + 1 := by exact_mod_cast this
      have h4 : (4 : ℝ) ≤ L := by exact_mod_cast L1
      linarith
    have exc : 4 * Real.exp (-((m : ℝ) / (12288 * s ^ 2))) ≤ κ * ϑ / 4 := by
      have h3 : (Q : ℝ) / 24576 ≤ m / (12288 * s ^ 2) := by
        rw [le_div_iff₀ (by positivity)]; rw [Lc] at m2
        calc (Q : ℝ) / 24576 * (12288 * s ^ 2) = s ^ 2 * Q / 2 := by ring
          _ ≤ _ := m2
      have h4 := Real.exp_le_exp.2 (neg_le_neg h3)
      have h5 := hQ₁ Q QQ1
      have h6 : 1 ≤ 256 * (Q : ℝ) ^ 8 * τ ^ 2 := by
        have := one_le_pow₀ (n := 2) q4'
        calc (1 : ℝ) ≤ (16 * (Q : ℝ) ^ 4 * τ) ^ 2 := this
          _ = _ := by ring
      have h7 : 4 * Real.exp (-((Q : ℝ) / 24576)) ≤ κ / 4 * τ ^ 2 := by
        have x0 : 0 ≤ 4 * Real.exp (-((Q : ℝ) / 24576)) := by positivity
        calc _ ≤ 4 * Real.exp (-((Q : ℝ) / 24576)) * (256 * (Q : ℝ) ^ 8 * τ ^ 2) := le_mul_of_one_le_right x0 h6
          _ = 4 * Real.exp (-((Q : ℝ) / 24576)) * (Q : ℝ) ^ 8 * (256 * τ ^ 2) := by ring
          _ ≤ κ / 1024 * (256 * τ ^ 2) := by gcongr
          _ = _ := by ring
      have h8 : κ / 4 * τ ^ 2 ≤ κ / 4 * ϑ := by gcongr
      linarith
    -- two sets of labels
    obtain ⟨P, Y, hP, hY, hPY⟩ : ∃ P Y : Finset (Fin n), m ≤ P.card ∧ m ≤ Y.card ∧
        ∀ x ∈ P, ∀ y ∈ Y, ϑ / 2 ≤ dir d (Last.ind F) x - dir d (Last.ind F) y := by
      set a := dir d (Last.ind F) with had
      let P1 := univ.filter fun x => ϑ ≤ a x
      let P2 := univ.filter fun x => a x ≤ -ϑ
      have un : (univ.filter fun x => ϑ ≤ |a x|) ⊆ P1 ∪ P2 := fun x hx => by
        have := (mem_filter.1 hx).2
        rcases le_abs.1 this with h | h
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, by linarith⟩)
      have c1 := cnt.trans ((card_le_card un).trans (card_union_le _ _))
      have low : ∀ b : Fin n → ℝ, ∑ x, b x = 0 → ∑ x, b x ^ 2 = 1 → m ≤ (univ.filter fun x => b x < ϑ / 2).card := fun b b0 b1 => by
        have := m3.trans (count_low b0 b1 ϑp nϑ)
        exact_mod_cast this
      by_cases h : m ≤ P1.card
      · exact ⟨P1, _, h, low a ha.sum ha.norm, fun x hx y hy => by linarith [(mem_filter.1 hx).2, (mem_filter.1 hy).2]⟩
      · refine ⟨_, P2, low (fun x => -a x) (by simp [ha.sum]) (by simpa using ha.norm), by omega, fun x hx y hy => ?_⟩
        linarith [(mem_filter.1 hx).2, (mem_filter.1 hy).2]
    have gain := nbi_gain (d := d) dn.le F m1 hP hY (b := κ * ϑ / 2) (fun x hx y hy => by
      rw [← knorm_mul_dir (Last.ind F) x, ← knorm_mul_dir (Last.ind F) y, ← mul_sub]
      have := hPY x hx y hy
      calc κ * ϑ / 2 = κ * (ϑ / 2) := by ring
        _ ≤ _ := mul_le_mul kl this (by positivity) (knorm_nonneg _)) s1
    rw [← hed] at gain
    have g2 : s * (κ * ϑ) / 8 ≤ e := by
      refine le_trans ?_ gain
      have : s / 2 * (κ * ϑ / 4) ≤ s / 2 * (κ * ϑ / 2 - 4 * Real.exp (-((m : ℝ) / (12288 * s ^ 2)))) := by gcongr; linarith
      linarith
    have g3 : 64 * C₁ ≤ s * κ := by
      have := Cb.trans hCs; rwa [div_le_iff₀ κ0] at this
    have g4 : s * (κ * ϑ) / 16 ≤ 4 * C₁ * (G + θ + B) := by
      have : 64 * C₁ * ϑ ≤ s * κ * ϑ := by gcongr
      nlinarith
    have g5 : ϑ ≤ 64 * C₁ / κ / s * (G + θ + B) := by
      rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    have g6 : 64 * C₁ / κ / s * (G + θ + B) ≤ max (64 * C₁ / κ + 1) (4 * C₁ / κ + 1) / s * (G + θ + B) := by gcongr
    linarith [sq_nonneg τ]
  · have h1 := entry_gain (d := d) F (by exact_mod_cast n0) x
    have h2 : E d (Last.ind (nb F)) ≤ E d (Last.ind (nbi F s)) := E_mono fun X _ => ind_mono (nbi_mono F s1) X
    rw [← knorm_mul_dir (Last.ind F) x, abs_mul, abs_of_nonneg (knorm_nonneg _)] at h1
    have h3 : κ * |dir d (Last.ind F) x| ≤ 4 * C₁ * (ϑ + G + θ + B) := by
      have : κ * |dir d (Last.ind F) x| ≤ knorm d (Last.ind F) * |dir d (Last.ind F) x| := by gcongr
      linarith
    have h4 : |dir d (Last.ind F) x| ≤ 4 * C₁ / κ * (ϑ + G + θ + B) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ κ0]; linarith
    refine h4.trans ?_
    gcongr
    exact le_max_of_le_right (by linarith)

end Locate
