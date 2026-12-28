module

public import FixedProof.Locate.NbdMean

@[expose] public section

/-!
# Directions near a given one, and clipping
-/

open Finset LastTools
open scoped BigOperators

namespace Locate

variable {n d : ℕ}

/-- half spaces of near directions agree up to a small probability -/
lemma half_close (h0 : 0 < d) (h : d < n) {p₀ : ℝ} (hp : 0 < p₀) (lo : p₀ ≤ (d : ℝ) / n) (hi : (d : ℝ) / n ≤ 1 - p₀) {c a : Fin n → ℝ} {γ : ℝ}
    (hc : Dir c γ) (γ0 : 0 ≤ γ) (ha : ∑ x, a x = 0) {ρ : ℝ} (hρ : 0 < ρ) :
    (E d fun X => |half c X - half a X|) ≤ ρ / p₀ + 20 * γ / p₀ + (∑ x, (a x - c x) ^ 2) / ρ ^ 2 := by
  have v1 := vf_ge hp h0 h lo hi
  have v0 := vf_pos h0 h
  have p1 : p₀ ≤ 1 / 2 := by linarith
  have sv : p₀ ≤ √(vf n d) := Real.le_sqrt_of_sq_le v1
  have sv0 : 0 < √(vf n d) := by linarith
  have sp : p₀ / 2 ≤ √((d : ℝ) / n * (1 - d / n)) := Real.le_sqrt_of_sq_le (by nlinarith)
  have sb := slice_small_ball (M := (univ : Finset (Fin n))) (k := d) h0 (by simpa using h) (c := c) hc.sum hc.norm (γ := γ) (fun x _ => hc.le x)
    (a := -(ρ / √(vf n d))) (b := ρ / √(vf n d)) (by linarith [div_pos hρ sv0])
  rw [vfac_eq, card_univ, Fintype.card_fin] at sb
  have e1 : √(vf n d) * (ρ / √(vf n d)) = ρ := by field_simp
  rw [mul_neg, e1] at sb
  have s0 : ∑ x, (a x - c x) = 0 := by rw [sum_sub_distrib, ha, hc.sum, sub_zero]
  have m2 : E d (fun X => Last.lin (fun x => a x - c x) X ^ 2) ≤ ∑ x, (a x - c x) ^ 2 := by
    rw [E_lin_sq h.le s0]
    exact mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) (vf_le_one h.le (by omega))
  classical
  calc _ ≤ E d (fun X => (if -ρ ≤ ∑ x ∈ X, c x ∧ ∑ x ∈ X, c x ≤ ρ then (1 : ℝ) else 0) + 1 / ρ ^ 2 * Last.lin (fun x => a x - c x) X ^ 2) := E_mono fun X _ => by
        have e : Last.lin (fun x => a x - c x) X = Last.lin a X - Last.lin c X := by unfold Last.lin; rw [sum_sub_distrib]
        change _ ≤ (if -ρ ≤ Last.lin c X ∧ Last.lin c X ≤ ρ then (1 : ℝ) else 0) + _
        have q0 : 0 ≤ 1 / ρ ^ 2 * Last.lin (fun x => a x - c x) X ^ 2 := by positivity
        by_cases hs : -ρ ≤ Last.lin c X ∧ Last.lin c X ≤ ρ
        · rw [if_pos hs]
          have : |half c X - half a X| ≤ 1 := by unfold half; split <;> split <;> norm_num
          linarith
        · rw [if_neg hs, zero_add]
          by_cases heq : half c X = half a X
          · rw [heq, sub_self, abs_zero]; exact q0
          have h1 : |half c X - half a X| ≤ 1 := by unfold half; split <;> split <;> norm_num
          refine h1.trans ?_
          rw [one_div_mul_eq_div, one_le_div (by positivity), e, sq_le_sq, abs_of_pos hρ]
          unfold half at heq
          rw [not_and_or, not_le, not_le] at hs
          rcases hs with hs | hs
          · rw [if_neg (by linarith)] at heq
            have : 0 ≤ Last.lin a X := by by_contra hh; rw [if_neg hh] at heq; exact heq rfl
            rw [abs_of_nonneg (by linarith)]; linarith
          · rw [if_pos (by linarith)] at heq
            have : Last.lin a X < 0 := by by_contra hh; rw [if_pos (not_lt.1 hh)] at heq; exact heq rfl
            rw [abs_of_neg (by linarith)]; linarith
    _ = sprob univ d (fun X => -ρ ≤ ∑ x ∈ X, c x ∧ ∑ x ∈ X, c x ≤ ρ) + 1 / ρ ^ 2 * E d (fun X => Last.lin (fun x => a x - c x) X ^ 2) := by
        rw [E_add, E_mul]; congr 1; unfold sprob E; refine smean_congr fun X _ _ => ?_; congr
    _ ≤ _ := by
        have t1 : (ρ / √(vf n d) - -(ρ / √(vf n d))) / 2 ≤ ρ / p₀ := by
          rw [show (ρ / √(vf n d) - -(ρ / √(vf n d))) / 2 = ρ / √(vf n d) by ring]; gcongr
        have t2 : 10 * γ / √((d : ℝ) / n * (1 - d / n)) ≤ 20 * γ / p₀ := by
          calc _ ≤ 10 * γ / (p₀ / 2) := by gcongr
            _ = _ := by field_simp; ring
        have t3 : 1 / ρ ^ 2 * E d (fun X => Last.lin (fun x => a x - c x) X ^ 2) ≤ (∑ x, (a x - c x) ^ 2) / ρ ^ 2 := by
          rw [one_div_mul_eq_div]; gcongr
        linarith

/-- a family near a half space: size and direction of its linear part -/
theorem near_dir {p₀ : ℝ} (hp : 0 < p₀) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ {n d : ℕ}, 0 < d → d < n → p₀ ≤ (d : ℝ) / n → (d : ℝ) / n ≤ 1 - p₀ →
    ∀ (F : Finset (Finset (Fin n))) (c₀ : Fin n → ℝ) (γ₀ : ℝ), Last.Shifted F → Dir c₀ γ₀ → 0 ≤ γ₀ → γ₀ ≤ δ →
      (E d fun X => |Last.ind F X - half c₀ X|) ≤ δ →
      p₀ * phi 0 / 2 ≤ knorm d (Last.ind F) ∧ Dir (dir d (Last.ind F)) ε ∧
      ∀ c : Fin n → ℝ, ∑ x, c x = 0 → ∑ x, (c x - dir d (Last.ind F) x) ^ 2 ≤ δ → (E d fun X => |Last.ind F X - half c X|) ≤ ε := by
  have ph := phi_zero_bounds
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = p₀ * phi 0 := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; exact mul_pos hp ph.1
  -- `ρ` with `ρ / p₀ ≤ ε / 4`
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = p₀ * ε / 8 := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  obtain ⟨e₁, he₁⟩ : ∃ e₁, e₁ = min (min (1 / 4) (ε / 2)) (ε * ρ ^ 2 / 16) := ⟨_, rfl⟩
  have e10 : 0 < e₁ := by rw [he₁]; positivity
  -- `δ` so that `4 (6500 δ) / κ² ≤ e₁²`
  refine ⟨min (min (e₁ ^ 2 * κ ^ 2 / 26000) (min 1 (ε / 2))) (min (ε / 8) (min (p₀ * ε / 160) (ε * ρ ^ 2 / 16))), by positivity,
    fun {n d} h0 h lo hi F c₀ γ₀ hs hc g0 hg hz => ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (min (e₁ ^ 2 * κ ^ 2 / 26000) (min 1 (ε / 2))) (min (ε / 8) (min (p₀ * ε / 160) (ε * ρ ^ 2 / 16))) := ⟨_, rfl⟩
  rw [← hδ] at hg hz ⊢
  have d1 : δ ≤ e₁ ^ 2 * κ ^ 2 / 26000 := by rw [hδ]; exact (min_le_left _ _).trans (min_le_left _ _)
  have d2 : δ ≤ 1 := by rw [hδ]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have d3 : δ ≤ ε / 2 := by rw [hδ]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have d4 : δ ≤ ε / 8 := by rw [hδ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have d5 : δ ≤ p₀ * ε / 160 := by rw [hδ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have d6 : δ ≤ ε * ρ ^ 2 / 16 := by rw [hδ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have e2 : e₁ ≤ 1 / 4 := by rw [he₁]; exact (min_le_left _ _).trans (min_le_left _ _)
  have e3 : e₁ ≤ ε / 2 := by rw [he₁]; exact (min_le_left _ _).trans (min_le_right _ _)
  have e4 : e₁ ≤ ε * ρ ^ 2 / 16 := by rw [he₁]; exact min_le_right _ _
  have ind01 : ∀ X, 0 ≤ Last.ind F X ∧ Last.ind F X ≤ 1 := fun X => ⟨Last.ind_nonneg F X, Last.ind_le_one F X⟩
  have n0 : 0 < n := by omega
  have rg := regression h0 h hc (hg.trans d2) ind01
  have kk : κ ≤ kap n d := by
    rw [hκ]; unfold kap; gcongr
    · exact ph.1.le
    · exact Real.le_sqrt_of_sq_le (vf_ge hp h0 h lo hi)
  have kp := kap_pos h0 h
  have rs : ∑ x, (cen d (Last.ind F) x - kap n d * c₀ x) ^ 2 ≤ e₁ ^ 2 * κ ^ 2 / 4 := by linarith
  have k1 := (knorm_sub_sq (d := d) hc.norm (Last.ind F) kp.le).trans rs
  have k2 : |knorm d (Last.ind F) - kap n d| ≤ e₁ * κ / 2 := abs_le_of_sq_le_sq (by linarith [show (e₁ * κ / 2) ^ 2 = e₁ ^ 2 * κ ^ 2 / 4 by ring]) (by positivity)
  have k3 : κ / 2 ≤ knorm d (Last.ind F) := by
    have := (abs_le.1 k2).1
    have : e₁ * κ ≤ 1 / 4 * κ := by gcongr
    linarith
  have kpos : 0 < knorm d (Last.ind F) := by linarith
  have d7 := dir_sub_sq (d := d) hc.norm (Last.ind F) kpos kp.le
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ x, (dir d (Last.ind F) x - c₀ x) ^ 2 := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := by rw [hZ]; exact sum_nonneg fun _ _ => sq_nonneg _
  rw [← hZ] at d7
  have Z1 : Z ≤ e₁ ^ 2 := by
    have h1 : κ ^ 2 * Z ≤ kap n d ^ 2 * Z := by gcongr
    have h2 : κ ^ 2 * Z ≤ κ ^ 2 * e₁ ^ 2 := by linarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  have dn : ∑ x, dir d (Last.ind F) x ^ 2 = 1 := by
    unfold dir; simp only [div_pow, ← sum_div]
    rw [show knorm d (Last.ind F) ^ 2 = ∑ x, cen d (Last.ind F) x ^ 2 from Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    refine div_self fun h => ?_
    have : knorm d (Last.ind F) = 0 := by unfold knorm; rw [h, Real.sqrt_zero]
    linarith
  refine ⟨by rw [← hκ]; exact k3, ⟨fun x y hxy => ?_, ?_, dn, fun x => ?_⟩, fun c c0 cd => ?_⟩
  · unfold dir; exact div_le_div_of_nonneg_right (cen_mono hs hxy) kpos.le
  · unfold dir; rw [← sum_div, sum_cen _ n0, zero_div]
  · have h1 : (dir d (Last.ind F) x - c₀ x) ^ 2 ≤ e₁ ^ 2 := by
      refine le_trans ?_ Z1; rw [hZ]
      exact single_le_sum (f := fun x => (dir d (Last.ind F) x - c₀ x) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x)
    have h2 := abs_le_of_sq_le_sq h1 e10.le
    have h3 := hc.le x
    have : |dir d (Last.ind F) x| ≤ |dir d (Last.ind F) x - c₀ x| + |c₀ x| := by
      have := abs_add_le (dir d (Last.ind F) x - c₀ x) (c₀ x); simpa using this
    linarith
  · have h1 := half_close h0 h hp lo hi hc g0 c0 ρ0
    have h2 : ∑ x, (c x - c₀ x) ^ 2 ≤ 2 * δ + 2 * e₁ := by
      calc _ ≤ ∑ x, (2 * (c x - dir d (Last.ind F) x) ^ 2 + 2 * (dir d (Last.ind F) x - c₀ x) ^ 2) := sum_le_sum fun x _ => by
            nlinarith [sq_nonneg ((c x - dir d (Last.ind F) x) - (dir d (Last.ind F) x - c₀ x))]
        _ ≤ _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← hZ]; nlinarith
    have h3 : (∑ x, (c x - c₀ x) ^ 2) / ρ ^ 2 ≤ ε / 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h4 : ρ / p₀ = ε / 8 := by rw [hρ]; field_simp
    have h5 : 20 * γ₀ / p₀ ≤ ε / 8 := by rw [div_le_iff₀ hp]; linarith
    calc _ ≤ E d (fun X => |Last.ind F X - half c₀ X| + |half c₀ X - half c X|) := E_mono fun X _ => abs_sub_le _ _ _
      _ ≤ _ := by rw [E_add]; linarith

/-- the entries below half of a level above `n^{-1/2}` -/
lemma count_low {a : Fin n → ℝ} (h0 : ∑ x, a x = 0) (h1 : ∑ x, a x ^ 2 = 1) {ϑ : ℝ} (hϑ : 0 < ϑ) (hn : 1 ≤ n * ϑ ^ 2) :
    (n : ℝ) / 6 ≤ (univ.filter fun x => a x < ϑ / 2).card := by
  set S := univ.filter fun x => a x < ϑ / 2 with hS
  by_contra hc; push Not at hc
  have cs : (S.card : ℝ) + (univ.filter fun x => ¬ a x < ϑ / 2).card = n := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun x => a x < ϑ / 2)
    rw [card_univ, Fintype.card_fin] at this; exact_mod_cast this
  set M : ℝ := ((univ.filter fun x => ¬ a x < ϑ / 2).card : ℝ) with hM
  have s1 : M * (ϑ / 2) ≤ ∑ x ∈ univ.filter (fun x => ¬ a x < ϑ / 2), a x := by
    rw [hM, ← nsmul_eq_mul]; exact card_nsmul_le_sum _ _ _ fun x hx => not_lt.1 (mem_filter.1 hx).2
  have s2 : ∑ x ∈ S, a x + ∑ x ∈ univ.filter (fun x => ¬ a x < ϑ / 2), a x = 0 := by rw [hS, sum_filter_add_sum_filter_not, h0]
  have s3 : (∑ x ∈ S, a x) ^ 2 ≤ S.card * ∑ x ∈ S, a x ^ 2 := sq_sum_le_card_mul_sum_sq
  have s4 : ∑ x ∈ S, a x ^ 2 ≤ 1 := by rw [← h1]; exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have M0 : 0 ≤ M := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have s5 : (M * (ϑ / 2)) ^ 2 ≤ S.card := by
    calc _ ≤ (-∑ x ∈ S, a x) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = (∑ x ∈ S, a x) ^ 2 := neg_sq _
      _ ≤ S.card * 1 := s3.trans (by gcongr)
      _ = _ := mul_one _
  have n0 : (0 : ℝ) < n := by
    rcases (Nat.cast_nonneg n : (0 : ℝ) ≤ n).eq_or_lt with h | h
    · rw [← h] at hn; linarith
    · exact h
  have M1 : 5 / 6 * n ≤ M := by linarith
  have s6 : (5 / 6 * n) ^ 2 * (ϑ / 2) ^ 2 ≤ S.card := by
    refine le_trans ?_ s5; rw [← mul_pow]; gcongr
  have s7 : (5 / 6 * (n : ℝ)) ^ 2 * (ϑ / 2) ^ 2 = 25 / 144 * n * (n * ϑ ^ 2) := by ring
  rw [s7] at s6
  nlinarith

/-- a level with about `L` entries above it -/
lemma exists_level (a : Fin n → ℝ) {L : ℕ} (hL : 1 ≤ L) (hn : L ≤ n) : ∃ ϑ : ℝ, 0 ≤ ϑ ∧ (∃ x, ϑ = |a x|) ∧ L ≤ (univ.filter fun x => ϑ ≤ |a x|).card ∧
    (univ.filter fun x => ϑ < |a x|).card ≤ L := by
  classical
  let V := (univ.image fun x => |a x|).filter fun v => L ≤ (univ.filter fun x => v ≤ |a x|).card
  have n0 : 0 < n := by omega
  haveI : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
  have Vne : V.Nonempty := by
    obtain ⟨x, -, hx⟩ := exists_min_image univ (fun x => |a x|) univ_nonempty
    refine ⟨|a x|, mem_filter.2 ⟨mem_image_of_mem _ (mem_univ x), ?_⟩⟩
    rw [filter_true_of_mem fun y _ => hx y (mem_univ y), card_univ, Fintype.card_fin]; exact hn
  obtain ⟨h1, h2⟩ := mem_filter.1 (V.max'_mem Vne)
  obtain ⟨x, -, hx⟩ := mem_image.1 h1
  refine ⟨V.max' Vne, by rw [← hx]; exact abs_nonneg _, ⟨x, hx.symm⟩, h2, ?_⟩
  by_contra hc; push Not at hc
  obtain ⟨y, hy, hm⟩ := exists_min_image (univ.filter fun x => V.max' Vne < |a x|) (fun x => |a x|) (card_pos.1 (by omega))
  have : |a y| ∈ V := by
    refine mem_filter.2 ⟨mem_image_of_mem _ (mem_univ y), hc.le.trans (card_le_card fun z hz => ?_)⟩
    exact mem_filter.2 ⟨mem_univ _, hm z hz⟩
  exact absurd (V.le_max' _ this) (not_le.2 (mem_filter.1 hy).2)

theorem clip {a : Fin n → ℝ} {τ : ℝ} (ha : Dir a τ) {L : ℕ} (hL : 1 ≤ L) (hn : L ≤ n) (hs : L * τ ^ 2 ≤ 1 / 16) :
    ∃ (ϑ : ℝ) (c : Fin n → ℝ), 0 ≤ ϑ ∧ ϑ ≤ τ ∧ L ≤ (univ.filter fun x => ϑ ≤ |a x|).card ∧ Dir c (4 * ϑ) ∧ ∑ x, (c x - a x) ^ 2 ≤ 2 * (L * τ ^ 2) := by
  obtain ⟨ϑ, h0, ⟨x₀, hx₀⟩, h1, h2⟩ := exists_level a hL hn
  have ϑτ : ϑ ≤ τ := hx₀ ▸ ha.le x₀
  let b : Fin n → ℝ := fun x => max (-ϑ) (min ϑ (a x))
  have b1 : ∀ x, |b x| ≤ ϑ := fun x => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have bm : Monotone b := fun x y h => max_le_max le_rfl (min_le_min le_rfl (ha.mono h))
  have ba : ∑ x, (b x - a x) ^ 2 ≤ L * τ ^ 2 := by
    calc _ = ∑ x ∈ univ.filter (fun x => ϑ < |a x|), (b x - a x) ^ 2 := by
          rw [sum_filter]; refine sum_congr rfl fun x _ => ?_
          split
          · rfl
          · rename_i hx; have := abs_le.1 (not_lt.1 hx)
            have : b x = a x := by simp only [b]; rw [min_eq_right this.2, max_eq_right this.1]
            rw [this]; ring
      _ ≤ ∑ x ∈ univ.filter (fun x => ϑ < |a x|), τ ^ 2 := sum_le_sum fun x hx => by
          have hx := (mem_filter.1 hx).2
          have hl := ha.le x
          rw [sq_le_sq, abs_of_nonneg (h0.trans ϑτ)]
          rcases lt_abs.1 hx with h | h
          · have : b x = ϑ := by simp only [b]; rw [min_eq_left h.le, max_eq_right (by linarith)]
            rw [this, abs_of_neg (by linarith)]; linarith [(abs_le.1 hl).2]
          · have : b x = -ϑ := by simp only [b]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
            rw [this, abs_of_pos (by linarith)]; linarith [(abs_le.1 hl).1]
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; gcongr
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨m, hm⟩ : ∃ m, m = (∑ x, b x) / n := ⟨_, rfl⟩
  have m1 : |m| ≤ ϑ := by
    rw [hm, abs_div, abs_of_pos n0, div_le_iff₀ n0]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => b1 x).trans_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  let c₁ : Fin n → ℝ := fun x => b x - m
  have c0 : ∑ x, c₁ x = 0 := by
    simp only [c₁, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; rw [hm]; field_simp; ring
  have ca : ∑ x, (c₁ x - a x) ^ 2 ≤ L * τ ^ 2 := by
    have e : ∀ x, (c₁ x - a x) ^ 2 = (b x - a x) ^ 2 - 2 * m * (b x - a x) + m ^ 2 := fun x => by simp only [c₁]; ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ha.sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ∑ x, b x = n * m := by rw [hm]; field_simp
    rw [this]; nlinarith [mul_nonneg n0.le (sq_nonneg m)]
  obtain ⟨N, hN⟩ : ∃ N, N = √(∑ x, c₁ x ^ 2) := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hN]; exact Real.sqrt_nonneg _
  have N2 : N ^ 2 = ∑ x, c₁ x ^ 2 := by rw [hN]; exact Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨I, hI⟩ : ∃ I, I = ∑ x, c₁ x * a x := ⟨_, rfl⟩
  have I1 : I ≤ N := by
    have := sum_mul_le_norm univ c₁ a
    rw [ha.norm, Real.sqrt_one, mul_one, ← hN, ← hI] at this; exact this
  have ex : ∑ x, (c₁ x - a x) ^ 2 = N ^ 2 - 2 * I + 1 := by
    have e : ∀ x, (c₁ x - a x) ^ 2 = c₁ x ^ 2 - 2 * (c₁ x * a x) + a x ^ 2 := fun x => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]; rw [ha.norm, ← N2, ← hI]
  rw [ex] at ca
  have N1 : 1 / 2 ≤ N := by nlinarith [sq_nonneg (N - 1)]
  have Np : 0 < N := by linarith
  refine ⟨ϑ, fun x => c₁ x / N, h0, ϑτ, h1, ⟨fun x y h => ?_, ?_, ?_, fun x => ?_⟩, ?_⟩
  · exact div_le_div_of_nonneg_right (sub_le_sub_right (bm h) m) N0
  · rw [← sum_div, c0, zero_div]
  · simp only [div_pow, ← sum_div]; rw [← N2]; field_simp
  · rw [abs_div, abs_of_pos Np, div_le_iff₀ Np]
    have : |c₁ x| ≤ 2 * ϑ := (abs_sub _ _).trans (by linarith [b1 x])
    nlinarith
  · have e : ∀ x, (c₁ x / N - a x) ^ 2 = c₁ x ^ 2 / N ^ 2 - 2 / N * (c₁ x * a x) + a x ^ 2 := fun x => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div]
    rw [ha.norm, ← N2, ← hI, div_self (by positivity)]
    have h3 : 2 - 2 * (L * τ ^ 2) ≤ 2 / N * I := by
      rw [div_mul_eq_mul_div, le_div_iff₀ Np]
      have : 0 ≤ L * τ ^ 2 := by positivity
      nlinarith [sq_nonneg (N - 1)]
    linarith

end Locate
