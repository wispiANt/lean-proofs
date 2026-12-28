module

public import FixedProof.Locate.Mean

@[expose] public section

/-!
# Lemma 52 with the degree one part as given
-/

open Finset LastTools
open scoped BigOperators

namespace Locate

lemma ls_real {c0 C₁ K T G μ x y a b' LS : ℝ} (c00 : 0 < c0) (c01 : c0 ≤ 1 / 2) (C11 : 1 ≤ C₁) (K1 : 1 ≤ K)
    (hT : T = c0 / (64 * C₁ * K)) (x0 : 0 ≤ x) (y0 : 0 ≤ y) (a0 : 0 ≤ a) (b0 : 0 ≤ b') (hb : b' ≤ x) (hx : x ≤ T ^ 2 / 80)
    (m : μ + c0 * (x + y) ≤ C₁ * (G + LS + pw (a + b')) + 2 * a) (aK : a ≤ K * x ^ 2) : μ + c0 / 2 * (x + y) ≤ C₁ * (G + LS) := by
  have K0 : 0 < K := by linarith
  have T0 : 0 < T := by rw [hT]; positivity
  have CT : C₁ * T ≤ c0 / 64 := by
    rw [hT, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 1 * (C₁ * c0) ≤ K * (C₁ * c0) := by gcongr
    linarith
  have KT : K * T ≤ c0 / 64 := by
    rw [hT, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 1 * (K * c0) ≤ C₁ * (K * c0) := by gcongr
    linarith
  have T1 : T ≤ 1 := by
    have : 1 * T ≤ C₁ * T := by gcongr
    linarith
  have TT : T ^ 2 ≤ T := by nlinarith
  have ax : a ≤ c0 / 64 * x := aK.trans (by
    calc K * x ^ 2 = K * x * x := by ring
      _ ≤ K * T * x := by gcongr; linarith
      _ ≤ _ := by gcongr)
  have ax' : a ≤ x := ax.trans (by nlinarith)
  have w1 : pw (a + b') ≤ T * (2 * x) := by
    refine (pw_mono (by linarith) (by linarith : a + b' ≤ 2 * x)).trans ?_
    unfold pw; rw [mul_comm]; gcongr
    exact Real.sqrt_le_iff.2 ⟨T0.le, by linarith [sq_nonneg T]⟩
  have w2 : C₁ * pw (a + b') ≤ c0 / 64 * (2 * x) := by
    calc _ ≤ C₁ * (T * (2 * x)) := by gcongr
      _ = C₁ * T * (2 * x) := by ring
      _ ≤ _ := by gcongr
  have e : C₁ * (G + LS + pw (a + b')) = C₁ * (G + LS) + C₁ * pw (a + b') := by ring
  have q1 := mul_nonneg c00.le x0
  have q2 := mul_nonneg c00.le y0
  rw [e] at m; linarith

/-- (17.4): the mean of a family close to `H_c` is bounded by the degree one part. -/
theorem mean_ls {r : ℕ} (hr : 3 ≤ r) {p₀ : ℝ} (hp : 0 < p₀) : ∃ C ε : ℝ, 1 ≤ C ∧ 0 < ε ∧
    ∀ {n d h g s : ℕ} {q θ : ℝ} (_ : Num r n d h g p₀ q θ) (F : Finset (Finset (Fin n))) (c : Fin n → ℝ) (γ : ℝ),
      Last.Shifted F → Last.Feasible r s F → h < s → Dir c γ → 0 ≤ γ → γ ≤ ε → q ≤ ε → (E d fun X => |Last.ind F X - half c X|) ≤ ε →
      E d (Last.ind F) - 1 / 2 ≤ C * (γ + θ + layerSq d (fun X => Last.ind F X - half c X)) := by
  obtain ⟨κ₂, k0, k1, H⟩ := master_uniform hr hp
  obtain ⟨b, rfl⟩ : ∃ b, r = b + 1 := ⟨r - 1, by omega⟩
  have hb : 2 ≤ b := by omega
  have b2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  obtain ⟨c0, C₁, c00, c01, C11, H⟩ := H (κ₂ / (2 * b)) (by positivity) (div_le_self k0.le (by linarith))
  obtain ⟨C₂, ε₂, C20, ε20, P⟩ := pair_est hb k0
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = c0 / (64 * C₁ * (C₂ + 1)) := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; positivity
  refine ⟨C₁, min (min ε₂ (1 / 2)) (T ^ 2 / 80), C11, by positivity, fun {n d h g s q θ} N F c γ hs hf hhs hc γ0 hγ hq hζ => ?_⟩
  have g1 : γ ≤ ε₂ := hγ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have g2 : γ ≤ 1 / 2 := hγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have q1 : q ≤ ε₂ := hq.trans ((min_le_left _ _).trans (min_le_left _ _))
  have z1 := hζ.trans (min_le_right _ _)
  have m := H N F c γ hs hf hhs hc γ0 (by linarith)
  have pe := P N F c γ hf hhs hc g1 q1
  have hb0 : (0 : ℝ) < b := by linarith
  have ke : 0 < κ₂ / (2 * b) := by positivity
  have x1 : E d (famB F c (κ₂ / (2 * b))) ≤ E d fun X => |Last.ind F X - half c X| := E_mono fun X _ => by
    unfold famB evB
    split
    · rename_i hh
      have : half c X = 1 := if_pos (ke.le.trans hh.2)
      rw [hh.1, this]; norm_num
    · exact abs_nonneg _
  have b1 : E d (famB F c κ₂) ≤ E d (famB F c (κ₂ / (2 * b))) := E_mono fun X _ => by
    unfold famB evB
    have : κ₂ / (2 * b) ≤ κ₂ := div_le_self k0.le (by linarith)
    split
    · rename_i hh; rw [if_pos ⟨hh.1, this.trans hh.2⟩]
    · split <;> norm_num
  have x0 : 0 ≤ E d (famB F c (κ₂ / (2 * b))) := E_nonneg fun X _ => (famB_mem _ _ _ _).1
  have y0 : 0 ≤ E d (famD F c) := E_nonneg fun X _ => (famD_mem _ _ _).1
  have := ls_real (G := γ + θ) (LS := layerSq d (fun X => Last.ind F X - half c X)) (μ := E d (Last.ind F) - 1 / 2) c00 c01 C11 (by linarith : 1 ≤ C₂ + 1) hT x0
    y0 (E_nonneg fun X _ => (famA_mem _ _ _ _).1)
    (E_nonneg fun X _ => (famB_mem _ _ _ _).1) b1 (x1.trans z1) (by linarith) (pe.trans (by gcongr; linarith))
  have := mul_nonneg (half_pos c00).le (add_nonneg x0 y0)
  linarith

end Locate
