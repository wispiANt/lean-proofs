module

public import FixedProof.Locate.PairEst
public import FixedProof.Locate.Regress2

@[expose] public section

/-!
# Lemma 52, usable form

For a family close to `H_c`, a lower bound of the mean bounds everything else.
-/

open Finset LastTools
open scoped BigOperators

namespace Locate

variable {n d : ℕ}

/-- `D ≤ y + C y^{3/4}` -/
lemma defect_sq_le (h : d ≤ n) (F : Finset (Finset (Fin n))) {c : Fin n → ℝ} {γ : ℝ} (hc : Dir c γ) :
    defect d (Last.ind F) c ^ 2 ≤ (2 + 2 * √(2 * momC 4)) * pw (E d (famD F c)) := by
  set y := E d (famD F c) with hy
  set M := 2 * momC 4 with hM
  have y0 : 0 ≤ y := E_nonneg fun X _ => (famD_mem F c X).1
  have y1 : y ≤ 1 := E_le h fun X _ => (famD_mem F c X).2
  have M0 : 0 ≤ M := by
    have := E_lin_four h hc.sum; rw [hc.norm] at this
    have h0 : 0 ≤ E d fun X => Last.lin c X ^ 4 := E_nonneg fun X _ => by positivity
    rw [hM]; linarith
  have h1 : defect d (Last.ind F) c ≤ y + E d fun X => famD F c X * |Last.lin c X| := by
    unfold defect; rw [hy, ← E_add]
    refine E_mono fun X _ => ?_
    unfold famD
    have a0 := abs_nonneg (Last.ind F X - half c X)
    have b0 := abs_nonneg (Last.lin c X)
    rcases le_total |Last.lin c X| 1 with hl | hl
    · rw [min_eq_left hl]; nlinarith [mul_nonneg (mul_nonneg a0 b0) b0]
    · rw [min_eq_right hl]; nlinarith
  set Z := E d fun X => famD F c X * |Last.lin c X| with hZ
  have Z0 : 0 ≤ Z := E_nonneg fun X _ => mul_nonneg (famD_mem F c X).1 (abs_nonneg _)
  have h4 : Z ^ 4 ≤ y ^ 3 * M := by
    refine (E_holder (famD_mem F c)).trans ?_
    have := E_lin_four h hc.sum; rw [hc.norm] at this
    gcongr; linarith
  have h2 : Z ^ 2 ≤ √M * pw y := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (mul_nonneg (Real.sqrt_nonneg _) (pw_nonneg y0)) ?_
    rw [mul_pow, pw_sq y0, Real.sq_sqrt M0]; linarith
  have h3 := sq_le_pw y0 y1
  have D0 : 0 ≤ defect d (Last.ind F) c := E_nonneg fun X _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  calc _ ≤ (y + Z) ^ 2 := by gcongr
    _ ≤ 2 * y ^ 2 + 2 * Z ^ 2 := by nlinarith [sq_nonneg (y - Z)]
    _ ≤ _ := by linarith

/-- arithmetic for `mean_bound` -/
lemma mean_arith {c0 C K G T μ x y a w w' LS B : ℝ} (hc0 : 0 < c0) (hc1 : c0 ≤ 1) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (x0 : 0 ≤ x) (y0 : 0 ≤ y) (B0 : 0 ≤ B) (G0 : 0 ≤ G)
    (hT : T = c0 / (64 * C * K ^ 2))
    (sx : x ≤ T) (hμ : |μ| ≤ T) (hB : -B ≤ μ)
    (h1 : μ + c0 * (x + y) ≤ C * (G + LS + w) + 2 * a) (h2 : LS ≤ K * (w' + μ ^ 2 + G)) (hw' : w' ≤ T * y) (hw : w ≤ T * (x + a)) (ha : a ≤ K * x ^ 2) :
    |μ| + x + y ≤ 32 * C * K / c0 * (G + B) := by
  have CK : 1 ≤ C * K := by nlinarith
  have K0 : 0 < K := by linarith
  have C0 : 0 < C := by linarith
  have T0 : 0 < T := by rw [hT]; positivity
  have e1 : C * K ^ 2 * T = c0 / 64 := by rw [hT]; field_simp
  have KK : K ≤ K ^ 2 := by nlinarith
  have f1 : C * K * T ≤ c0 / 64 := by
    rw [← e1]; have := mul_le_mul_of_nonneg_left KK C0.le; nlinarith
  have f2 : K * T ≤ c0 / 64 := by
    refine le_trans ?_ f1; have : K ≤ C * K := le_mul_of_one_le_left K0.le hC
    exact mul_le_mul_of_nonneg_right this T0.le
  have f3 : C * T ≤ c0 / 64 := by
    refine le_trans ?_ f1; have : C ≤ C * K := le_mul_of_one_le_right C0.le hK
    exact mul_le_mul_of_nonneg_right this T0.le
  have a1 : a ≤ c0 / 64 * x := by
    refine ha.trans ?_
    calc K * x ^ 2 ≤ K * (T * x) := by gcongr; nlinarith
      _ = K * T * x := by ring
      _ ≤ _ := by gcongr
  have m1 : μ ^ 2 ≤ T * |μ| := by rw [← sq_abs]; nlinarith [abs_nonneg μ]
  have s1 : C * w ≤ c0 / 64 * (2 * x) := by
    calc C * w ≤ C * (T * (x + a)) := by gcongr
      _ = C * T * (x + a) := by ring
      _ ≤ C * T * (2 * x) := by gcongr; nlinarith
      _ ≤ _ := by gcongr
  have s2 : C * LS ≤ c0 / 64 * y + c0 / 64 * |μ| + C * K * G := by
    calc C * LS ≤ C * (K * (T * y + T * |μ| + G)) := by gcongr; exact h2.trans (by gcongr)
      _ = C * K * T * y + C * K * T * |μ| + C * K * G := by ring
      _ ≤ _ := by gcongr
  have s3 : C * G ≤ C * K * G := by gcongr; exact le_mul_of_one_le_right C0.le hK
  have m2 : |μ| ≤ μ + 2 * B := by rcases abs_cases μ with h | h <;> linarith
  have s4 : μ + c0 * (x + y) ≤ 2 * (C * K * G) + c0 / 64 * (4 * x + y + |μ|) := by
    have : C * (G + LS + w) = C * G + C * LS + C * w := by ring
    linarith
  have key : c0 / 2 * (|μ| + x + y) ≤ 2 * (C * K * G) + 2 * B := by
    have p1 := abs_nonneg μ
    have : c0 * |μ| ≤ |μ| := mul_le_of_le_one_left p1 hc1
    have q1 := mul_nonneg hc0.le x0
    have q2 := mul_nonneg hc0.le y0
    have e2 : c0 / 64 * (4 * x + y + |μ|) = (4 * (c0 * x) + c0 * y + c0 * |μ|) / 64 := by ring
    have e3 : c0 / 2 * (|μ| + x + y) = (c0 * |μ| + c0 * x + c0 * y) / 2 := by ring
    have e4 : c0 * (x + y) = c0 * x + c0 * y := by ring
    have p2 := mul_nonneg hc0.le p1
    rw [e3]; rw [e2, e4] at s4; linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
  have : B ≤ C * K * B := le_mul_of_one_le_left B0 CK
  have p3 : 0 ≤ C * K * G := by positivity
  have p4 : 0 ≤ C * K * B := by positivity
  have e5 : 32 * C * K * (G + B) = 32 * (C * K * G) + 32 * (C * K * B) := by ring
  have e6 : c0 / 2 * (|μ| + x + y) = (|μ| + x + y) * c0 / 2 := by ring
  rw [e5]; rw [e6] at key; linarith

/-- the real-number part of `mean_bound` -/
lemma mean_real {c0 C₁ K T A G μ x y a b' LS B : ℝ} (c00 : 0 < c0) (c01 : c0 ≤ 1 / 2) (C11 : 1 ≤ C₁) (K1 : 1 ≤ K)
    (hT : T = c0 / (64 * C₁ * K ^ 2)) (hA : A = 32 * C₁ * K / c0) (x0 : 0 ≤ x) (y0 : 0 ≤ y) (a0 : 0 ≤ a) (b0 : 0 ≤ b') (hb : b' ≤ x) (B0 : 0 ≤ B) (G0 : 0 ≤ G)
    (hx : x ≤ T ^ 2 / 80) (hy : y ≤ T ^ 2 / 80) (hμ : |μ| ≤ T) (hB : -B ≤ μ)
    (m : μ + c0 * (x + y) ≤ C₁ * (G + LS + pw (a + b')) + 2 * a) (aK : a ≤ K * x ^ 2) (LSb : LS ≤ K * (pw y + μ ^ 2 + G)) :
    |μ| + x + y ≤ A * (G + B) ∧ 1 ≤ A ∧ T ≤ 1 / 64 := by
  have K0 : 0 < K := by linarith
  have T0 : 0 < T := by rw [hT]; positivity
  have KK : K ≤ K ^ 2 := by nlinarith
  have h2 : K ^ 2 ≤ C₁ * K ^ 2 := le_mul_of_one_le_left (by positivity) C11
  have T1 : T ≤ 1 / 64 := by
    rw [hT, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have KT : K * T ≤ 1 := by
    rw [hT, ← mul_div_assoc, div_le_one (by positivity)]
    have : K * c0 ≤ K := mul_le_of_le_one_right K0.le (by linarith)
    linarith
  have A1 : 1 ≤ A := by
    rw [hA, le_div_iff₀ c00]
    have : 1 ≤ C₁ * K := by nlinarith
    linarith
  have TT : T ^ 2 ≤ T := by nlinarith
  have s0 := sq_nonneg T
  have pwT : ∀ x, 0 ≤ x → x ≤ T ^ 2 → pw x ≤ T * x := fun x h0 h1 => by
    unfold pw; rw [mul_comm]; gcongr; exact Real.sqrt_le_iff.2 ⟨T0.le, h1⟩
  have ax : a ≤ x := aK.trans (by
    have h3 : K * x ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith : x ≤ T) K0.le).trans KT
    calc K * x ^ 2 = K * x * x := by ring
      _ ≤ 1 * x := by gcongr
      _ = x := one_mul x)
  have w1 : pw (a + b') ≤ T * (x + a) := (pw_mono (by linarith) (by linarith : a + b' ≤ x + a)).trans (pwT _ (by linarith) (by linarith))
  have pwy := pwT y y0 (by linarith)
  refine ⟨?_, A1, T1⟩
  rw [hA]
  exact mean_arith c00 (by linarith) C11 K1 x0 y0 B0 G0 hT (by linarith) hμ hB m LSb pwy w1 aK

/-- the constants of `mean_bound` -/
lemma mean_fin {A K CD S x y μ LS Δ G a : ℝ} (A1 : 1 ≤ A) (K1 : 1 ≤ K) (CD1 : 1 ≤ CD) (S0 : 0 ≤ S) (x0 : 0 ≤ x) (y0 : 0 ≤ y) (y1 : y ≤ 1) (μ1 : |μ| ≤ 1)
    (fin : |μ| + x + y ≤ A * S) (GS : G ≤ S) (aK : a ≤ K * x ^ 2) (ds : Δ ≤ CD * pw y) (LSb : LS ≤ K * (pw y + μ ^ 2 + G)) :
    |μ| + x + y ≤ CD * (2 * K * (A + 1)) * S ∧ a ≤ CD * (2 * K * (A + 1)) * x ^ 2 ∧
      Δ ≤ CD * (2 * K * (A + 1)) * S * √(CD * (2 * K * (A + 1)) * S) ∧ LS ≤ CD * (2 * K * (A + 1)) * S := by
  have mu0 := abs_nonneg μ
  have K0 : 0 < K := by linarith
  have k1 : K ≤ K * (A + 1) := le_mul_of_one_le_right K0.le (by linarith)
  have k2 : A + 1 ≤ K * (A + 1) := le_mul_of_one_le_left (by linarith) K1
  have k3 : 2 * K * (A + 1) ≤ CD * (2 * K * (A + 1)) := le_mul_of_one_le_left (by positivity) CD1
  have k4 : 2 * K * (A + 1) = 2 * (K * (A + 1)) := by ring
  have kA : CD * A ≤ CD * (2 * K * (A + 1)) := by gcongr; linarith
  set M := CD * (2 * K * (A + 1))
  have fA : A * S ≤ M * S := by gcongr; linarith
  have yA : y ≤ A * S := by linarith
  refine ⟨fin.trans fA, aK.trans (by gcongr; linarith), ?_, ?_⟩
  · refine ds.trans ?_
    calc CD * pw y ≤ CD * (A * S * √(M * S)) := by unfold pw; gcongr; exact yA.trans fA
      _ = CD * A * S * √(M * S) := by ring
      _ ≤ _ := by gcongr
  · have h1 : pw y ≤ A * S := (pw_le_self y0 y1).trans yA
    have h2 : μ ^ 2 ≤ A * S := by
      have : μ ^ 2 ≤ |μ| := by rw [← sq_abs]; nlinarith
      linarith
    calc LS ≤ K * (A * S + A * S + S) := LSb.trans (by gcongr)
      _ ≤ 2 * K * (A + 1) * S := by nlinarith [mul_nonneg K0.le S0]
      _ ≤ M * S := by gcongr

set_option maxHeartbeats 2000000 in
/-- the thresholds of Lemma 52: `κ₂` and `κ₁ = κ₂ / (2 (r - 1))` -/
theorem mean_bound {r : ℕ} (hr : 3 ≤ r) {p₀ : ℝ} (hp : 0 < p₀) : ∃ κ₂ : ℝ, 0 < κ₂ ∧ κ₂ ≤ 1 ∧ ∃ C ε : ℝ, 1 ≤ C ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧
    ∀ {n d h g s : ℕ} {q θ : ℝ} (_ : Num r n d h g p₀ q θ) (F : Finset (Finset (Fin n))) (c : Fin n → ℝ) (γ η B : ℝ),
      Last.Shifted F → Last.Feasible r s F → h < s → Dir c γ → 0 ≤ γ → γ ≤ ε → q ≤ ε → (E d fun X => |Last.ind F X - half c X|) ≤ ε →
      ∑ x, (dir d (Last.ind F) x - c x) ^ 2 ≤ η → 0 ≤ B → 1 / 2 - B ≤ E d (Last.ind F) →
      |E d (Last.ind F) - 1 / 2| + E d (famB F c (κ₂ / (2 * (r - 1)))) + E d (famD F c) ≤ C * (γ + θ + η + B) ∧
      E d (famA F c κ₂) ≤ C * E d (famB F c (κ₂ / (2 * (r - 1)))) ^ 2 ∧
      defect d (Last.ind F) c ^ 2 ≤ C * (γ + θ + η + B) * √(C * (γ + θ + η + B)) ∧
      layerSq d (fun X => Last.ind F X - half c X) ≤ C * (γ + θ + η + B) := by
  obtain ⟨κ₂, k0, k1, H⟩ := master_uniform hr hp
  obtain ⟨b, rfl⟩ : ∃ b, r = b + 1 := ⟨r - 1, by omega⟩
  have hb : 2 ≤ b := by omega
  have b2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have eb : ((b + 1 : ℕ) : ℝ) - 1 = b := by push_cast; ring
  rw [eb]
  obtain ⟨c0, C₁, c00, c01, C11, H⟩ := H (κ₂ / (2 * b)) (by positivity) (div_le_self k0.le (by linarith))
  obtain ⟨C₂, ε₂, C20, ε20, P⟩ := pair_est hb k0
  obtain ⟨CD, hCD⟩ : ∃ CD : ℝ, CD = 2 + 2 * √(2 * momC 4) := ⟨_, rfl⟩
  have CD1 : 1 ≤ CD := by have := Real.sqrt_nonneg (2 * momC 4); linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 6698 / p₀ ^ 2 * CD + C₂ + 1 := ⟨_, rfl⟩
  have K1 : 1 ≤ K := by have : 0 ≤ 6698 / p₀ ^ 2 * CD + C₂ := by positivity
                        linarith
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = c0 / (64 * C₁ * K ^ 2) := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; positivity
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 32 * C₁ * K / c0 := ⟨_, rfl⟩
  have A1 : 1 ≤ A := by
    rw [hA, le_div_iff₀ c00]; nlinarith [mul_le_mul C11 K1 zero_le_one (by linarith)]
  refine ⟨κ₂, k0, k1, CD * (2 * K * (A + 1)), min (min ε₂ (1 / 2)) (p₀ * T ^ 2 / 40 / (K + 1)), ?_, by positivity, (min_le_left _ _).trans (min_le_right _ _),
    fun {n d h g s q θ} N F c γ η B hs hf hhs hc γ0 hγ hq hζ hη B0 hB => ?_⟩
  · have : 1 ≤ K * (A + 1) := by nlinarith
    nlinarith
  have p1 : p₀ ≤ 1 / 2 := by linarith [N.lo, N.hi]
  have g1 : γ ≤ ε₂ := hγ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have g2 : γ ≤ 1 / 2 := hγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have q1 : q ≤ ε₂ := hq.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e1 : p₀ * T ^ 2 / 40 / (K + 1) ≤ p₀ * T ^ 2 / 40 := div_le_self (by positivity) (by linarith)
  have g3 : γ ≤ p₀ * T ^ 2 / 40 := (hγ.trans (min_le_right _ _)).trans e1
  have z1 : (E d fun X => |Last.ind F X - half c X|) ≤ p₀ * T ^ 2 / 40 := (hζ.trans (min_le_right _ _)).trans e1
  have T2 : p₀ * T ^ 2 / 40 ≤ T ^ 2 / 80 := by nlinarith [sq_nonneg T]
  obtain ⟨d0, dn⟩ := N.d0 hp
  have ind01 : ∀ X, 0 ≤ Last.ind F X ∧ Last.ind F X ≤ 1 := fun X => ⟨Last.ind_nonneg F X, Last.ind_le_one F X⟩
  have hb0 : (0 : ℝ) < b := by linarith
  have m := H N F c γ hs hf hhs hc γ0 (by linarith)
  have pe := P N F c γ hf hhs hc g1 q1
  have ls := layerSq_sub_half d0 dn hp N.lo N.hi hc (by linarith) ind01
  have ds := defect_sq_le dn.le F hc
  rw [← hCD] at ds
  set x := E d (famB F c (κ₂ / (2 * b))) with hx
  set y := E d (famD F c) with hy
  set a := E d (famA F c κ₂) with ha
  set μ := E d (Last.ind F) - 1 / 2 with hμ
  set LS := layerSq d (fun X => Last.ind F X - half c X) with hLS
  have x0 : 0 ≤ x := E_nonneg fun X _ => (famB_mem _ _ _ _).1
  have y0 : 0 ≤ y := E_nonneg fun X _ => (famD_mem _ _ _).1
  have a0 : 0 ≤ a := E_nonneg fun X _ => (famA_mem _ _ _ _).1
  have η0 : 0 ≤ η := (sum_nonneg fun _ _ => sq_nonneg _).trans hη
  have θ0 := N.θ0
  have ke : 0 < κ₂ / (2 * b) := by positivity
  have x1 : x ≤ E d fun X => |Last.ind F X - half c X| := E_mono fun X _ => by
    unfold famB evB
    split
    · rename_i hh
      have : half c X = 1 := if_pos (ke.le.trans hh.2)
      rw [hh.1, this]; norm_num
    · exact abs_nonneg _
  have y1 : y ≤ E d fun X => |Last.ind F X - half c X| := E_mono fun X _ =>
    mul_le_of_le_one_right (abs_nonneg _) (min_le_right _ _)
  have xT : x ≤ T ^ 2 / 80 := x1.trans (z1.trans T2)
  have yT : y ≤ T ^ 2 / 80 := y1.trans (z1.trans T2)
  have T1 : T ≤ 1 := by
    rw [hT, div_le_one (by positivity)]
    have : 1 ≤ C₁ * K ^ 2 := one_le_mul_of_one_le_of_one_le C11 (one_le_pow₀ K1)
    linarith
  have TT : T ^ 2 ≤ T := by nlinarith
  -- the mean
  have μT : |μ| ≤ T := by
    have h1 := E_half d0 dn hc
    have h2 : |E d (Last.ind F) - E d (half c)| ≤ p₀ * T ^ 2 / 40 := by
      rw [← E_sub]; exact (abs_E_le _).trans z1
    have h3 : p₀ / 2 ≤ √((d : ℝ) / n * (1 - d / n)) := Real.le_sqrt_of_sq_le (by nlinarith [N.lo, N.hi])
    have h4 : 10 * γ / √((d : ℝ) / n * (1 - d / n)) ≤ T ^ 2 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg T)]
    have h5 : μ = (E d (Last.ind F) - E d (half c)) + (E d (half c) - 1 / 2) := by rw [hμ]; ring
    rw [h5]; refine (abs_add_le _ _).trans ?_
    linarith [sq_nonneg T]
  have K2 : C₂ ≤ K := by have : 0 ≤ 6698 / p₀ ^ 2 * CD := by positivity
                         linarith
  have K3 : 6698 / p₀ ^ 2 * CD ≤ K := by linarith
  have K4 : 6698 / p₀ ^ 2 ≤ 6698 / p₀ ^ 2 * CD := le_mul_of_one_le_right (by positivity) CD1
  have aK : a ≤ K * x ^ 2 := pe.trans (by gcongr)
  have b1 : E d (famB F c κ₂) ≤ x := E_mono fun X _ => by
    unfold famB evB
    have : κ₂ / (2 * b) ≤ κ₂ := div_le_self k0.le (by linarith)
    split
    · rename_i hh; rw [if_pos ⟨hh.1, this.trans hh.2⟩]
    · split <;> norm_num
  have b0' : 0 ≤ E d (famB F c κ₂) := E_nonneg fun X _ => (famB_mem _ _ _ _).1
  have LSb : LS ≤ K * (pw y + μ ^ 2 + (γ + θ + η)) := by
    refine ls.trans ?_
    have p0 := pw_nonneg y0
    have c1 : 6698 / p₀ ^ 2 * defect d (Last.ind F) c ^ 2 ≤ K * pw y := by
      calc _ ≤ 6698 / p₀ ^ 2 * (CD * pw y) := by gcongr
        _ = 6698 / p₀ ^ 2 * CD * pw y := by ring
        _ ≤ _ := by gcongr
    have c2 : 6698 / p₀ ^ 2 ≤ K := K4.trans K3
    have c3 : 6698 / p₀ ^ 2 * (μ ^ 2 + γ + ∑ x, (dir d (Last.ind F) x - c x) ^ 2) ≤ K * (μ ^ 2 + (γ + θ + η)) := by
      have : 0 ≤ ∑ x, (dir d (Last.ind F) x - c x) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      exact mul_le_mul c2 (by linarith) (by positivity) (by linarith)
    calc _ = 6698 / p₀ ^ 2 * defect d (Last.ind F) c ^ 2 + 6698 / p₀ ^ 2 * (μ ^ 2 + γ + ∑ x, (dir d (Last.ind F) x - c x) ^ 2) := by ring
      _ ≤ K * pw y + K * (μ ^ 2 + (γ + θ + η)) := add_le_add c1 c3
      _ = _ := by ring
  have G0 : 0 ≤ γ + θ + η := by positivity
  have m' : μ + c0 * (x + y) ≤ C₁ * (γ + θ + η + LS + pw (a + E d (famB F c κ₂))) + 2 * a := by
    have : C₁ * (γ + θ + LS + pw (a + E d (famB F c κ₂))) ≤ C₁ * (γ + θ + η + LS + pw (a + E d (famB F c κ₂))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  obtain ⟨f1, f2, f3⟩ := mean_real c00 c01 C11 K1 hT hA x0 y0 a0 b0' b1 B0 G0 xT yT μT (by linarith) m' aK LSb
  exact mean_fin f2 K1 CD1 (by positivity) x0 y0 (by linarith) (by linarith) f1 (by linarith) aK ds LSb

end Locate
