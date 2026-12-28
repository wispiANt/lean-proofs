module

public import FixedProof.Locate.Round

@[expose] public section

/-!
# Lemma 53 (c)

The entries of the direction are at most `C t θ`, and there is a near direction with entries at most `C θ`.
-/

open Finset LastTools
open scoped BigOperators

namespace Locate

/-- the integer `Q = ⌊τ^{-1/4}⌋` -/
lemma exists_quart {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) : ∃ Q : ℕ, (Q : ℝ) ^ 4 * τ ≤ 1 ∧ 1 ≤ 16 * (Q : ℝ) ^ 4 * τ := by
  obtain ⟨y, hy⟩ : ∃ y, y = √√(1 / τ) := ⟨_, rfl⟩
  have y4 : y ^ 4 = 1 / τ := by
    rw [hy, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  have y0 : 0 ≤ y := by rw [hy]; exact Real.sqrt_nonneg _
  have y1 : 1 ≤ y := by
    rw [hy]; refine Real.one_le_sqrt.2 (Real.one_le_sqrt.2 ?_); rw [le_div_iff₀ h0]; linarith
  refine ⟨⌊y⌋₊, ?_, ?_⟩
  · have := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le y0) 4
    rw [y4, le_div_iff₀ h0] at this; exact this
  · have h2 := Nat.lt_floor_add_one y
    have h3 : (1 : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using y1)
    have h4 : y ≤ 2 * ⌊y⌋₊ := by linarith
    have := pow_le_pow_left₀ y0 h4 4
    rw [y4, div_le_iff₀ h0] at this
    refine this.trans_eq ?_; ring

/-- numbers for `small_entries` -/
lemma small_real {C A R τ θ t s Q ϑ G : ℝ} (hC : 1 ≤ C) (hA : 0 ≤ A) (hR : 1 ≤ R) (τ0 : 0 < τ) (θ0 : 0 ≤ θ) (t1 : 1 ≤ t) (sC : C ≤ s) (sQ : s ≤ Q)
    (hQ : 6 * C ≤ Q) (q4 : Q ^ 4 * τ ≤ 1) (q4' : 1 ≤ 16 * Q ^ 4 * τ) (hG : G = s ^ 2 * Q * τ ^ 2)
    (st : s ≤ t) (hs : t ≤ Q → t ≤ R * s) (hbig : 16 * (2 * C * (3 + 2 * A)) ^ 7 ≤ t) (hθ : t ^ 32 * θ ≤ 1)
    (h1 : ϑ ≤ τ ^ 2 + θ + C / s * (G + θ + A * (t * θ))) (h2 : τ ≤ C * (ϑ + G + θ + A * (t * θ))) :
    τ ≤ 2 * C * (3 + 2 * A) * (t * θ) ∧ G ≤ θ ∧ ϑ ≤ (2 + C * R * (2 + A)) * θ := by
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * C * (3 + 2 * A) := ⟨_, rfl⟩
  have K1 : 1 ≤ K := by rw [hK]; nlinarith
  rw [← hK] at hbig ⊢
  have s0 : 0 < s := by linarith
  have Q0 : 0 < Q := by linarith
  have Q1 : 1 ≤ Q := by linarith
  have tθ : θ ≤ t * θ := le_mul_of_one_le_left θ0 t1
  have tθ0 : 0 ≤ t * θ := θ0.trans tθ
  have G0 : 0 ≤ G := by rw [hG]; positivity
  have τQ : τ * Q ≤ 1 := by
    refine le_trans ?_ q4; rw [mul_comm]; gcongr; exact le_self_pow₀ Q1 (by norm_num)
  have G1 : G * Q ≤ τ := by
    calc G * Q = s ^ 2 * Q * τ ^ 2 * Q := by rw [hG]
      _ ≤ Q ^ 2 * Q * τ ^ 2 * Q := by gcongr
      _ = Q ^ 4 * τ * τ := by ring
      _ ≤ 1 * τ := by gcongr
      _ = τ := one_mul τ
  have cs : C / s ≤ 1 := (div_le_one s0).2 sC
  have X0 : 0 ≤ G + θ + A * (t * θ) := by positivity
  have h3 : ϑ ≤ τ ^ 2 + θ + (G + θ + A * (t * θ)) := by
    have : C / s * (G + θ + A * (t * θ)) ≤ 1 * (G + θ + A * (t * θ)) := by gcongr
    linarith
  have τ2 : C * τ ^ 2 ≤ τ / 6 := by
    have : 6 * C * τ ^ 2 ≤ Q * τ ^ 2 := by gcongr
    nlinarith
  have CG : C * G ≤ τ / 6 := by
    have : 6 * C * G ≤ Q * G := by gcongr
    linarith
  have a1 : τ ≤ K * (t * θ) := by
    have h4 : τ ≤ C * (τ ^ 2 + 2 * G + 3 * θ + 2 * (A * (t * θ))) :=
      h2.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have h5 : C * (3 * θ + 2 * (A * (t * θ))) ≤ C * ((3 + 2 * A) * (t * θ)) := by gcongr; nlinarith
    have e1 : K * (t * θ) = 2 * (C * ((3 + 2 * A) * (t * θ))) := by rw [hK]; ring
    rw [e1]
    have e2 : C * (τ ^ 2 + 2 * G + 3 * θ + 2 * (A * (t * θ))) = C * τ ^ 2 + 2 * (C * G) + C * (3 * θ + 2 * (A * (t * θ))) := by ring
    linarith
  have t0 : 0 < t := by linarith
  have K7 : K ^ 7 ≤ t := by have : 0 ≤ K ^ 7 := by positivity
                            linarith
  have K16 : 16 * K ≤ t := by have : K ≤ K ^ 7 := le_self_pow₀ K1 (by norm_num)
                              linarith
  have pw32 : ∀ k : ℕ, k ≤ 32 → t ^ k * θ ≤ 1 := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ t1 hk) θ0) hθ
  -- `Q ≥ t`
  have tQ : t ≤ Q := by
    by_contra hc; push Not at hc
    have h4 : 16 * Q ^ 4 * τ < 16 * t ^ 4 * (K * (t * θ)) := by
      have : Q ^ 4 < t ^ 4 := pow_lt_pow_left₀ hc Q0.le (by norm_num)
      calc 16 * Q ^ 4 * τ < 16 * t ^ 4 * τ := by gcongr
        _ ≤ _ := by gcongr
    have h5 : 16 * t ^ 4 * (K * (t * θ)) = 16 * K * (t ^ 5 * θ) := by ring
    have h6 : 16 * K * (t ^ 5 * θ) ≤ t * (t ^ 5 * θ) := by gcongr
    have h7 : t * (t ^ 5 * θ) = t ^ 6 * θ := by ring
    linarith [pw32 6 (by norm_num)]
  have tR := hs tQ
  have a2 : G ≤ θ := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) θ0 ?_
    calc G ^ 4 = s ^ 8 * (Q ^ 4 * τ) * τ ^ 7 := by rw [hG]; ring
      _ ≤ t ^ 8 * 1 * (K * (t * θ)) ^ 7 := by gcongr
      _ = K ^ 7 * (t ^ 15 * θ ^ 7) := by ring
      _ ≤ t * (t ^ 15 * θ ^ 7) := by gcongr
      _ = t ^ 16 * θ * θ ^ 6 := by ring
      _ ≤ 1 * θ ^ 6 := by gcongr; exact pw32 16 (by norm_num)
      _ ≤ θ ^ 4 := by
        rw [one_mul]
        exact pow_le_pow_of_le_one θ0 (by simpa using pw32 0 (by norm_num)) (by norm_num)
  refine ⟨a1, a2, h1.trans ?_⟩
  have b1 : τ ^ 2 ≤ θ := by
    calc τ ^ 2 ≤ (K * (t * θ)) ^ 2 := by gcongr
      _ = K ^ 2 * t ^ 2 * θ * θ := by ring
      _ ≤ 1 * θ := by
        gcongr
        have : K ^ 2 ≤ t := (pow_le_pow_right₀ K1 (by norm_num)).trans K7
        calc K ^ 2 * t ^ 2 * θ ≤ t * t ^ 2 * θ := by gcongr
          _ = t ^ 3 * θ := by ring
          _ ≤ 1 := pw32 3 (by norm_num)
      _ = θ := one_mul θ
  have b2 : C / s * (G + θ + A * (t * θ)) ≤ C * R * (2 + A) * θ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ s0]
    have h4 : G + θ + A * (t * θ) ≤ (2 + A) * (t * θ) := by nlinarith
    calc C * (G + θ + A * (t * θ)) ≤ C * ((2 + A) * (R * s * θ)) := by gcongr; exact h4.trans (by gcongr)
      _ = _ := by ring
  linarith

set_option maxHeartbeats 1000000 in
theorem small_entries {r : ℕ} (hr : 3 ≤ r) {p₀ : ℝ} (hp : 0 < p₀) {A : ℝ} (hA : 0 ≤ A) : ∃ C ε T₀ : ℝ, 1 ≤ C ∧ 0 < ε ∧
    ∀ {n d t u t' : ℕ} {q θ : ℝ} (_ : Reg r n d t u p₀ q θ) (F : Finset (Finset (Fin n))) (c₀ : Fin n → ℝ) (γ₀ : ℝ),
      T₀ ≤ t → (t : ℝ) ^ 32 * θ ≤ 1 → 1 ≤ n * θ ^ 2 → q ≤ ε →
      Last.Shifted F → Last.Feasible r t' F → t' ≤ t → 3 * t ≤ 4 * t' →
      Dir c₀ γ₀ → 0 ≤ γ₀ → γ₀ ≤ ε → (E d fun X => |Last.ind F X - half c₀ X|) ≤ ε → 1 / 2 - A * (t * θ) ≤ E d (Last.ind F) →
      (∀ (s : ℕ) (G : Finset (Finset (Fin n))), t ≤ 2 * s → Last.Shifted G → Last.Feasible r s G → E d (Last.ind G) ≤ 1 / 2 + ε) →
      ∃ (τ : ℝ) (c : Fin n → ℝ), Dir (dir d (Last.ind F)) τ ∧ τ ≤ C * (t * θ) ∧ Dir c (C * θ) ∧ ∑ x, (c x - dir d (Last.ind F) x) ^ 2 ≤ C * θ := by
  obtain ⟨C, ε₁, Q₀, C1, ε10, Q02, RD⟩ := round hr hp
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  -- entries small enough for `Q ≥ max(Q₀, 6 C)`
  obtain ⟨Q₁, hQ₁⟩ := exists_nat_ge (max (Q₀ : ℝ) (6 * C))
  have Q1p : (1 : ℝ) ≤ Q₁ := by have := (le_max_right _ _).trans hQ₁
                                linarith
  obtain ⟨δ, δ0, NR⟩ := near_dir hp (ε := 1 / (16 * (Q₁ : ℝ) ^ 4)) (by positivity)
  obtain ⟨K, hK⟩ : ∃ K, K = 16 * (2 * C * (3 + 2 * A)) ^ 7 := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨2 * C * (3 + 2 * A) + 4 * (2 + C * (8 * r) * (2 + A)), min (min ε₁ δ) (ε₁ / 2), max (K + 8 * r * (C + 1)) (4 * A / ε₁), by nlinarith [mul_nonneg (by linarith : 0 ≤ C) hA, mul_nonneg (mul_nonneg (by linarith : 0 ≤ C) (by linarith : (0 : ℝ) ≤ r)) hA],
    by positivity, fun {n d t u t' q θ} R F c₀ γ₀ hT hθ hnθ hq hs hf ht ht' hc₀ g0 hg hζ hB h16 => ?_⟩
  have T1 := (le_max_left _ _).trans hT
  have T2 := (le_max_right _ _).trans hT
  have t1 : (1 : ℝ) ≤ t := by nlinarith
  have θ0 := R.θ0
  obtain ⟨d0, dn⟩ := (R.num (s := t') ht).d0 hp
  have e1 : ∀ {x : ℝ}, x ≤ min (min ε₁ δ) (ε₁ / 2) → x ≤ ε₁ := fun h => h.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : ∀ {x : ℝ}, x ≤ min (min ε₁ δ) (ε₁ / 2) → x ≤ δ := fun h => h.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨-, hD, -⟩ := NR d0 dn R.lo R.hi F c₀ γ₀ hs hc₀ g0 (e2 hg) (e2 hζ)
  -- the maximum of the entries
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨x, -, hx⟩ := exists_max_image univ (fun x => |dir d (Last.ind F) x|) univ_nonempty
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = |dir d (Last.ind F) x| := ⟨_, rfl⟩
  have ha : Dir (dir d (Last.ind F)) τ := ⟨hD.mono, hD.sum, hD.norm, fun y => hτ ▸ hx y (mem_univ y)⟩
  have τs : τ ≤ 1 / (16 * (Q₁ : ℝ) ^ 4) := hτ ▸ hD.le x
  have τ0 : 0 < τ := by
    refine lt_of_le_of_ne (hτ ▸ abs_nonneg _) fun h => ?_
    have := ha.norm
    rw [sum_eq_zero fun y _ => by have := ha.le y; rw [← h] at this; rw [abs_nonpos_iff.1 this]; ring] at this
    norm_num at this
  have τ1 : τ ≤ 1 := τs.trans (by rw [div_le_one (by positivity)]; nlinarith [one_le_pow₀ (n := 4) Q1p])
  obtain ⟨Q, q4, q4'⟩ := exists_quart τ0 τ1
  have QQ : (Q₁ : ℝ) ≤ Q := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (Nat.cast_nonneg _) ?_
    have h1 : 16 * (Q₁ : ℝ) ^ 4 * τ ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at τs; linarith
    have h2 : 16 * τ * (Q₁ : ℝ) ^ 4 ≤ 16 * τ * (Q : ℝ) ^ 4 := by linarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  have Q6 : 6 * C ≤ Q := (le_max_right _ _).trans (hQ₁.trans QQ)
  have QQ0 : Q₀ ≤ Q := by exact_mod_cast (le_max_left _ _).trans (hQ₁.trans QQ)
  -- the number of steps
  obtain ⟨s, hsd⟩ : ∃ s, s = min (t / (4 * r)) Q := ⟨_, rfl⟩
  have r0 : (0 : ℝ) < r := by linarith
  have dv : (t : ℝ) ≤ 8 * r * ((t / (4 * r) : ℕ) : ℝ) ∧ C ≤ ((t / (4 * r) : ℕ) : ℝ) := by
    have h1 := Nat.div_add_mod t (4 * r)
    have h2 := Nat.mod_lt t (by omega : 4 * r > 0)
    have h3 : (t : ℝ) < 4 * r * ((t / (4 * r) : ℕ) : ℝ) + 4 * r := by exact_mod_cast (by omega : t < 4 * r * (t / (4 * r)) + 4 * r)
    have h4 : 8 * r * (C + 1) ≤ (t : ℝ) := by linarith
    have h5 : 4 * r * (2 * C + 1) < 4 * r * ((t / (4 * r) : ℕ) : ℝ) := by nlinarith
    have h6 := lt_of_mul_lt_mul_left h5 (by positivity)
    constructor <;> nlinarith
  have sC : C ≤ (s : ℝ) := by
    rw [hsd]; push_cast; exact le_min dv.2 (by linarith)
  have s1 : 1 ≤ s := by exact_mod_cast C1.trans sC
  have sQ : s ≤ Q := hsd ▸ min_le_right _ _
  have srt : 4 * (r * s) ≤ t := by
    have h1 : s ≤ t / (4 * r) := hsd ▸ min_le_left _ _
    have h2 := Nat.mul_le_mul_left (4 * r) h1
    have h3 := Nat.mul_div_le t (4 * r)
    calc 4 * (r * s) = 4 * r * s := by ring
      _ ≤ t := h2.trans h3
  have t1' : 1 ≤ t := by exact_mod_cast t1
  have B0 : 0 ≤ A * (t * θ) := by positivity
  have hBε : A * (t * θ) ≤ ε₁ / 2 := by
    have h1 : 4 * A ≤ t * ε₁ := by rwa [div_le_iff₀ ε10] at T2
    have h2 : (t : ℝ) ^ 2 * θ ≤ 1 := le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ t1 (by norm_num)) θ0) hθ
    calc A * (t * θ) ≤ t * ε₁ / 4 * (t * θ) := by gcongr; linarith
      _ = ε₁ / 4 * (t ^ 2 * θ) := by ring
      _ ≤ ε₁ / 4 * 1 := by gcongr
      _ ≤ _ := by linarith
  have h16' := h16 (t' - r * s) (nbi F s) (by omega) (nbi_shifted hs s) (nbi_feasible hf s)
  obtain ⟨ϑ, c, ϑ0, hc, hca, u1, u2⟩ := RD R F c₀ γ₀ τ (A * (t * θ)) hs hf ht (by omega) s1 sQ QQ0 sC (e1 hq) hnθ hc₀ g0 (e1 hg) (e1 hζ) ha q4 q4' B0 hB (by
    have := min_le_right (min ε₁ δ) (ε₁ / 2)
    linarith)
  have u2 := u2 x
  rw [← hτ] at u2
  have st : (s : ℝ) ≤ t := by
    have : s ≤ t := by nlinarith
    exact_mod_cast this
  obtain ⟨v1, v2, v3⟩ := small_real (R := 8 * r) C1 hA (by linarith) τ0 θ0 t1 sC (by exact_mod_cast sQ) Q6 q4 q4' rfl st (fun htQ => by
    have h1 : t / (4 * r) ≤ Q := (Nat.div_le_self _ _).trans (by exact_mod_cast htQ)
    rw [hsd, min_eq_left h1]; exact dv.1) (by rw [← hK]; have : 0 ≤ 8 * r * (C + 1) := by positivity
                                              linarith) hθ u1 u2
  have w1 : 0 ≤ C * (8 * r) * (2 + A) := by positivity
  have w2 : 0 ≤ 2 * C * (3 + 2 * A) := by positivity
  have tθ0 : 0 ≤ (t : ℝ) * θ := by positivity
  refine ⟨τ, c, ha, v1.trans (by gcongr; linarith), ⟨hc.mono, hc.sum, hc.norm, fun y => (hc.le y).trans ?_⟩, hca.trans ?_⟩
  · have : 0 ≤ 2 * C * (3 + 2 * A) * θ := by positivity
    nlinarith
  · have h1 : 2 * θ ≤ (2 * C * (3 + 2 * A) + 4 * (2 + C * (8 * r) * (2 + A))) * θ := by gcongr; linarith
    linarith

end Locate
