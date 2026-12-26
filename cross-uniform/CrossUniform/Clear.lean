module

public import CrossUniform.Counts
public import CrossUniform.Product

@[expose] public section

namespace CrossUniform
open Numeric

theorem normalized {w R a : ℝ} {c b : ℕ → ℝ} {H : ℤ → ℝ}
    (hr : 0 < R) (hi : R*w = 1) (ha : 0 < a) (hle : a ≤ H 0)
    (h : Tails w c b (fun j => H (-j)) (fun j => H j))
    (sur : Survival w c b (fun j => H (-j))) :
    let σ := (1-w)*(H 0)^2+(1-(1-w)*H 0)*a
    0 < σ ∧ ∀ i : ℤ, σ*(H i-a) ≤ R^i*(H 0)^2 - a*(R^i*H (-i)) ∧
      (σ*(H i-a) = R^i*(H 0)^2 - a*(R^i*H (-i)) → a = H 0 ∧ -1 ≤ i ∧ i ≤ 1) := by
  have hk : 0 < 1-(1-w)*H 0 := by simpa using h.kappa.1
  intro σ
  refine ⟨add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h.wl.le)
    (sq_nonneg _)) (mul_pos hk ha), ?_⟩
  intro i
  rcases le_total i 0 with hn|hp
  · obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = -(j:ℤ) := ⟨(-i).toNat,by omega⟩
    have he : R^(-(j:ℤ)) = w^j := by
      rw [zpow_neg,zpow_natCast,← inv_pow,show R⁻¹ = w from inv_eq_of_mul_eq_one_right hi]
    have hg := h.negative sur ha j
    simp only [Tails.negCost,Nat.cast_zero,neg_zero] at hg
    rw [he,neg_neg]
    constructor
    · unfold σ
      linarith only [hg.1]
    · intro eq
      unfold σ at eq
      obtain ⟨ea,hj⟩ := hg.2 (by linarith only [eq])
      exact ⟨ea,by omega,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = (j:ℤ) := ⟨i.toNat,by omega⟩
  rw [zpow_natCast]
  have hg := h.positive sur ha (by simpa using hle) j
  simp only [Tails.posCost,Nat.cast_zero,neg_zero] at hg
  have he : R^j*w^j = 1 := by rw [← mul_pow,hi,one_pow]
  have eg : R^j*((H 0)^2-a*H (-j)-w^j*σ*(H j-a)) =
      R^j*(H 0)^2-a*(R^j*H (-j))-σ*(H j-a) := by
    linarith only [congrArg (fun z : ℝ => z*σ*(H j-a)) he]
  constructor
  · apply sub_nonneg.mp
    rw [← eg]
    exact mul_nonneg (pow_pos hr j).le hg.1
  · intro eq
    rw [eq,sub_self] at eg
    obtain ⟨ea,hj⟩ := hg.2 ((mul_eq_zero.mp eg).resolve_left (pow_pos hr j).ne')
    exact ⟨ea,by omega,by omega⟩

/-- Undo the normalization by the central mass. The slope is rational, and
the slack scales by the strictly positive square of that mass. -/
theorem local_of_tails {w : ℝ} {R D : ℚ} {H : ℤ → ℚ} {c b : ℕ → ℝ}
    (hd : 0 < (D:ℝ)) (hr : 0 < (R:ℝ)) (hi : (R:ℝ)*w = 1)
    (h : Tails w c b (fun j => (H (-j):ℝ)/D) (fun j => (H j:ℝ)/D))
    (sur : Survival w c b (fun j => (H (-j):ℝ)/D)) : LocalCost H R (H 0) := by
  intro a ha hle
  let σ := (1-R⁻¹)*(H 0)^2/D + (1-(1-R⁻¹)*(H 0/D))*a
  let S := (1-w)*((H 0:ℝ)/D)^2+(1-(1-w)*((H 0:ℝ)/D))*((a:ℝ)/D)
  obtain ⟨hp,hall⟩ := normalized (H := fun i => (H i:ℝ)/D) hr hi
    (div_pos (show 0 < (a:ℝ) by exact_mod_cast ha) hd)
    (div_le_div_of_nonneg_right (by exact_mod_cast hle) hd.le) h sur
  have hs : (σ:ℝ) = S*D := by
    unfold σ S
    push_cast
    rw [show (R:ℝ)⁻¹ = w from inv_eq_of_mul_eq_one_right hi]
    field_simp
  refine ⟨σ,?_,?_⟩
  · have e : 0 < (σ:ℝ) := hs.symm ▸ mul_pos hp hd
    exact_mod_cast e
  intro i
  let G := R^i*H 0^2 - a*(R^i*H (-i))-σ*(H i-a)
  have eg : (G:ℝ) = ((R:ℝ)^i*((H 0:ℝ)/D)^2 -
      ((a:ℝ)/D)*((R:ℝ)^i*((H (-i):ℝ)/D)) - S*((H i:ℝ)/D-(a:ℝ)/D))*(D:ℝ)^2 := by
    unfold G
    push_cast
    rw [hs]
    field_simp
  constructor
  · apply sub_nonneg.mp
    change 0 ≤ G
    have e : 0 ≤ (G:ℝ) := by
      rw [eg]
      exact mul_nonneg (sub_nonneg.mpr (hall i).1) (sq_nonneg _)
    exact_mod_cast e
  · intro eq
    have e : G = 0 := sub_eq_zero.mpr eq.symm
    rw [e,Rat.cast_zero] at eg
    have ez := (mul_eq_zero.mp eg.symm).resolve_right (sq_pos_of_pos hd).ne'
    obtain ⟨ea,hj⟩ := (hall i).2 (sub_eq_zero.mp ez).symm
    have ea' : (a:ℝ) = (H 0:ℝ) := (div_left_inj₀ hd.ne').mp ea
    exact ⟨by exact_mod_cast ea',hj⟩

end CrossUniform
