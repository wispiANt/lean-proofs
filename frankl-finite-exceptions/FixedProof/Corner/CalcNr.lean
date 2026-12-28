module

public import FixedProof.Corner.CalcDir

@[expose] public section

/-! `Nr e X a s`: `X = a + O(e s)` and `a = O(s)`, uniformly over all configurations. And the kernel
`kap x = F'(z + x) / W z` with its derivatives. -/
open Finset Asymptotics Filter
namespace Corner

section
variable {α : Type*}
def Nr (e : α → ℝ) (X a s : α → ℝ) : Prop := (fun i => X i - a i) =O[⊤] (fun i => e i * s i) ∧ a =O[⊤] s

theorem bO {f g : α → ℝ} (K : ℝ) (h : ∀ i, |f i| ≤ K * |g i|) : f =O[⊤] g :=
  IsBigO.of_bound K (Eventually.of_forall fun i => by simpa [Real.norm_eq_abs] using h i)

theorem bO' {f g : α → ℝ} (h : f =O[⊤] g) : ∃ K : ℝ, 0 < K ∧ ∀ i, |f i| ≤ K * |g i| := by
  obtain ⟨K, hK, H⟩ := h.exists_pos
  rw [Asymptotics.isBigOWith_iff, eventually_top] at H
  exact ⟨K, hK, fun i => by simpa [Real.norm_eq_abs] using H i⟩

variable {e X Y a b s s' : α → ℝ}
theorem Nr.big (he : e =O[⊤] fun _ => (1:ℝ)) (h : Nr e X a s) : X =O[⊤] s := by
  have h1 : (fun i => e i * s i) =O[⊤] s := by simpa using he.mul (isBigO_refl s ⊤)
  simpa using (h.1.trans h1).add h.2

theorem Nr.mul (he : e =O[⊤] fun _ => (1:ℝ)) (h : Nr e X a s) (k : Nr e Y b s') :
    Nr e (fun i => X i * Y i) (fun i => a i * b i) (fun i => s i * s' i) := by
  refine ⟨?_, h.2.mul k.2⟩
  have h1 := (h.1.mul (k.big he)).congr_right (g₂ := fun i => e i * (s i * s' i)) fun i => by ring
  have h2 := (h.2.mul k.1).congr_right (g₂ := fun i => e i * (s i * s' i)) fun i => by ring
  exact (h1.add h2).congr_left fun i => by ring

theorem Nr.add (h : Nr e X a s) (k : Nr e Y b s) : Nr e (fun i => X i + Y i) (fun i => a i + b i) s :=
  ⟨(h.1.add k.1).congr_left fun i => by ring, h.2.add k.2⟩

theorem Nr.sub (h : Nr e X a s) (k : Nr e Y b s) : Nr e (fun i => X i - Y i) (fun i => a i - b i) s :=
  ⟨(h.1.sub k.1).congr_left fun i => by ring, h.2.sub k.2⟩

theorem Nr.congr (h : Nr e X a s) {X' a' t : α → ℝ} (h1 : ∀ i, X i = X' i) (h2 : ∀ i, a i = a' i) (h3 : ∀ i, s i = t i) :
    Nr e X' a' t := by
  obtain rfl : X = X' := funext h1
  obtain rfl : a = a' := funext h2
  obtain rfl : s = t := funext h3
  exact h

theorem Nr.refl (h : a =O[⊤] s) : Nr e a a s := ⟨bO 0 fun i => by simp, h⟩

/-- replace the main term -/
theorem Nr.main (h : Nr e X a s) {a' : α → ℝ} (h1 : (fun i => a i - a' i) =O[⊤] fun i => e i * s i)
    (he : e =O[⊤] fun _ => (1:ℝ)) : Nr e X a' s := by
  refine ⟨(h.1.add h1).congr_left fun i => by ring, ?_⟩
  have h2 : (fun i => e i * s i) =O[⊤] s := by simpa using he.mul (isBigO_refl s ⊤)
  exact (h.2.sub (h1.trans h2)).congr_left fun i => by ring

theorem Nr.inv (he : e =O[⊤] fun _ => (1:ℝ)) (h : Nr e X a s) {c : ℝ} (hc : 0 < c) (hX : ∀ i, c * |s i| ≤ |X i|)
    (ha : ∀ i, c * |s i| ≤ |a i|) (hs : ∀ i, s i ≠ 0) : Nr e (fun i => (X i)⁻¹) (fun i => (a i)⁻¹) (fun i => (s i)⁻¹) := by
  have key : ∀ {Z : α → ℝ}, (∀ i, c * |s i| ≤ |Z i|) → (∀ i, Z i ≠ 0) ∧ (fun i => (Z i)⁻¹) =O[⊤] fun i => (s i)⁻¹ := by
    intro Z hZ
    have h0 : ∀ i, 0 < c * |s i| := fun i => mul_pos hc (abs_pos.2 (hs i))
    refine ⟨fun i => abs_pos.1 ((h0 i).trans_le (hZ i)), bO c⁻¹ fun i => ?_⟩
    rw [abs_inv, abs_inv, ← mul_inv]
    exact inv_anti₀ (h0 i) (hZ i)
  obtain ⟨x0, x1⟩ := key hX
  obtain ⟨a0, a1⟩ := key ha
  refine ⟨?_, a1⟩
  have h1 := (h.1.mul (x1.mul a1)).neg_left
  refine (h1.congr_left fun i => ?_).congr_right fun i => ?_
  · have := x0 i; have := a0 i; field_simp; ring
  · have := hs i; field_simp
end

/-- a point of an admissible weight -/
structure Cf (C : ℝ) where
  (h w e : ℝ) (t : ℕ) (A B : ℝ) (W Φ Φ1 Φ2 Φ3 : ℝ → ℝ) (z : ℝ)
  S : Sys C h w t A B W Φ Φ1 Φ2 Φ3
  small : 4 * C * h ≤ 1
  e1 : e ≤ 1
  ee : er h w ≤ e
  z0 : z ∈ Set.Ioo (A + t + 1) B
  z1 : z + 1 ∈ Set.Ioo (A + t + 1) B

theorem pf_first (C : ℝ) (hC : 1 ≤ C) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (h w : ℝ) (t : ℕ) (A B : ℝ) (W Φ Φ1 Φ2 Φ3 : ℝ → ℝ),
    Sys C h w t A B W Φ Φ1 Φ2 Φ3 → 4 * C * h ≤ 1 → ∀ z ∈ Set.Ioo (A + t + 1) B,
    |pf t W Φ z - (1 + Φ z / 2)| ≤ K * h ^ 2 := by
  obtain ⟨K, hK, HE⟩ := Sys.E_bounds C hC
  obtain ⟨M, hM, HM⟩ := moments C hC
  have hC0 : 0 < C := by linarith
  have hKM : 0 < M * K := by positivity
  refine ⟨2 * (M * K) + C ^ 2 + 2, by nlinarith [sq_nonneg C], fun h w t A B W Φ Φ1 Φ2 Φ3 S hCh z hz => ?_⟩
  have hh := S.h0; have hw := S.w0; have hh1 := S.h1; have hw1 := S.w1
  have hhw : 1 / w ≤ h ^ 2 := by rw [div_le_iff₀ hw]; linarith [S.wh]
  have z0 := S.mem_z hz
  have hE : ∀ l ≤ t, |E0 W Φ (z - l)| ≤ K * (h ^ 4 + h / w) := fun l hl =>
    (HE h w t A B W Φ Φ1 Φ2 Φ3 S hCh (z - l) (S.mem_l hz (by omega)) (by
      have := S.mem_l hz (by omega : l + 1 ≤ t + 1); push_cast at this; rwa [← sub_sub] at this)).1
  have s := HM h w t A B W Φ Φ1 Φ2 Φ3 S z hz (fun l => E0 W Φ (z - l)) (K * (h ^ 4 + h / w)) 0 0 (by positivity) le_rfl le_rfl
    (fun l hl => by simpa using hE l hl)
  have T0 := S.om_tail hz
  have T1 := S.om_pos hz (le_refl (t + 1))
  have iw : w⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw1
  have iw0 : 0 < w⁻¹ := by positivity
  have T3 : om W z (t + 1) ≤ 1 / w := T0.trans (by
    rw [one_div]; exact pow_le_of_le_one iw0.le iw (by norm_num))
  have y0 := S.mem_l hz (le_refl (t + 1))
  have Py : |Φ (z - (t + 1 : ℕ))| ≤ 1 / 4 := by
    rw [abs_of_nonneg ((div_nonneg hh.le hC0.le).trans (S.lo _ y0))]; linarith [S.hi _ y0]
  have Pz : |Φ z| ≤ C * h := by
    rw [abs_of_nonneg ((div_nonneg hh.le hC0.le).trans (S.lo z z0))]; linarith [S.hi z z0]
  have Q0 : |P0 Φ (z - (t + 1 : ℕ))| ≤ 2 := by
    rw [P0, abs_le]; have := abs_le.1 Py; constructor <;> nlinarith
  have tl : |om W z (t + 1) * P0 Φ (z - (t + 1 : ℕ))| ≤ h ^ 2 * 2 := by
    rw [abs_mul, abs_of_pos T1]; exact mul_le_mul (T3.trans hhw) Q0 (abs_nonneg _) (by positivity)
  rw [S.pf_eq hz, P0]
  have e : 1 + Φ z / 2 + Φ z ^ 2 / 12 - ∑ l ∈ range (t + 1), om W z l * E0 W Φ (z - l)
      - om W z (t + 1) * P0 Φ (z - (t + 1 : ℕ)) - (1 + Φ z / 2) = Φ z ^ 2 / 12
      - ∑ l ∈ range (t + 1), om W z l * E0 W Φ (z - l) - om W z (t + 1) * P0 Φ (z - (t + 1 : ℕ)) := by ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  have a1 : |Φ z ^ 2 / 12| ≤ C ^ 2 * h ^ 2 := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 12)]
    have : |Φ z| ^ 2 ≤ (C * h) ^ 2 := by gcongr
    have : 0 ≤ |Φ z| ^ 2 := by positivity
    rw [mul_pow] at *; linarith
  have a2 : K * (h ^ 4 + h / w) / h + 0 / h ^ 2 + 0 / h ^ 3 ≤ 2 * K * h ^ 2 := by
    have : K * (h ^ 4 + h / w) / h + 0 / h ^ 2 + 0 / h ^ 3 = K * (h ^ 3 + 1 / w) := by field_simp; ring
    rw [this]
    have h3 : h ^ 3 ≤ h ^ 2 := pow_le_pow_of_le_one hh.le hh1 (by norm_num)
    nlinarith
  have a4 := mul_le_mul_of_nonneg_left a2 (by linarith : 0 ≤ M)
  linarith

end Corner
