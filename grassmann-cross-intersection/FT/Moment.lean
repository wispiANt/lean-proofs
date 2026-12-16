module

public import FT.Ball
public import FT.SpectrumDefs

@[expose] public section

/-!
# Conditional projection estimate with equality

The shift from `Z` to `W = s+(1-s)Z` gives the unconditional bound
`E W² ≤ s`. This permits a short version of the two-law argument of §§6,9.
If the target product is attained or bettered, the weighted ball inequality
forces the weighted sum of squares to be at least the total weight on the
whole support of the pivot. Equality of the sums then forces equality
pointwise, including where the pivot vanishes.
-/

noncomputable section
open Finset

namespace FT

namespace Moment

variable {α : Type*} {Ω : Type} [Fintype Ω] [Nonempty Ω]
variable {s δ L : ℝ} {p : Ω → ℝ}

private def shift (s δ L : ℝ) (p : Ω → ℝ) : Ω → ℝ :=
  s • 1 - ((1-s) / (δ*L)) • (p - δ • 1)

private lemma shift_moment (hs : 0 < s ∧ s < 1)
    (hδ : 0 < δ) (hL : 0 ≤ L)
    (hp : avg p = δ)
    (hvar : ip (p - δ • 1) (p - δ • 1) ≤ (δ * L)^2 * s / (1-s)) :
    ∑ a, (shift s δ L p a)^2 ≤ (Fintype.card Ω : ℝ) * s := by
  have hcard : 0 < (Fintype.card Ω : ℝ) := by positivity
  have hone : avg (1 : Ω → ℝ) = 1 := by simp [avg, hcard.ne']
  have hcent : ip (p - δ • 1) 1 = 0 := by
    rw [ip_sub_left, ip_smul_left, ip_one_right, ip_one_right, hp, hone]
    ring
  have hcent' : ip 1 (p - δ • 1) = 0 := (ip_comm _ _).trans hcent
  have hv : ((1-s) / (δ*L))^2 * ip (p - δ • 1) (p - δ • 1) ≤ (1-s) * s := by
    rcases hL.eq_or_lt with h | h
    · rw [← h]
      simpa using mul_nonneg (sub_nonneg.mpr hs.2.le) hs.1.le
    have ht := sub_pos.mpr hs.2
    apply (mul_le_mul_of_nonneg_left hvar (sq_nonneg ((1-s)/(δ*L)))).trans
    apply le_of_eq
    field_simp
  have hnorm : ip (shift s δ L p) (shift s δ L p) ≤ s := by
    unfold shift
    rw [ip_sub_left, ip_sub_right, ip_sub_right (_ • (_ - _))]
    simp only [ip_smul_left, ip_smul_right, hcent, hcent']
    simp only [ip_one_left, hone]
    linarith only [hv]
  unfold ip avg at hnorm
  rw [mul_comm]
  simpa only [sq] using (div_le_iff₀ hcard).mp hnorm

omit [Nonempty Ω] in
private lemma shift_factor (hs : 0 < s ∧ s < 1)
    (hδ : 0 < δ) (hL : 0 ≤ L ∧ L < 1)
    (hvar : ip (p - δ • 1) (p - δ • 1) ≤ (δ * L)^2 * s / (1-s)) (a : Ω) :
    p a = δ * (1-L) * (1 - L / ((1-s)*(1-L)) * (shift s δ L p a - 1)) := by
  rcases hL.1.eq_or_lt with h | h
  · rw [← h] at hvar ⊢
    have heq := (ip_self_eq_zero _).mp
      (le_antisymm (by simpa using hvar) (ip_self_nonneg (p - δ • 1)))
    simpa using congrFun (sub_eq_zero.mp heq) a
  have ht := sub_pos.mpr hs.2
  have hL' := sub_pos.mpr hL.2
  simp only [shift, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
  field_simp
  ring

omit [Fintype Ω] [Nonempty Ω] in
private lemma shift_eq (hs : 0 < s ∧ s < 1) (hδ : 0 < δ) (hL : 0 < L) :
    p - δ • 1 = (-(δ*L)/(1-s)) • (shift s δ L p - s • 1) := by
  have ht := sub_pos.mpr hs.2
  ext a
  simp only [shift, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
  field_simp
  ring

omit [Nonempty Ω] in
private lemma force_ball {I : Finset α} {f : Ω → ℝ} {c : α → ℝ} {W : α → Ω → ℝ}
    (hc : ∀ i ∈ I, 0 ≤ c i ∧ c i < 1)
    (hK : ∑ i ∈ I, c i ≤ 2)
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1)
    (hW : ∀ i ∈ I, ∑ a, (W i a)^2 ≤ ∑ a, f a)
    (hprod : ∀ a, 0 < f a → (∏ i ∈ I, (1 - c i * (W i a - 1))) ≤ 1) :
    (∀ a, 0 < f a → (∏ i ∈ I, (1 - c i * (W i a - 1))) = 1) ∧
    (∀ i ∈ I, 0 < c i → (∀ a, f a = 0 ∨ f a = 1) ∧ W i = f) := by
  let K := ∑ i ∈ I, c i
  let R := fun a => ∑ i ∈ I, c i * (W i a)^2
  have hr (a) (ha : 0 < f a) (h : R a ≤ K) :
      (∏ i ∈ I, (1 - c i * (W i a - 1))) = 1 ∧
      (∀ i ∈ I, 0 < c i → W i a = 1) ∧ R a = K := by
    obtain ⟨_, h₁, h₂⟩ := weighted_ball I c (fun i => W i a) hc hK h
    have he := h₂ (hprod a ha)
    refine ⟨le_antisymm (hprod a ha) h₁, he, sum_congr rfl ?_⟩
    intro i hi
    rcases (hc i hi).1.eq_or_lt with h0 | h0
    · simp [← h0]
    · simp [he i hi h0]
  have hge (a) (ha : 0 < f a) : K ≤ R a := by
    rcases le_total K (R a) with h | h
    · exact h
    · exact (hr a ha h).2.2.ge
  have hk : 0 ≤ K := sum_nonneg (fun i hi => (hc i hi).1)
  have hlow (a : Ω) (_ : a ∈ univ) : f a * K ≤ R a := by
    rcases (hf a).1.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
      exact sum_nonneg (fun i hi => mul_nonneg (hc i hi).1 (sq_nonneg _))
    · exact (mul_le_of_le_one_left hk (hf a).2).trans (hge a h0)
  have hhigh : ∑ a, R a ≤ ∑ a, f a * K := by
    unfold R K
    rw [sum_comm, ← sum_mul, mul_comm, sum_mul]
    apply sum_le_sum
    intro i hi
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hW i hi) (hc i hi).1
  have heq (a : Ω) : f a * K = R a :=
    (sum_eq_sum_iff_of_le hlow).mp (le_antisymm (sum_le_sum hlow) hhigh) a (mem_univ _)
  have hupper (a) : R a ≤ K := (heq a).ge.trans (mul_le_of_le_one_left hk (hf a).2)
  refine ⟨fun a ha => (hr a ha (hupper a)).1, ?_⟩
  intro i hi hci
  have hkp : 0 < K := hci.trans_le (single_le_sum (fun j hj => (hc j hj).1) hi)
  have hpoint (a : Ω) : (f a = 0 ∨ f a = 1) ∧ W i a = f a := by
    rcases (hf a).1.eq_or_lt with h0 | h0
    · have hz : R a = 0 := by rw [← heq, ← h0, zero_mul]
      have hwi := (sum_eq_zero_iff_of_nonneg (s := I) (f := fun j => c j * (W j a)^2)
        (fun j hj => mul_nonneg (hc j hj).1 (sq_nonneg _))).mp hz i hi
      exact ⟨Or.inl h0.symm, by simpa [← h0, hci.ne'] using hwi⟩
    · obtain ⟨_, hw, he⟩ := hr a h0 (hupper a)
      have h1 : f a = 1 := mul_right_cancel₀ hkp.ne'
        ((heq a).trans (he.trans (one_mul K).symm))
      exact ⟨Or.inr h1, (hw i hi hci).trans h1.symm⟩
  exact ⟨fun a => (hpoint a).1, funext fun a => (hpoint a).2⟩

end Moment


open Moment in
/-- Projection comparison, including rigidity of the pivot at equality. -/
theorem projection_moment {α : Type*} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (I : Finset α) (f : Ω → ℝ) (p : α → Ω → ℝ) (s : ℝ) (δ L : α → ℝ) (U : ℝ)
    (hs : 0 < s ∧ s < 1) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) (hfs : avg f = s)
    (hδ : ∀ i ∈ I, 0 < δ i) (hL : ∀ i ∈ I, 0 ≤ L i ∧ L i < 1)
    (hc : ∀ i ∈ I, L i / ((1-s)*(1-L i)) < 1)
    (hK : ∑ i ∈ I, L i / ((1-s)*(1-L i)) ≤ 2)
    (hp : ∀ i ∈ I, avg (p i) = δ i)
    (hvar : ∀ i ∈ I, ip (p i - δ i • 1) (p i - δ i • 1) ≤ (δ i * L i)^2 * s / (1-s))
    (hU : ∀ a, 0 < f a → (∏ i ∈ I, p i a) ≤ U) :
    (∏ i ∈ I, δ i * (1-L i)) ≤ U ∧
    (U ≤ (∏ i ∈ I, δ i * (1-L i)) → ∀ i ∈ I, 0 < L i →
     (∀ a, f a = 0 ∨ f a = 1) ∧ p i - δ i • 1 = (-(δ i * L i)/(1-s)) • (f - s • 1)) := by
  let B := ∏ i ∈ I, δ i * (1-L i)
  rcases lt_or_ge B U with h | h
  · exact ⟨h.le, fun h' => False.elim (h.not_ge h')⟩
  have hB : 0 < B := prod_pos fun i hi => mul_pos (hδ i hi) (sub_pos.mpr (hL i hi).2)
  let c := fun i => L i / ((1-s)*(1-L i))
  let W := fun i => shift s (δ i) (L i) (p i)
  have hd (i) (hi : i ∈ I) := mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr (hL i hi).2)
  have hci : ∀ i ∈ I, 0 ≤ c i ∧ c i < 1 := fun i hi =>
    ⟨div_nonneg (hL i hi).1 (hd i hi).le, hc i hi⟩
  have hcard : 0 < (Fintype.card Ω : ℝ) := by positivity
  have hsum : ∑ a, f a = (Fintype.card Ω : ℝ) * s := by rw [mul_comm]; exact (div_eq_iff hcard.ne').mp hfs
  have hw (i) (hi : i ∈ I) : ∑ a, (W i a)^2 ≤ ∑ a, f a := by
    rw [hsum]
    exact shift_moment hs (hδ i hi) (hL i hi).1 (hp i hi) (hvar i hi)
  have hprod (a) (ha : 0 < f a) : B * (∏ i ∈ I, (1 - c i * (W i a - 1))) ≤ U := by
    unfold B
    rw [← prod_mul_distrib]
    apply le_trans _ (hU a ha)
    exact le_of_eq (prod_congr rfl fun i hi =>
      (shift_factor hs (hδ i hi) (hL i hi) (hvar i hi) a).symm)
  have hprod' (a) (ha : 0 < f a) : (∏ i ∈ I, (1 - c i * (W i a - 1))) ≤ 1 := by
    apply (mul_le_mul_iff_right₀ hB).mp
    rw [mul_one]
    exact (hprod a ha).trans h
  obtain ⟨h₁, h₂⟩ := force_ball hci hK hf hw hprod'
  constructor
  · obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero
      (hsum.symm ▸ (mul_pos hcard hs.1).ne' : ∑ a, f a ≠ 0)
    have hpos := lt_of_le_of_ne (hf a).1 ha.symm
    simpa only [h₁ a hpos, mul_one] using hprod a hpos
  · intro _ i hi hLi
    obtain ⟨hb, he⟩ := h₂ i hi (div_pos hLi (hd i hi))
    refine ⟨hb, ?_⟩
    rw [← he]
    exact shift_eq hs (hδ i hi) hLi

end FT
