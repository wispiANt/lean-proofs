module
public import Spectrum.Interface
public import Mathlib.GroupTheory.IndexNormal

@[expose] public section
namespace Spectrum
open CyclicProbability

variable {G : Type} [Group G] [Fintype G]

private theorem affine (A : Subgroup G) [A.Normal] [IsCyclic A] (g : G)
    (d : ℕ) (hd : d = orderOf (QuotientGroup.mk' A g)) :
    ∃ (K : ℕ) (t : A), t ^ K = t ^ d ∧
      ∀ a : A, orderOf (g * (a : G)) = d * orderOf (t * a ^ K) := by
  obtain ⟨z, hz⟩ := IsCyclic.exists_monoid_generator (α := A)
  obtain ⟨s, hs⟩ := (Submonoid.mem_powers_iff _ _).mp
    (hz ⟨g⁻¹ * z * g, Subgroup.Normal.conj_mem' inferInstance _ z.property g⟩)
  have hconj (a : A) : (a : G) * g = g * (a : G) ^ s := by
    obtain ⟨j, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (hz a)
    have he : (z : G) ^ s = MulAut.conj g⁻¹ z := by
      rw [MulAut.conj_apply, inv_inv]
      exact congrArg Subtype.val hs
    rw [Subgroup.coe_pow, ← pow_mul, Nat.mul_comm, pow_mul, he, ← map_pow,
      MulAut.conj_apply, inv_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  have hp (i : ℕ) : ∃ K : ℕ, ∀ a : A, (g * (a : G)) ^ i = g ^ i * (a : G) ^ K := by
    induction i with
    | zero => exact ⟨0, by simp⟩
    | succ i ih =>
      obtain ⟨K, hK⟩ := ih
      refine ⟨K*s+1, fun a => ?_⟩
      have hc := hconj (a ^ K)
      rw [Subgroup.coe_pow, ← pow_mul] at hc
      rw [pow_succ, hK, pow_succ, pow_succ, ← mul_assoc, mul_assoc (g ^ i), hc]
      simp only [mul_assoc]
  obtain ⟨K, hK⟩ := hp d
  let t : A := ⟨g ^ d, (QuotientGroup.eq_one_iff _).mp (by
    rw [← QuotientGroup.mk'_apply, map_pow, hd, pow_orderOf_eq_one])⟩
  refine ⟨K, t, ?_, fun a => ?_⟩
  · apply Subtype.ext
    simp only [Subgroup.coe_pow]
    apply mul_left_cancel (a := g ^ d)
    rw [← hK, (Commute.refl g |>.pow_right d).mul_pow]
  · have hdvd : d ∣ orderOf (g * (a : G)) := by
      have hu := orderOf_map_dvd (QuotientGroup.mk' A) (g * (a : G))
      rw [map_mul, QuotientGroup.mk'_apply A (a : G),
        (QuotientGroup.eq_one_iff _).mpr a.property, mul_one, ← hd] at hu
      exact hu
    rw [← Subgroup.orderOf_coe, Subgroup.coe_mul, Subgroup.coe_pow]
    change _ = d * orderOf (g ^ d * (a : G) ^ K)
    rw [← hK, orderOf_pow_of_dvd (by rw [hd]; exact (orderOf_pos _).ne') hdvd,
      Nat.mul_div_cancel' hdvd]

private noncomputable def cosets (A : Subgroup G) [A.Normal] : (G ⧸ A) × A ≃ G where
  toFun x := x.1.out * x.2
  invFun g := (↑g, ⟨(g : G ⧸ A).out⁻¹ * g, (QuotientGroup.eq_one_iff _).mp (by
    rw [← QuotientGroup.mk'_apply, map_mul, map_inv, QuotientGroup.mk'_apply,
      QuotientGroup.mk'_apply, show ((g : G ⧸ A).out : G ⧸ A) = ↑g from Quotient.out_eq' _, inv_mul_cancel])⟩)
  left_inv := by
    rintro ⟨q,a⟩
    have he : ((q.out * (a : G) : G) : G ⧸ A) = q := by
      rw [← QuotientGroup.mk'_apply, map_mul, QuotientGroup.mk'_apply,
        QuotientGroup.mk'_apply, show (q.out : G ⧸ A) = q from Quotient.out_eq' _, (QuotientGroup.eq_one_iff _).mpr a.property,
        mul_one]
    apply Prod.ext he
    apply Subtype.ext
    change ((q.out * (a : G) : G) : G ⧸ A).out⁻¹ * _ = _
    rw [he, inv_mul_cancel_left]
  right_inv := by intro g; exact mul_inv_cancel_left _ _

private theorem odd_bound (s : Finset ℕ) (m : ℕ) (hm : 0 < m)
    (hs : ∀ p ∈ s, 3 ≤ p ∧ p % 2 = 1 ∧ p ≤ m) :
    2 * (∏ p ∈ s, (1 + 1 / (p : ℚ)))^2 ≤ m + 1 := by
  induction s using Finset.strongInductionOn generalizing m with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · let j := s.max' hn
      have hj : j ∈ s := s.max'_mem hn
      obtain ⟨hj3, hjodd, hjm⟩ := hs j hj
      have he := ih _ (Finset.erase_ssubset hj) (j-2) (by omega) (by
        intro p hp
        obtain ⟨hne, hps⟩ := Finset.mem_erase.mp hp
        have hle : p ≤ j := s.le_max' _ hps
        specialize hs p hps
        omega)
      rw [Nat.cast_sub (by omega : 2 ≤ j), Nat.cast_ofNat] at he
      have hj0 : (0 : ℚ) < j := by exact_mod_cast (by omega : 0 < j)
      rw [← Finset.prod_erase_mul _ _ hj, mul_pow, ← mul_assoc]
      apply le_trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))
      apply le_trans _ (add_le_add_left (show (j : ℚ) ≤ m by exact_mod_cast hjm) 1)
      field_simp
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.prod_empty]
      have h1 : (1 : ℚ) ≤ m := by exact_mod_cast hm
      linarith

private theorem factor_bound (d m : ℕ) (hm : 0 < m) (hd : d ∣ m.factorial) :
    4 * factor d ^ 2 ≤ 9 * (m : ℚ) := by
  have ho := odd_bound (d.primeFactors.erase 2) m hm (by
    intro p hp
    obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hp
    obtain ⟨hp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    have := hp.two_le
    exact ⟨by omega, hp.eq_two_or_odd.resolve_left hne, hp.dvd_factorial.mp (hpd.trans hd)⟩)
  have h1 : (1 : ℚ) ≤ m := by exact_mod_cast hm
  unfold factor
  by_cases ht : 2 ∈ d.primeFactors
  · rw [← Finset.prod_erase_mul _ _ ht, mul_pow]
    norm_num at ho ⊢
    linarith
  · rw [Finset.erase_eq_of_notMem ht] at ho
    linarith

private theorem sum_frac {ι : Type} (s : Finset ι) (f : ι → ℚ) (r : ℕ)
    (h : ∀ i, Fractions r (f i)) :
    Fractions (s.card * r) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | @insert i s hi ih =>
    obtain ⟨l, hl, el⟩ := h i
    obtain ⟨k, hk, ek⟩ := ih
    refine ⟨l ++ k, ?_, ?_⟩
    · rw [List.length_append, Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
      omega
    · simp [← el, ← ek, hi]

private theorem scale_frac {d r : ℕ} {x : ℚ} (h : Fractions d x) (hr : 0 < r)
    (hd : d ∣ r) (hd0 : 0 < d) : Fractions r ((d : ℚ) * x / (r : ℚ)^2) := by
  obtain ⟨l, hl, el⟩ := h
  obtain ⟨k, hk⟩ := hd
  have hk0 : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hr : 0 < d*k)
  refine ⟨l.map (fun n => n*k*r), by
    rw [List.length_map]
    exact hl.trans (Nat.le_of_dvd hr ⟨k,hk⟩), ?_⟩
  rw [← el]
  clear el hl
  induction l with
  | nil => simp
  | cons n l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, add_div]
    rw [ih]
    congr 1
    rw [hk]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    field_simp

set_option maxHeartbeats 800000 in
private theorem core_bound (h : LocalBound) (A : Subgroup G) [A.Normal] [IsCyclic A]
    (m : ℕ) (hm : 0 < m) (hd : A.index ∣ m.factorial)
    (hmax : ∀ x : G, m * orderOf x ≤ Fintype.card G) :
    Fractions (A.index ^ 2) (probability G) ∧
    4 * (m : ℚ) * probability G ^ 2 ≤ 9 := by
  classical
  let r := Fintype.card (G ⧸ A)
  let n := Fintype.card A
  have hr : 0 < r := Fintype.card_pos
  have hn : 0 < n := Fintype.card_pos
  have er : A.index = r := by rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  rw [er] at hd ⊢
  have ec : Fintype.card G = r * n := by
    rw [Fintype.card_congr (cosets A).symm, Fintype.card_prod]
  let f (q : G ⧸ A) : ℚ :=
    (∑ a : A, (dedekindPsi (orderOf (q.out * (a : G))) : ℚ)) / (Fintype.card G : ℚ)^2
  have ef : probability G = ∑ q, f q := by
    have he := card_sq_mul_cyclicProb_eq_sum_dedekindPsi G
    rw [← (cosets A).sum_comp _, Fintype.sum_prod_type] at he
    change cyclicProb G = _
    unfold f
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [← div_eq_mul_inv]
    have : 0 < Fintype.card G := Fintype.card_pos
    apply (eq_div_iff (show (Fintype.card G : ℚ)^2 ≠ 0 by positivity)).mpr
    rw [mul_comm]
    exact he
  have hf (q : G ⧸ A) :
      Fractions r (f q) ∧ ∃ d : ℕ, d ∣ m.factorial ∧ m * (r : ℚ) * f q ≤ factor d := by
    let d := orderOf q
    have hd0 : 0 < d := orderOf_pos _
    have hdvd : d ∣ r := orderOf_dvd_card
    obtain ⟨K, t, ht, ho⟩ := affine A q.out d (by
      rw [QuotientGroup.mk'_apply, show (q.out : G ⧸ A) = q from Quotient.out_eq' _])
    obtain ⟨hl, a, ha⟩ := h d K t hd0 ⟨t, ht⟩
    have eq : f q = d * weight d K t / (r : ℚ)^2 := by
      unfold f weight
      simp only [ho, ec, Nat.cast_mul]
      change _ = (d : ℚ) * (_ / ((d : ℚ) * (n : ℚ)^2)) / _
      field_simp
    rw [eq]
    refine ⟨scale_frac hl hr hdvd hd0, d, hdvd.trans hd, ?_⟩
    have hu := hmax (q.out * (a : G))
    rw [ho, ec] at hu
    have hu' : (m : ℚ) * (d * (orderOf (t * a ^ K) : ℚ)) ≤ r * (n : ℚ) := by
      exact_mod_cast hu
    have hf0 : 0 ≤ factor d := Finset.prod_nonneg fun p _ => by positivity
    have hb := mul_le_mul_of_nonneg_right hu' hf0
    change (n : ℚ) * _ ≤ _ at ha
    apply le_of_mul_le_mul_left _ (show (0 : ℚ) < r * (n : ℚ) by positivity)
    calc
      _ = (m : ℚ) * d * (n * weight d K t) := by field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (m : ℚ) * d)).trans
        (by convert hb using 1; ring)
  rw [ef]
  constructor
  · rw [sq]
    exact sum_frac Finset.univ f r (fun i => (hf i).1)
  obtain ⟨q, _, hq⟩ := Finset.univ.exists_max_image f Finset.univ_nonempty
  obtain ⟨d, hd', hb⟩ := (hf q).2
  have hs : ∑ i, f i ≤ (r : ℚ) * f q := by
    simpa [r] using Finset.sum_le_card_nsmul _ _ _ hq
  have hh : (m : ℚ) * ∑ i, f i ≤ factor d :=
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (m : ℚ))).trans (by rwa [← mul_assoc])
  have hs0 : 0 ≤ ∑ i, f i := Finset.sum_nonneg fun i _ => by
    unfold f
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (sq_nonneg _)
  have hh' := pow_le_pow_left₀ (by positivity) hh 2
  apply le_of_mul_le_mul_left _ (show (0 : ℚ) < m by positivity)
  nlinarith [factor_bound d m hm hd']

/-- A maximum-order element supplies a cyclic subgroup whose index controls
both the probability and the number of fractions required to write it. -/
theorem cyclic_index (h : LocalBound) (G : Type) [Group G] [Fintype G] :
    ∃ g : G, (∀ x : G, orderOf x ≤ orderOf g) ∧
      let m := (Subgroup.zpowers g).index
      Fractions (m.factorial ^ 2) (probability G) ∧
      4 * (m : ℚ) * probability G ^ 2 ≤ 9 := by
  obtain ⟨g, _, hg⟩ := Finset.univ.exists_max_image (orderOf : G → ℕ) Finset.univ_nonempty
  let C := Subgroup.zpowers g
  have : IsCyclic C.normalCore := Subgroup.isCyclic_of_le C.normalCore_le
  have hd := C.index_normalCore_dvd_factorial_index
  have hmax (x : G) : C.index * orderOf x ≤ Fintype.card G := by
    have he := C.index_mul_card
    rw [show Nat.card G = Fintype.card G from Nat.card_eq_fintype_card] at he
    rw [← he]
    apply Nat.mul_le_mul_left
    rw [show Nat.card C = orderOf g from Nat.card_zpowers g]
    exact hg _ (Finset.mem_univ x)
  obtain ⟨⟨l, hl, el⟩, hb⟩ := core_bound h C.normalCore C.index Subgroup.index_pos hd hmax
  exact ⟨g, fun x => hg x (Finset.mem_univ x), ⟨l, hl.trans (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.factorial_pos _) hd) _), el⟩, hb⟩

theorem budget (h : LocalBound) : Budget := by
  intro ε hε
  refine ⟨(⌈9 / (4 * ε^2)⌉₊).factorial ^ 2, ?_⟩
  rintro _ ⟨G, instG, instF, rfl⟩ hx
  obtain ⟨g, _, ⟨l, hl, el⟩, hb⟩ := cyclic_index h G
  let m := (Subgroup.zpowers g).index
  have hb' : 4 * (m : ℝ) * (probability G : ℝ)^2 ≤ 9 := by exact_mod_cast hb
  have hm : m ≤ ⌈9 / (4 * ε^2)⌉₊ := by
    suffices (m : ℝ) ≤ 9 / (4 * ε^2) by
      exact_mod_cast this.trans (Nat.le_ceil _)
    apply (le_div_iff₀ (by positivity)).mpr
    have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hx 2)
      (by positivity : 0 ≤ 4 * (m : ℝ))
    linarith
  exact ⟨probability G, ⟨l, hl.trans (Nat.pow_le_pow_left (Nat.factorial_le hm) _), el⟩, rfl⟩

end Spectrum
