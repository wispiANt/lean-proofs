module

public import Kurz.Basic

noncomputable section
namespace Kurz
open Finset
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V]
  {S : Finset V} {r d : ℕ} {H K : Space V} {e : ℝ}

private lemma pm (x : V) : x ∈ pts K ↔ x ∈ K := by simp [pts]
private lemma cp (K : Space V) : (0 : ℝ) < (pts K).card := by
  exact_mod_cast card_pos.mpr ⟨0, (pm _).mpr K.zero_mem⟩

private lemma shift (K : Space V) (f : V → ℝ) (x : V) {a : V} (ha : a ∈ K) :
    (∑ u ∈ pts K, f (x + a + u)) = ∑ u ∈ pts K, f (x + u) := by
  apply sum_nbij' (a + ·) (· - a)
  · exact fun u hu => (pm _).mpr (K.add_mem ha ((pm _).mp hu))
  · exact fun u hu => (pm _).mpr (K.sub_mem ((pm _).mp hu) ha)
  · simp
  · simp
  · simp [add_assoc]

private lemma smooth (h : H ≤ K) (f : V → ℝ) (x : V) :
    (∑ u ∈ pts K, avg H f (x + u)) = ∑ u ∈ pts K, f (x + u) := by
  unfold avg
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv, sum_comm]
  simp_rw [add_right_comm x]
  rw [sum_congr rfl (fun a ha => shift K f x (h ((pm _).mp ha))), sum_const,
    nsmul_eq_mul, mul_div_cancel_left₀ _ (cp H).ne']

omit [AddCommGroup V] [Module F V] [Fintype V] in
private lemma indsum (T S : Finset V) :
    (∑ u ∈ T, ind S u) = ((T ∩ S).card : ℝ) := by
  rw [show T ∩ S = T.filter (· ∈ S) by ext; simp]
  exact sum_boole (fun x => x ∈ S) T

omit [Module F V] [Fintype V] in
private lemma wsum (T S : Finset V) (d : ℕ) (hz : 0 ∈ T) :
    (∑ u ∈ T, weight S d u) = ((T ∩ S).card : ℝ) + d := by
  simp [weight, sum_add_distrib, indsum, hz]

private lemma upper (x : V) (hs : (d : ℝ) ≤ e * (pts H).card) :
    avg H (weight S d) x ≤ 1 + e := by
  rw [avg, div_le_iff₀ (cp H)]
  simp only [weight, sum_add_distrib, add_eq_zero_iff_eq_neg', Nat.cast_ite, Nat.cast_zero, sum_ite_eq']
  have hu := sum_le_card_nsmul (pts H) (fun u => ind S (x + u)) (1 : ℝ)
    (by intro u _; simp [ind]; split <;> norm_num)
  simp only [nsmul_eq_mul, mul_one] at hu
  split <;> linarith

private lemma dich (he : 0 < e) (reg : Regular S d e H) (x : V) :
    avg H (weight S d) x ≤ e ∨ 1 - e ≤ avg H (weight S d) x := by
  have hh : avg H (weight S d) x ≤ avg H (fun y => weight S d y ^ 2) x := by
    apply div_le_div_of_nonneg_right _ (cp H).le
    apply sum_le_sum
    intro u _
    have hd : (d : ℝ) ≤ (d : ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide) d
    simp only [weight, ind, Nat.cast_ite, Nat.cast_zero]
    split <;> split <;> nlinarith
  have hv := reg.variance x
  by_cases h : avg H (weight S d) x ≤ 1 / 2
  · left
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ avg H (weight S d) x by
      unfold avg
      apply div_nonneg _ (cp H).le
      apply sum_nonneg
      intro u _
      simp only [weight, ind]
      split <;> split <;> positivity)]
  · right
    by_contra! hc
    nlinarith [mul_pos (sub_pos.mpr (lt_of_not_ge h))
      (show 0 < 1 - avg H (weight S d) x by linarith)]

omit [Module F V] [Fintype V] in
private lemma iw (S : Finset V) (d : ℕ) (x : V) : ind S x ≤ weight S d x := by
  unfold weight
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)
omit [Module F V] [Fintype V] in

private lemma wn (S : Finset V) (d : ℕ) (x : V) : 0 ≤ weight S d x :=
  le_trans (by unfold ind; split <;> norm_num) (iw S d x)

private lemma hit {A : Finset V} {T : Space V} {b : ℝ}
    (ha : A ⊆ S) (hd : b * (pts T).card ≤ (A ∩ pts T).card)
    (ht : H ≤ T) (hb : 4 * e < b) (he : 0 < e) (reg : Regular S d e H) :
    ∃ a ∈ A, 1 - e ≤ avg H (weight S d) a := by
  by_contra! hn
  have hl : (∑ u ∈ pts T, avg H (ind A) (0 + u)) ≤ (pts T).card • e := by
    apply sum_le_card_nsmul
    intro x _
    by_cases hex : ∃ a ∈ pts H, 0 + x + a ∈ A
    · obtain ⟨a, hu, hx⟩ := hex
      have lo := (dich he reg _).resolve_right (not_le.mpr (hn _ hx))
      rw [avg, shift H _ _ ((pm _).mp hu)] at lo
      apply le_trans _ lo
      unfold avg
      apply div_le_div_of_nonneg_right _ (cp H).le
      apply sum_le_sum
      intro u _
      apply le_trans _ (iw S d _)
      unfold ind
      split
      · rename_i h
        rw [ite_eq_left (ha h)]
      · split <;> norm_num
    · push Not at hex
      rw [avg, sum_eq_zero (fun a hu => by simp only [ind, ite_eq_right (hex a hu)]), zero_div]
      exact he.le
  rw [smooth ht, nsmul_eq_mul] at hl
  simp only [zero_add, indsum, inter_comm (pts T)] at hl
  nlinarith [mul_lt_mul_of_pos_right (show e < b by linarith) (cp T)]

private lemma rounded {a : V} (ha : 1 - e ≤ avg H (weight S d) a)
    (hs : (d : ℝ) ≤ e * (pts H).card) (he : 0 < e) (het : 10 * e < 1)
    (reg : Regular S d e H) :
    ∃ K : Space V, H ≤ K ∧ ∀ x, x ∈ K ↔ 1 - e ≤ avg H (weight S d) x := by
  let P := fun x => 1 - e ≤ avg H (weight S d) x
  have add : ∀ x y, P x → P y → P (x + y) := by
    intro x y hx hy
    unfold P at *
    apply (dich he reg _).resolve_left
    linarith [reg.closure x y, upper (S := S) 0 hs]
  have hz : P 0 := by
    have h2 : a + a = 0 := by
      rw [← two_smul F, show (2 : F) = 0 by decide, zero_smul]
    exact h2 ▸ add a a ha ha
  let K : Space V := {
    carrier := {x | P x}
    zero_mem' := hz
    add_mem' := fun {x y} => add x y
    smul_mem' := by
      intro c x hx
      have hc : c = 0 ∨ c = 1 := by revert c; decide
      rcases hc with h | h
      · rw [h, zero_smul]; exact hz
      · rw [h, one_smul]; exact hx }
  refine ⟨K, ?_, fun _ => Iff.rfl⟩
  intro x hx
  change P x
  unfold P avg at *
  rw [← zero_add x, shift H _ _ hx]
  exact hz

private lemma total (h : Input S r d) :
    (∑ x, weight S d x) = (d : ℝ) * scale r := by
  rw [wsum _ _ _ (mem_univ _), univ_inter, h.size]
  have hp : 1 ≤ scale r := Nat.one_le_pow _ _ (by decide)
  rw [Nat.cast_mul, Nat.cast_sub hp, Nat.cast_one]
  ring

private lemma momentBound (h : Input S r d) (ho : Moment S r d)
    (hin : ∀ x ∈ K, (∑ u ∈ pts K, weight S d (x + u)) ≤ (pts K).card * (1 + e))
    (hout : ∀ x ∉ K, (∑ u ∈ pts K, weight S d (x + u)) ≤ (pts K).card * e) :
    (scale r : ℝ) * (∑ x ∈ pts K, weight S d x) ≤
      (∑ x ∈ pts K, weight S d x) * (pts K).card +
        d * (scale r : ℝ) * ((pts K).card * e) := by
  apply (ho K).trans
  rw [← total h, pts, sum_filter, sum_mul, sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have hw := wn S d x
  by_cases hx : x ∈ K
  · apply (mul_le_mul_of_nonneg_left (hin x hx) hw).trans
    rw [ite_eq_left hx, ← mul_add]
    exact le_of_eq (congrArg (weight S d x * ·) (by unfold pts; ring))
  · apply (mul_le_mul_of_nonneg_left (hout x hx) hw).trans
    rw [ite_eq_right hx, zero_mul, zero_add]
    exact le_rfl

private lemma binaryDvd (K : Space V)
    (hh : (scale r : ℝ) / 2 < (pts K).card) : scale r ∣ (pts K).card := by
  have hk : (pts K).card = 2 ^ Module.finrank F K := by
    change (univ.filter fun x => x ∈ K).card = _
    rw [← Fintype.card_subtype (fun x => x ∈ K)]
    rw [Module.card_eq_pow_finrank (K := F), ZMod.card]
  rw [hk] at hh ⊢
  unfold scale at *
  apply pow_dvd_pow
  by_contra! h
  have hle := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_lt_succ h)
  rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat] at hh
  linarith [show (↑(2 ^ Module.finrank F K : ℕ) : ℝ) ≤ (↑(2 ^ r : ℕ) : ℝ) by exact_mod_cast hle]

private lemma gap {s k M D : ℝ} (hk : 0 < k) (hm : 0 < M)
    (het : 10 * e < 1) (hed : 10 * e * D < 1)
    (lo : k * (1 - e) ≤ s) (hi : s ≤ D * M)
    (mo : M * s ≤ s * k + D * M * (k * e)) :
    M / 2 < k ∧ k ≤ 2 * D * M := by
  have hsk : k / 2 < s := by nlinarith
  refine ⟨?_, by linarith⟩
  by_contra! hh
  have hs : 0 < s := by linarith
  linarith only [mo, mul_pos hm hk, mul_le_mul_of_nonneg_left hh hs.le, mul_lt_mul_of_pos_left hsk hm,
    mul_lt_mul_of_pos_right hed (mul_pos hm hk)]

/-- Round the weighted averages to a subspace meeting the prescribed subset.
The moment estimate ensures its order is a multiple of the scale. -/
public theorem extractSpace (h : Input S r d) {b e : ℝ} (he : 0 < e) (hb : 4 * e < b)
    (ht : 1000 * e * (d : ℝ)^3 < 1) (hm : 8 * d ≤ scale r) (hd : Dense S r b)
    (hr : Refine S r d b e) (ho : Moment S r d) :
    ∀ A : Finset V, A ⊆ S → (scale r : ℝ) / 8 ≤ A.card →
      ∃ K : Space V, (A ∩ pts K).Nonempty ∧ scale r ∣ (pts K).card ∧
        ((pts K).card : ℝ) ≤ 2 * d * (scale r : ℝ) ∧
        (((pts K) \ S).card : ℝ) ≤ 2 * e * (pts K).card ∧
        ∀ x ∉ K, (∑ u ∈ pts K, ind S (x + u)) ≤ e * (pts K).card := by
  intro A ha hA
  obtain ⟨T, htT, hdT⟩ := hd A ha hA
  obtain ⟨H, hHT, hs, reg⟩ := hr T htT
  obtain ⟨a, haA, ha'⟩ := hit ha hdT hHT hb he reg
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast h.pos
  have hd3 : (d : ℝ) ≤ (d : ℝ)^3 := by exact_mod_cast Nat.le_self_pow (by decide) d
  have hed : 10 * e * d < 1 := by nlinarith
  have het : 10 * e < 1 := by nlinarith
  obtain ⟨K, hHK, hK⟩ := rounded ha' hs he het reg
  have lo : (pts K).card * (1 - e) ≤ ∑ x ∈ pts K, weight S d x := by
    have haux := smooth hHK (weight S d) 0
    simp only [zero_add] at haux
    rw [← haux, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun u hu => (hK u).mp ((pm _).mp hu)
  have hi : (∑ x ∈ pts K, weight S d x) ≤ (d : ℝ) * scale r := by
    rw [← total h]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => wn S d x
  have hin : ∀ x ∈ K, (∑ u ∈ pts K, weight S d (x + u)) ≤ (pts K).card * (1 + e) := by
    intro x _
    rw [← smooth hHK, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun u _ => upper _ hs
  have hout : ∀ x ∉ K, (∑ u ∈ pts K, weight S d (x + u)) ≤ (pts K).card * e := by
    intro x hx
    rw [← smooth hHK, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro u hu
    apply (dich he reg _).resolve_right
    intro hxu
    apply hx
    simpa using K.sub_mem ((hK _).mpr hxu) ((pm _).mp hu)
  have hp : 0 < (scale r : ℝ) := by
    have := h.pos
    exact_mod_cast (show 0 < scale r by omega)
  obtain ⟨hl, hu⟩ := gap (cp K) hp het hed lo hi (momentBound h ho hin hout)
  refine ⟨K, ⟨a, mem_inter.mpr ⟨haA, (pm _).mpr ((hK a).mpr ha')⟩⟩,
    binaryDvd K hl, hu, ?_, ?_⟩
  · have hs' : (d : ℝ) ≤ e * (pts K).card := by
      apply hs.trans
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card
        (show pts H ⊆ pts K from fun x hx => (pm _).mpr (hHK ((pm _).mp hx))))) he.le
    rw [wsum _ _ _ ((pm _).mpr K.zero_mem)] at lo
    have heq := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_inter (pts K) S)
    rw [Nat.cast_add] at heq
    linarith
  · intro x hx
    rw [mul_comm]
    exact le_trans (sum_le_sum fun u _ => iw S d (x + u)) (hout x hx)

end Kurz
