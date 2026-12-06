module

public import Tuza32.C0Weights

@[expose] public section

/-!
# Tuza 32, `n ≡ 0 (mod 12)`: label sides and the averaged state sums

Labels are those of lean11's `FSpec` (DesignSpec.lean) for `n = 12t + 24`: `0` is the anchor `x`,
`1` is `u`, `2..7` the tripole (pairs `0, 1, 2`), and `8 + 4j .. 11 + 4j` dipole `j < d = 3t + 4`
with pairs `{8+4j, 9+4j}` (`dr = false`) and `{10+4j, 11+4j}` (`dr = true`).

A state is a tripole state `S` (the pairs sent to `O`), a set `Z` of dipoles sent wholly to `O` and
an orientation `o` (for `j ∉ Z` the pair `dr = o j` of dipole `j` goes to `O`). `sideL` is the side
of a label (`true` = `O`), `labL` its class (`0` anchor, `1` out-side, `2` in-side).

* `dipSum`: the sum over `(Z, o) ∈ St d κ'` of `ψ(#O-labels among the dipole labels of b)` is
  `C(d,κ') 2^d ∑ wPat ψ`, for every design triangle `b`.
* `lab_count`: the number of `O`-labels of `b` is `fixO (ttype b) S uO` plus its dipole part.
* `avg_tri`: the tripole mixture of one triangle is `C(d,κ-2) 2^d Gk (ttype b)`.
-/

open Finset
open scoped Classical

noncomputable section

namespace Tuza32.Margin.C0

open Tuza32 Tuza32.Margin Tuza32.Spec Tuza32.Designs

/-! ## One dipole -/

section One

variable {d : ℕ}

lemma card_fiber1 (j : Fin d) (b : Bool) :
    (univ.filter fun o : Fin d → Bool => o j = b).card = 2 ^ (d - 1) := by
  have e : (univ.filter fun o : Fin d → Bool => o j = b) =
      Fintype.piFinset (fun i => if i = j then {b} else univ) := by
    ext o
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      split_ifs with g
      · subst g; simp [h]
      · exact mem_univ _
    · intro h
      have := h j
      simpa using this
  rw [e, Fintype.card_piFinset]
  have : ∀ i, (if i = j then ({b} : Finset Bool) else univ).card =
      if i ∈ ({j} : Finset (Fin d)) then 1 else 2 := by
    intro i
    by_cases g : i = j <;> simp [g]
  rw [prod_congr rfl fun i _ => this i, card_prod_ite, card_singleton]

lemma sum_o1 (j : Fin d) (G : Bool → ℚ) :
    ∑ o : Fin d → Bool, G (o j) = 2 ^ (d - 1) * ∑ b, G b := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun o : Fin d → Bool => o j)
    (fun _ _ => mem_univ _)]
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_congr rfl (g := fun _ => G b) (fun o ho => by rw [(mem_filter.1 ho).2])]
  rw [sum_const, card_fiber1, nsmul_eq_mul]
  push_cast; ring

lemma card_Zfib1 (j : Fin d) (κ : ℕ) (z : Bool) :
    ((powersetCard κ (univ : Finset (Fin d))).filter fun Z => decide (j ∈ Z) = z).card =
      cZ d κ 1 z.toNat := by
  set J : Finset (Fin d) := {j}
  set A := J.filter fun v => v = j ∧ z = true
  have hA : A ⊆ J := filter_subset _ _
  have m1 : j ∈ A ↔ z = true := by simp [A, J]
  have hcA : A.card = z.toNat := by
    cases z <;> simp [A, J, Finset.filter_singleton]
  have hZ := card_Zfib J A hA κ
  rw [card_singleton, hcA] at hZ
  rw [← hZ]
  congr 1
  apply filter_congr
  intro Z _
  rw [inter_eq_iff hA]
  simp only [J, mem_singleton, forall_eq, decide_eq_iff', m1]

lemma sum_Z1 (j : Fin d) (κ : ℕ) (H : Bool → ℚ) :
    ∑ Z ∈ powersetCard κ (univ : Finset (Fin d)), H (decide (j ∈ Z)) =
      ∑ z, (cZ d κ 1 z.toNat : ℚ) * H z := by
  rw [← sum_fiberwise_of_maps_to (t := univ) (g := fun Z : Finset (Fin d) => decide (j ∈ Z))
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_congr rfl (g := fun _ => H z) (fun Z hZ => by rw [(mem_filter.1 hZ).2])]
  rw [sum_const, card_Zfib1, nsmul_eq_mul]

lemma sum_states1 (j : Fin d) (κ : ℕ) (Φ : Bool → Bool → ℚ) :
    ∑ s ∈ St d κ, Φ (decide (j ∈ s.1)) (s.2 j) =
      2 ^ (d - 1) * ∑ z, (cZ d κ 1 z.toNat : ℚ) * ∑ b, Φ z b := by
  rw [St, sum_product]
  rw [sum_congr rfl fun Z _ => sum_o1 j (Φ (decide (j ∈ Z)))]
  rw [← mul_sum, sum_Z1 j κ (fun z => ∑ b, Φ z b)]

/-- Falling-factorial numerators for one dipole. -/
def F1 (d κ : ℚ) : ℕ → ℚ
  | 0 => d - κ
  | _ => κ

theorem cZ1_spec (d κ c : ℕ) (hd : 1 ≤ d) (hc : c ≤ 1) :
    (cZ d κ 1 c : ℚ) * d = d.choose κ * F1 d κ c := by
  obtain ⟨N, rfl⟩ : ∃ N, d = N + 1 := ⟨d - 1, by omega⟩
  unfold cZ
  interval_cases c
  · simp only [zero_le, if_true, Nat.sub_zero, show N + 1 - 1 = N by omega, F1]
    have e0 := absorbB N κ
    push_cast at e0 ⊢
    linear_combination e0
  · rcases Nat.eq_zero_or_pos κ with rfl | hκ
    · simp [F1]
    obtain ⟨K, rfl⟩ : ∃ K, κ = K + 1 := ⟨κ - 1, by omega⟩
    simp only [show 1 ≤ K + 1 by omega, if_true, show N + 1 - 1 = N by omega,
      show K + 1 - 1 = K by omega, F1]
    have e1 := absorbA N K
    push_cast at e1 ⊢
    linear_combination e1

end One

/-! ## The dipole patterns -/

section Patterns

variable {d : ℕ}

/-- Indicator of a dipole label on `O`. -/
def ind (z b r : Bool) : ℕ := if (z || (b == r)) then 1 else 0

lemma hc1 {κ : ℕ} (hd : 1 ≤ d) : ∀ c, c ≤ 1 → (cZ d κ 1 c : ℚ) = d.choose κ * F1 d κ c / d :=
  fun c hc => by
    have : (d : ℚ) ≠ 0 := by
      have : (1 : ℚ) ≤ d := by exact_mod_cast hd
      linarith
    rw [eq_div_iff this]; exact cZ1_spec d κ c hd hc

lemma hc2 {κ : ℕ} (hd : 2 ≤ d) : ∀ c, c ≤ 2 → (cZ d κ 2 c : ℚ) = d.choose κ * F2 d κ c / D2 d :=
  fun c hc => by
    have hD : (D2 d : ℚ) ≠ 0 := by
      unfold D2
      have : (2 : ℚ) ≤ d := by exact_mod_cast hd
      apply mul_ne_zero <;> linarith
    rw [eq_div_iff hD]; exact cZ2_spec d κ c hd hc

lemma hc3 {κ : ℕ} (hd : 3 ≤ d) : ∀ c, c ≤ 3 → (cZ d κ 3 c : ℚ) = d.choose κ * F3 d κ c / D3 d :=
  fun c hc => by
    have hD : (D3 d : ℚ) ≠ 0 := by
      unfold D3
      have : (3 : ℚ) ≤ d := by exact_mod_cast hd
      apply mul_ne_zero (mul_ne_zero _ _) <;> linarith
    rw [eq_div_iff hD]; exact cZ3_spec d κ c hd hc

lemma d_ne (hd : 1 ≤ d) : (d : ℚ) ≠ 0 := by
  have : (1 : ℚ) ≤ d := by exact_mod_cast hd
  linarith

lemma D2_ne' (hd : 2 ≤ d) : (D2 d : ℚ) ≠ 0 := by
  unfold D2
  have : (2 : ℚ) ≤ d := by exact_mod_cast hd
  apply mul_ne_zero <;> linarith

lemma D3_ne' (hd : 3 ≤ d) : (D3 d : ℚ) ≠ 0 := by
  unfold D3
  have : (3 : ℚ) ≤ d := by exact_mod_cast hd
  apply mul_ne_zero (mul_ne_zero _ _) <;> linarith

theorem pat1 (ψ : ℕ → ℚ) {κ : ℕ} (hd : 1 ≤ d) (j : Fin d) (r : Bool) :
    ∑ s ∈ St d κ, ψ (ind (decide (j ∈ s.1)) (s.2 j) r) =
      (d.choose κ : ℚ) * 2 ^ d * ∑ i ∈ range 4, wP1 d κ i * ψ i := by
  rw [sum_states1 j κ (fun z b => ψ (ind z b r)), pow_split d 1 hd]
  have h := hc1 (κ := κ) hd
  have hD := d_ne hd
  cases r <;>
  · simp only [Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false, ind, Bool.true_or,
      Bool.false_or, beq_self_eq_true, beq_false, beq_true, Bool.not_true, Bool.not_false,
      if_true, if_false, Bool.false_eq_true, ite_true, ite_false]
    norm_num only [h 0 (by norm_num), h 1 (by norm_num), sum_range_succ, sum_range_zero, wP1, F1]
    field_simp
    ring

theorem pat2 (ψ : ℕ → ℚ) {κ : ℕ} (hd : 1 ≤ d) (j : Fin d) (r : Bool) :
    ∑ s ∈ St d κ, ψ (ind (decide (j ∈ s.1)) (s.2 j) r + ind (decide (j ∈ s.1)) (s.2 j) (!r)) =
      (d.choose κ : ℚ) * 2 ^ d * ∑ i ∈ range 4, wP2 d κ i * ψ i := by
  rw [sum_states1 j κ (fun z b => ψ (ind z b r + ind z b (!r))), pow_split d 1 hd]
  have h := hc1 (κ := κ) hd
  have hD := d_ne hd
  cases r <;>
  · simp only [Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false, ind, Bool.true_or,
      Bool.false_or, beq_self_eq_true, beq_false, beq_true, Bool.not_true, Bool.not_false,
      if_true, if_false, Bool.false_eq_true, ite_true, ite_false]
    norm_num only [h 0 (by norm_num), h 1 (by norm_num), sum_range_succ, sum_range_zero, wP2, F1]
    field_simp
    ring

theorem pat11 (ψ : ℕ → ℚ) {κ : ℕ} (hd : 2 ≤ d) {j₁ j₂ : Fin d} (h12 : j₁ ≠ j₂) (r₁ r₂ : Bool) :
    ∑ s ∈ St d κ, ψ (ind (decide (j₁ ∈ s.1)) (s.2 j₁) r₁ + ind (decide (j₂ ∈ s.1)) (s.2 j₂) r₂) =
      (d.choose κ : ℚ) * 2 ^ d * ∑ i ∈ range 4, wP11 d κ i * ψ i := by
  rw [sum_states2 h12 κ (fun z₁ z₂ b₁ b₂ => ψ (ind z₁ b₁ r₁ + ind z₂ b₂ r₂)), pow_split d 2 hd]
  have h := hc2 (κ := κ) hd
  have hD := D2_ne' hd
  cases r₁ <;> cases r₂ <;>
  · simp only [Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false, ind, Bool.true_or,
      Bool.false_or, beq_self_eq_true, beq_false, beq_true, Bool.not_true, Bool.not_false,
      if_true, if_false, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]
    norm_num only [h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), sum_range_succ,
      sum_range_zero, wP11]
    field_simp
    ring

theorem pat21 (ψ : ℕ → ℚ) {κ : ℕ} (hd : 2 ≤ d) {j j' : Fin d} (hj : j ≠ j') (r r' : Bool) :
    ∑ s ∈ St d κ, ψ (ind (decide (j ∈ s.1)) (s.2 j) r + ind (decide (j ∈ s.1)) (s.2 j) (!r) +
      ind (decide (j' ∈ s.1)) (s.2 j') r') =
      (d.choose κ : ℚ) * 2 ^ d * ∑ i ∈ range 4, wD d κ i * ψ i := by
  rw [sum_states2 hj κ (fun z₁ z₂ b₁ b₂ => ψ (ind z₁ b₁ r + ind z₁ b₁ (!r) + ind z₂ b₂ r')),
    pow_split d 2 hd]
  have h := hc2 (κ := κ) hd
  have hD := D2_ne' hd
  cases r <;> cases r' <;>
  · simp only [Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false, ind, Bool.true_or,
      Bool.false_or, beq_self_eq_true, beq_false, beq_true, Bool.not_true, Bool.not_false,
      if_true, if_false, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]
    norm_num only [h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), sum_range_succ,
      sum_range_zero, wD]
    field_simp
    ring

theorem pat111 (ψ : ℕ → ℚ) {κ : ℕ} (hd : 3 ≤ d) {j₁ j₂ j₃ : Fin d} (h12 : j₁ ≠ j₂)
    (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃) (r₁ r₂ r₃ : Bool) :
    ∑ s ∈ St d κ, ψ (ind (decide (j₁ ∈ s.1)) (s.2 j₁) r₁ + ind (decide (j₂ ∈ s.1)) (s.2 j₂) r₂ +
      ind (decide (j₃ ∈ s.1)) (s.2 j₃) r₃) =
      (d.choose κ : ℚ) * 2 ^ d * ∑ i ∈ range 4, wG d κ i * ψ i := by
  rw [sum_states3 h12 h13 h23 κ
    (fun z₁ z₂ z₃ b₁ b₂ b₃ => ψ (ind z₁ b₁ r₁ + ind z₂ b₂ r₂ + ind z₃ b₃ r₃)), pow_split d 3 hd]
  have h := hc3 (κ := κ) hd
  have hD := D3_ne' hd
  cases r₁ <;> cases r₂ <;> cases r₃ <;>
  · simp only [Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false, ind, Bool.true_or,
      Bool.false_or, beq_self_eq_true, beq_false, beq_true, Bool.not_true, Bool.not_false,
      if_true, if_false, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd]
    norm_num only [h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num),
      sum_range_succ, sum_range_zero, wG]
    field_simp
    ring

end Patterns

/-! ## Labels and sides -/

/-- Dipole index of a label `v ≥ 8`. -/
def dj (v : ℕ) : ℕ := (v - 8) / 4
/-- Pair of the dipole (`false`: labels `8+4j, 9+4j`; `true`: `10+4j, 11+4j`). -/
def dr (v : ℕ) : Bool := decide ((v - 8) / 2 % 2 = 1)

/-- Side of a dipole label. -/
def sideV {d : ℕ} (Z : Finset (Fin d)) (o : Fin d → Bool) (v : ℕ) : Bool :=
  if h : dj v < d then (decide (⟨dj v, h⟩ ∈ Z) || (o ⟨dj v, h⟩ == dr v)) else false

/-- Side of a label `v ≠ 0` (`true` = `O`). -/
def sideL {d : ℕ} (uO : Bool) (S : Finset ℕ) (Z : Finset (Fin d)) (o : Fin d → Bool) (v : ℕ) : Bool :=
  if v = 1 then uO else if v < 8 then decide (pidx v ∈ S) else sideV Z o v

/-- Class of a label: `0` the anchor, `1` out-side, `2` in-side. -/
def labL {d N : ℕ} (uO : Bool) (S : Finset ℕ) (Z : Finset (Fin d)) (o : Fin d → Bool) (v : Fin N) :
    Fin 3 :=
  if v.val = 0 then 0 else if sideL uO S Z o v.val then 1 else 2

lemma sideV_eq {d : ℕ} (Z : Finset (Fin d)) (o : Fin d → Bool) {v : ℕ} (h : dj v < d) :
    sideV Z o v = (decide (⟨dj v, h⟩ ∈ Z) || (o ⟨dj v, h⟩ == dr v)) := by
  simp only [sideV, dif_pos h]

lemma sideV_congr {d : ℕ} (Z : Finset (Fin d)) (o : Fin d → Bool) {v w : ℕ} (h1 : dj v = dj w)
    (h2 : dr v = dr w) : sideV Z o v = sideV Z o w := by
  simp only [sideV, h1, h2]

lemma pidx_eq_of {v w : ℕ} (hv : 8 ≤ v) (hw : 8 ≤ w) (h1 : dj v = dj w) (h2 : dr v = dr w) :
    pidx v = pidx w := by
  unfold dj at h1
  unfold dr at h2
  unfold pidx
  have h3 : (v - 8) / 2 % 2 = (w - 8) / 2 % 2 := by
    have a := Nat.mod_two_eq_zero_or_one ((v - 8) / 2)
    have b := Nat.mod_two_eq_zero_or_one ((w - 8) / 2)
    rcases a with a | a <;> rcases b with b | b <;> simp [a, b] at h2 ⊢
  omega

lemma bool_ne3 {a b c : Bool} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : False := by
  cases a <;> cases b <;> cases c <;> simp_all

lemma bool_eq_not {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

/-! ## The dipole part of a triangle -/

/-- The dipole state sum of a design triangle (three labels, no two on one pair). -/
theorem dipSum (t κ : ℕ) (ψ : ℕ → ℚ) (b : Finset (Fin (12 * t + 24))) (hb : b.card = 3)
    (hp : ∀ v ∈ b, ∀ w ∈ b, v ≠ w → 2 ≤ v.val → 2 ≤ w.val → pidx v.val ≠ pidx w.val) :
    ∑ s ∈ St (3 * t + 4) κ, ψ ((b.filter fun v => 8 ≤ v.val ∧ sideV s.1 s.2 v.val = true).card) =
      ((3 * t + 4).choose κ : ℚ) * 2 ^ (3 * t + 4) *
        ∑ i ∈ range 4, wPat (b.filter fun v => 8 ≤ v.val).card
          ((b.filter fun v => 8 ≤ v.val).image fun v => dj v.val).card ((3 * t + 4 : ℕ) : ℚ) κ i * ψ i := by
  set bD := b.filter fun v : Fin (12 * t + 24) => 8 ≤ v.val with hbD
  have hf : ∀ s : Finset (Fin (3 * t + 4)) × (Fin (3 * t + 4) → Bool),
      (b.filter fun v => 8 ≤ v.val ∧ sideV s.1 s.2 v.val = true) =
        bD.filter fun v => sideV s.1 s.2 v.val = true := by
    intro s; rw [hbD, filter_filter]
  simp only [hf]
  have hcard : bD.card ≤ 3 := (card_le_card (filter_subset _ _)).trans hb.le
  have hmem : ∀ v ∈ bD, v ∈ b ∧ 8 ≤ v.val := fun v hv => mem_filter.1 hv
  have hjd : ∀ v ∈ bD, dj v.val < 3 * t + 4 := by
    intro v hv
    have := (hmem v hv).2
    have := v.isLt
    unfold dj; omega
  have hpD : ∀ v ∈ bD, ∀ w ∈ bD, v ≠ w → dj v.val = dj w.val → dr v.val ≠ dr w.val := by
    intro v hv w hw hvw h1 h2
    exact hp v (hmem v hv).1 w (hmem w hw).1 hvw (by have := (hmem v hv).2; omega)
      (by have := (hmem w hw).2; omega) (pidx_eq_of (hmem v hv).2 (hmem w hw).2 h1 h2)
  have hind : ∀ v (hv : v ∈ bD) (s : Finset (Fin (3 * t + 4)) × (Fin (3 * t + 4) → Bool)),
      (if sideV s.1 s.2 v.val = true then 1 else 0) =
        ind (decide ((⟨dj v.val, hjd v hv⟩ : Fin (3 * t + 4)) ∈ s.1)) (s.2 ⟨dj v.val, hjd v hv⟩)
          (dr v.val) := by
    intro v hv s
    rw [sideV_eq s.1 s.2 (hjd v hv)]
    rfl
  have hcases : bD.card = 0 ∨ bD.card = 1 ∨ bD.card = 2 ∨ bD.card = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · -- no dipole label
    rw [card_eq_zero] at h0
    rw [h0]
    simp only [filter_empty, card_empty, image_empty, sum_const, card_St, nsmul_eq_mul]
    simp [wPat, wP0, sum_range_succ]
  · -- one dipole label
    obtain ⟨v, hv⟩ := card_eq_one.1 h1
    have hvD : v ∈ bD := by rw [hv]; exact mem_singleton_self v
    have himg : (bD.image fun v => dj v.val).card = 1 := by rw [hv]; simp
    rw [himg, h1]
    have e : ∀ s : Finset (Fin (3 * t + 4)) × (Fin (3 * t + 4) → Bool),
        ψ ((bD.filter fun w => sideV s.1 s.2 w.val = true).card) =
          ψ (ind (decide ((⟨dj v.val, hjd v hvD⟩ : Fin (3 * t + 4)) ∈ s.1))
            (s.2 ⟨dj v.val, hjd v hvD⟩) (dr v.val)) := by
      intro s
      rw [card_filter, hv, sum_singleton, hind v hvD s]
    simp only [e]
    rw [pat1 ψ (by omega)]
    simp [wPat]
  · -- two dipole labels
    obtain ⟨v, w, hvw, hv⟩ := card_eq_two.1 h2
    have hvD : v ∈ bD := by rw [hv]; simp
    have hwD : w ∈ bD := by rw [hv]; simp
    have esum : ∀ s : Finset (Fin (3 * t + 4)) × (Fin (3 * t + 4) → Bool),
        (bD.filter fun w => sideV s.1 s.2 w.val = true).card =
          ind (decide ((⟨dj v.val, hjd v hvD⟩ : Fin (3 * t + 4)) ∈ s.1)) (s.2 ⟨dj v.val, hjd v hvD⟩)
            (dr v.val) +
          ind (decide ((⟨dj w.val, hjd w hwD⟩ : Fin (3 * t + 4)) ∈ s.1)) (s.2 ⟨dj w.val, hjd w hwD⟩)
            (dr w.val) := by
      intro s
      rw [card_filter]
      conv_lhs => rw [hv]
      rw [sum_pair hvw]
      rw [hind v hvD s, hind w hwD s]
    simp only [esum, h2]
    by_cases hdj : dj v.val = dj w.val
    · have hrr := bool_eq_not (hpD v hvD w hwD hvw hdj)
      have himg : (bD.image fun v => dj v.val).card = 1 := by rw [hv]; simp [hdj]
      rw [himg]
      have hJ : (⟨dj w.val, hjd w hwD⟩ : Fin (3 * t + 4)) = ⟨dj v.val, hjd v hvD⟩ := Fin.ext hdj.symm
      simp only [hJ, hrr]
      rw [pat2 ψ (by omega)]
      simp [wPat]
    · have himg : (bD.image fun v => dj v.val).card = 2 := by
        rw [hv, image_insert, image_singleton, card_pair hdj]
      rw [himg]
      rw [pat11 ψ (by omega) (fun h => hdj (Fin.mk.inj_iff.1 h))]
      simp [wPat]
  · -- three dipole labels
    obtain ⟨u, v, w, huv, huw, hvw, hv⟩ := card_eq_three.1 h3
    have huD : u ∈ bD := by rw [hv]; simp
    have hvD : v ∈ bD := by rw [hv]; simp
    have hwD : w ∈ bD := by rw [hv]; simp
    set ju : Fin (3 * t + 4) := ⟨dj u.val, hjd u huD⟩
    set jv : Fin (3 * t + 4) := ⟨dj v.val, hjd v hvD⟩
    set jw : Fin (3 * t + 4) := ⟨dj w.val, hjd w hwD⟩
    have esum : ∀ s : Finset (Fin (3 * t + 4)) × (Fin (3 * t + 4) → Bool),
        (bD.filter fun w => sideV s.1 s.2 w.val = true).card =
          ind (decide (ju ∈ s.1)) (s.2 ju) (dr u.val) + ind (decide (jv ∈ s.1)) (s.2 jv) (dr v.val) +
            ind (decide (jw ∈ s.1)) (s.2 jw) (dr w.val) := by
      intro s
      conv_lhs => rw [hv]
      rw [card_filter_three huv huw hvw]
      rw [hind u huD s, hind v hvD s, hind w hwD s]
    simp only [esum, h3]
    by_cases a1 : dj u.val = dj v.val <;> by_cases a2 : dj u.val = dj w.val <;>
      by_cases a3 : dj v.val = dj w.val
    · exact (bool_ne3 (hpD u huD v hvD huv a1) (hpD u huD w hwD huw a2)
        (hpD v hvD w hwD hvw a3)).elim
    · exact absurd (a1.symm.trans a2) a3
    · exact absurd (a1.trans a3) a2
    · -- u, v on one dipole
      have himg : (bD.image fun v => dj v.val).card = 2 := by
        rw [hv]; simp [a1, a2, a3]
      have hrr := bool_eq_not (hpD u huD v hvD huv a1)
      have hJ : jv = ju := Fin.ext a1.symm
      rw [himg, hJ]
      simp only [hrr]
      rw [pat21 ψ (by omega) (j := ju) (j' := jw) (fun h => a2 (Fin.mk.inj_iff.1 h))]
      simp [wPat]
    · exact absurd (a2.trans a3.symm) a1
    · -- u, w on one dipole
      have himg : (bD.image fun v => dj v.val).card = 2 := by
        rw [hv]; simp [a1, a2, a3]
      have hrr := bool_eq_not (hpD u huD w hwD huw a2)
      have hJ : jw = ju := Fin.ext a2.symm
      rw [himg, hJ]
      simp only [hrr]
      have e : ∀ s : Finset (Fin (3 * t + 4)) × (Fin (3 * t + 4) → Bool),
          ind (decide (ju ∈ s.1)) (s.2 ju) (dr u.val) + ind (decide (jv ∈ s.1)) (s.2 jv) (dr v.val) +
            ind (decide (ju ∈ s.1)) (s.2 ju) (!dr u.val) =
          ind (decide (ju ∈ s.1)) (s.2 ju) (dr u.val) + ind (decide (ju ∈ s.1)) (s.2 ju) (!dr u.val) +
            ind (decide (jv ∈ s.1)) (s.2 jv) (dr v.val) := fun s => by ring
      simp only [e]
      rw [pat21 ψ (by omega) (j := ju) (j' := jv) (fun h => a1 (Fin.mk.inj_iff.1 h))]
      simp [wPat]
    · -- v, w on one dipole
      have himg : (bD.image fun v => dj v.val).card = 2 := by
        rw [hv]; simp [a1, a2, a3]
      have hrr := bool_eq_not (hpD v hvD w hwD hvw a3)
      have hJ : jw = jv := Fin.ext a3.symm
      rw [himg, hJ]
      simp only [hrr]
      have e : ∀ s : Finset (Fin (3 * t + 4)) × (Fin (3 * t + 4) → Bool),
          ind (decide (ju ∈ s.1)) (s.2 ju) (dr u.val) + ind (decide (jv ∈ s.1)) (s.2 jv) (dr v.val) +
            ind (decide (jv ∈ s.1)) (s.2 jv) (!dr v.val) =
          ind (decide (jv ∈ s.1)) (s.2 jv) (dr v.val) + ind (decide (jv ∈ s.1)) (s.2 jv) (!dr v.val) +
            ind (decide (ju ∈ s.1)) (s.2 ju) (dr u.val) := fun s => by ring
      simp only [e]
      rw [pat21 ψ (by omega) (j := jv) (j' := ju) (fun h => a1 (Fin.mk.inj_iff.1 h).symm)]
      simp [wPat]
    · -- three dipoles
      have himg : (bD.image fun v => dj v.val).card = 3 := by
        rw [hv]; simp [a1, a2, a3]
      rw [himg]
      rw [pat111 ψ (by omega) (j₁ := ju) (j₂ := jv) (j₃ := jw) (fun h => a1 (Fin.mk.inj_iff.1 h))
        (fun h => a2 (Fin.mk.inj_iff.1 h)) (fun h => a3 (Fin.mk.inj_iff.1 h))]
      simp [wPat]

/-! ## The type of a triangle -/

lemma nStar_c0 (t : ℕ) : nStar (12 * t + 24) = 0 := by
  unfold nStar; rw [if_neg (by omega)]

lemma nSpec_c0 (t : ℕ) : nSpec (12 * t + 24) = 3 := by
  unfold nSpec nTri nPairs
  rw [nStar_c0, if_pos (by omega)]

lemma cid_c0 (t v : ℕ) (hv : 8 ≤ v) : cid (12 * t + 24) v = 2 + dj v := by
  unfold cid
  rw [nSpec_c0, nStar_c0]
  unfold pidx dj
  rw [if_neg (by omega), if_neg (by omega)]
  omega

lemma ttype_fst (t : ℕ) (b : Finset (Fin (12 * t + 24))) :
    (ttype (12 * t + 24) b).1 = ((b.val.map Fin.val).filter fun v => 2 ≤ v ∧ pidx v < nSpec (12 * t + 24)).map
      pidx := rfl

lemma ttype_hu (t : ℕ) (b : Finset (Fin (12 * t + 24))) :
    (ttype (12 * t + 24) b).2.1 = decide (1 ∈ b.val.map Fin.val) := rfl

lemma dd_sum_gen (dl : Multiset ℕ) : (dl.dedup.map fun j => dl.count j).sum = Multiset.card dl := by
  rw [← Multiset.toFinset_val, ← Finset.sum_eq_multiset_sum, Multiset.toFinset_sum_count_eq]

lemma dd_card_gen (dl : Multiset ℕ) : Multiset.card (dl.dedup.map fun j => dl.count j) = dl.toFinset.card := by
  rw [Multiset.card_map, ← Multiset.toFinset_val, ← Finset.card_def]

lemma ttype_dd (t : ℕ) (b : Finset (Fin (12 * t + 24))) :
    (ttype (12 * t + 24) b).2.2 =
      let dl := ((b.val.map Fin.val).filter fun v => 2 ≤ v ∧ nSpec (12 * t + 24) ≤ pidx v).map
        (cid (12 * t + 24))
      dl.dedup.map fun j => dl.count j := rfl

/-- The dipole multiplicities of a triangle: their sum is the number of dipole labels. -/
lemma ttype_dd_sum (t : ℕ) (b : Finset (Fin (12 * t + 24))) :
    (ttype (12 * t + 24) b).2.2.sum = (b.filter fun v => 8 ≤ v.val).card := by
  rw [ttype_dd]
  dsimp only
  rw [dd_sum_gen, Multiset.card_map, Multiset.filter_map, Multiset.card_map, Finset.card_def,
    Finset.filter_val]
  congr 1
  apply Multiset.filter_congr
  intro v _
  simp only [Function.comp, pidx, nSpec_c0]
  omega

/-- ... and their number is the number of distinct dipoles. -/
lemma ttype_dd_card (t : ℕ) (b : Finset (Fin (12 * t + 24))) :
    Multiset.card (ttype (12 * t + 24) b).2.2 =
      ((b.filter fun v => 8 ≤ v.val).image fun v => dj v.val).card := by
  rw [ttype_dd]
  dsimp only
  rw [dd_card_gen]
  have e : (((b.val.map Fin.val).filter fun v => 2 ≤ v ∧ nSpec (12 * t + 24) ≤ pidx v).map
      (cid (12 * t + 24))).toFinset =
      ((b.filter fun v => 8 ≤ v.val).image fun v => dj v.val).image (2 + ·) := by
    ext j
    rw [Multiset.mem_toFinset, mem_image]
    constructor
    · intro hj
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hj
      obtain ⟨hw1, hw2⟩ := Multiset.mem_filter.1 hw
      obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.1 hw1
      rw [nSpec_c0] at hw2
      have h8 : 8 ≤ v.val := by unfold pidx at hw2; omega
      exact ⟨dj v.val, mem_image.2 ⟨v, mem_filter.2 ⟨hv, h8⟩, rfl⟩, (cid_c0 t v.val h8).symm⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
      obtain ⟨hvb, h8⟩ := mem_filter.1 hv
      refine Multiset.mem_map.2 ⟨v.val, Multiset.mem_filter.2 ⟨Multiset.mem_map.2 ⟨v, hvb, rfl⟩, ?_⟩,
        cid_c0 t v.val h8⟩
      rw [nSpec_c0]; unfold pidx; omega
  rw [e, card_image_of_injective _ (add_right_injective 2)]

/-- The tripole labels of a triangle on `O`. -/
lemma card_sv (t : ℕ) (b : Finset (Fin (12 * t + 24))) (S : Finset ℕ) :
    ((ttype (12 * t + 24) b).1.filter (· ∈ S)).card =
      (b.filter fun v => 2 ≤ v.val ∧ v.val < 8 ∧ pidx v.val ∈ S).card := by
  rw [ttype_fst, Multiset.filter_map, Multiset.card_map, Multiset.filter_filter, Multiset.filter_map,
    Multiset.card_map, Finset.card_def, Finset.filter_val]
  congr 1
  apply Multiset.filter_congr
  intro v _
  have key : (2 ≤ v.val ∧ pidx v.val < 3) ↔ (2 ≤ v.val ∧ v.val < 8) := by unfold pidx; omega
  try simp only [Function.comp, nSpec_c0, Finset.mem_val]
  tauto

lemma card_u (t : ℕ) (b : Finset (Fin (12 * t + 24))) (uO : Bool) :
    (b.filter fun v => v.val = 1 ∧ uO = true).card =
      if (ttype (12 * t + 24) b).2.1 && uO then 1 else 0 := by
  rw [ttype_hu]
  by_cases hu : uO = true
  · subst hu
    simp only [eq_self_iff_true, and_true, Bool.and_true]
    by_cases h1 : ∃ v ∈ b, v.val = 1
    · obtain ⟨v, hv, hv1⟩ := h1
      have : b.filter (fun w => w.val = 1) = {v} := by
        ext w
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨-, h⟩; exact Fin.ext (h.trans hv1.symm)
        · rintro rfl; exact ⟨hv, hv1⟩
      rw [this, card_singleton, if_pos]
      simp only [decide_eq_true_eq, Multiset.mem_map]
      exact ⟨v, hv, hv1⟩
    · push Not at h1
      rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun v hv => h1 v hv), if_neg]
      simp only [decide_eq_true_eq, Multiset.mem_map, not_exists, not_and]
      exact fun v hv => h1 v hv
  · simp only [Bool.not_eq_true] at hu
    simp [hu]

/-- The `O`-labels of a triangle (not containing the anchor): the fixed part plus the dipole part. -/
theorem lab_count (t : ℕ) (b : Finset (Fin (12 * t + 24))) (h0 : ∀ v ∈ b, v.val ≠ 0) (uO : Bool)
    (S : Finset ℕ) {d : ℕ} (Z : Finset (Fin d)) (o : Fin d → Bool) :
    (b.filter fun v => labL uO S Z o v = 1).card =
      fixO (ttype (12 * t + 24) b) S uO + (b.filter fun v => 8 ≤ v.val ∧ sideV Z o v.val = true).card := by
  unfold fixO
  rw [card_sv, ← card_u t b uO]
  simp only [card_filter]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun v hv => ?_
  have hv0 := h0 v hv
  have F21 : ((2 : Fin 3) = 1) = False := by decide
  unfold labL sideL
  by_cases a : v.val = 1
  · cases uO <;> simp [a, F21]
  · by_cases c : v.val < 8
    · have h2 : 2 ≤ v.val := by omega
      have h8 : ¬ 8 ≤ v.val := by omega
      by_cases e : pidx v.val ∈ S <;> simp [hv0, a, c, h2, h8, e, F21]
    · have h8 : 8 ≤ v.val := by omega
      by_cases e : sideV Z o v.val = true <;> simp [hv0, a, c, h8, e, F21]

/-! ## The tripole mixture of one triangle -/

/-- The weighted state sum of one triangle: two-pair tripole states with weight `4`, the all-three
state with weight `8` (when `κ ≥ 3`). -/
def AVt {N : ℕ} (d κ : ℕ) (uO : Bool) (φ : ℕ → ℚ) (b : Finset (Fin N)) : ℚ :=
  4 * (∑ s ∈ St d (κ - 2), φ (b.filter fun v => labL uO Sa s.1 s.2 v = 1).card +
    ∑ s ∈ St d (κ - 2), φ (b.filter fun v => labL uO Sb s.1 s.2 v = 1).card +
    ∑ s ∈ St d (κ - 2), φ (b.filter fun v => labL uO Sc s.1 s.2 v = 1).card) +
  8 * (if 3 ≤ κ then ∑ s ∈ St d (κ - 3), φ (b.filter fun v => labL uO S3 s.1 s.2 v = 1).card else 0)

lemma choose_shift (d κ : ℕ) (h3 : 3 ≤ κ) (hκ : κ ≤ d + 3) :
    ((d.choose (κ - 3) : ℕ) : ℚ) * ((d : ℚ) - κ + 3) = (d.choose (κ - 2) : ℚ) * ((κ : ℚ) - 2) := by
  have e := Nat.choose_succ_right_eq d (κ - 3)
  rw [show κ - 3 + 1 = κ - 2 by omega] at e
  have e' : ((d.choose (κ - 2) * (κ - 2) : ℕ) : ℚ) = ((d.choose (κ - 3) * (d - (κ - 3)) : ℕ) : ℚ) := by
    exact_mod_cast e
  push_cast [Nat.cast_sub (show 2 ≤ κ by omega), Nat.cast_sub (show κ - 3 ≤ d by omega),
    Nat.cast_sub h3] at e'
  linarith

theorem avg_tri (t κ : ℕ) (hκ : 2 ≤ κ) (hκd : κ ≤ 3 * t + 7) (uO : Bool) (φ : ℕ → ℚ)
    (b : Finset (Fin (12 * t + 24))) (hb : b.card = 3) (h0 : ∀ v ∈ b, v.val ≠ 0)
    (hp : ∀ v ∈ b, ∀ w ∈ b, v ≠ w → 2 ≤ v.val → 2 ≤ w.val → pidx v.val ≠ pidx w.val) :
    (((3 * t + 4 : ℕ) : ℚ) - κ + 3) * AVt (3 * t + 4) κ uO φ b =
      ((3 * t + 4).choose (κ - 2) : ℚ) * 2 ^ (3 * t + 4) *
        Gk (ttype (12 * t + 24) b) uO ((3 * t + 4 : ℕ) : ℚ) κ φ := by
  have hS : ∀ (S : Finset ℕ) (κ' : ℕ), ∑ s ∈ St (3 * t + 4) κ',
      φ (b.filter fun v => labL uO S s.1 s.2 v = 1).card =
        ((3 * t + 4).choose κ' : ℚ) * 2 ^ (3 * t + 4) *
          innerS (ttype (12 * t + 24) b) S uO ((3 * t + 4 : ℕ) : ℚ) κ' φ := by
    intro S κ'
    simp only [lab_count t b h0]
    rw [dipSum t κ' (fun j => φ (fixO (ttype (12 * t + 24) b) S uO + j)) b hb hp]
    rw [← ttype_dd_sum, ← ttype_dd_card]
    rfl
  unfold AVt Gk
  rw [hS, hS, hS]
  have c2 : ((κ - 2 : ℕ) : ℚ) = (κ : ℚ) - 2 := by rw [Nat.cast_sub hκ]; push_cast; ring
  rw [c2]
  split_ifs with h3
  · rw [hS]
    have c3 : ((κ - 3 : ℕ) : ℚ) = (κ : ℚ) - 3 := by rw [Nat.cast_sub h3]; push_cast; ring
    rw [c3]
    have hc := choose_shift (3 * t + 4) κ h3 (by omega)
    linear_combination (8 * 2 ^ (3 * t + 4) *
      innerS (ttype (12 * t + 24) b) S3 uO ((3 * t + 4 : ℕ) : ℚ) ((κ : ℚ) - 3) φ) * hc
  · have : (κ : ℚ) = 2 := by
      have : κ = 2 := by omega
      exact_mod_cast this
    rw [this]
    ring

/-! ## Summing over the design by type -/

lemma sum_keys (L L' : List (Key × ℤ × ℤ × ℤ)) (T : ℤ) (G : Key → ℚ)
    (hL : ∀ e ∈ L', e.1 ∈ (L.map Prod.fst).toFinset) :
    ∑ k ∈ (L.map Prod.fst).toFinset,
        (((L'.map fun e => if e.1 = k then e.2.1 + e.2.2.1 * T + e.2.2.2 * T ^ 2 else 0).sum : ℤ) : ℚ) *
          G k =
      (L'.map fun e => ((val T e : ℤ) : ℚ) * G e.1).sum := by
  induction L' with
  | nil => simp
  | cons e L' ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, sum_add_distrib]
    rw [ih (fun e' he' => hL e' (List.mem_cons_of_mem _ he'))]
    congr 1
    have he := hL e List.mem_cons_self
    simp only [apply_ite (fun z : ℤ => (z : ℚ)), Int.cast_zero, ite_mul, zero_mul]
    rw [sum_ite_eq _ _ (fun k => (((e.2.1 + e.2.2.1 * T + e.2.2.2 * T ^ 2 : ℤ)) : ℚ) * G k), if_pos he]
    rfl

/-- The design sum of `G (type)` from the type counts of a table. -/
theorem sum_by_type {N : ℕ} (B : Finset (Finset (Fin N))) (L : List (Key × ℤ × ℤ × ℤ)) (T : ℤ)
    (hc : ∀ k, ((B.filter fun b => ttype N b = k).card : ℤ) = evalTab L T k) (G : Key → ℚ) :
    ∑ b ∈ B, G (ttype N b) = (L.map fun e => ((val T e : ℤ) : ℚ) * G e.1).sum := by
  set keys := (L.map Prod.fst).toFinset
  have hmap : ∀ b ∈ B, ttype N b ∈ keys := by
    intro b hb
    by_contra hk
    have h1 := hc (ttype N b)
    have h2 : evalTab L T (ttype N b) = 0 := by
      unfold evalTab
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
      rw [if_neg]
      intro h
      exact hk (List.mem_toFinset.2 (List.mem_map.2 ⟨e, he, h⟩))
    have h3 : 0 < (B.filter fun b' => ttype N b' = ttype N b).card :=
      card_pos.2 ⟨b, mem_filter.2 ⟨hb, rfl⟩⟩
    omega
  rw [← sum_fiberwise_of_maps_to hmap]
  have e : ∀ k ∈ keys, ∑ b ∈ B.filter (fun b => ttype N b = k), G (ttype N b) =
      ((evalTab L T k : ℤ) : ℚ) * G k := by
    intro k _
    rw [sum_congr rfl (g := fun _ => G k) (fun b hb => by rw [(mem_filter.1 hb).2]), sum_const,
      nsmul_eq_mul, ← hc k]
    push_cast; ring
  rw [sum_congr rfl e]
  exact sum_keys L L T G (fun e he => List.mem_toFinset.2 (List.mem_map.2 ⟨e, he, rfl⟩))

end Tuza32.Margin.C0

end
