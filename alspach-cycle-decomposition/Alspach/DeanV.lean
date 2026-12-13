module

public import Alspach.Dean
public import Alspach.BFMOdd
public import Alspach.Check
public import Alspach.Multiplier
public import Alspach.DeanX2

@[expose] public section

/-!
# Dean 2006 (V Theorem 89) as V uses it (part 2)

V Theorem 89 implies that for three distinct canonical differences `a, b, c ∈ [1, ⌊(n-1)/2⌋]`,
one of which is a unit modulo `n`, the circulant `⟨{a, b, c}⟩_n` decomposes into three Hamilton
cycles.

* `ham_unit`: `⟨{a}⟩_n` is one Hamilton cycle when `a` is a unit.
* `dean_gcd`: **unconditional** when `a` is a unit and `gcd(b, c, n) = 1` (Dean's `x = 1`):
  `⟨{a}⟩_n` plus the BFM decomposition of `⟨{b, c}⟩_n` (`Alspach.bfm`).
* `dean_V90`: **unconditional**, the triple of V Lemma 90 (n odd, h odd ≥ 3).
* `dean_normal`, `dean_unit`: the reduction of V's general form to Dean's normal form
  `⟨{1, px, qx}⟩_{mx}` (unit multiplier, sign normalisation), proved in full; `x` is the gcd of
  the other two differences and `n` (`gcd_eq_of_cong`). The cases `x = 1` (`dean_gcd`) and `x = 2`
  (`DeanX2.x2`) are unconditional. For `x ≥ 3`, `dean_normal` assumes `WPathLemma` (Dean
  Lemma 2.2) and `Lemma32` (Dean Lemma 3.2): it uses `Lemma32` for the exceptional base and
  `WPathLemma` with `Dean.lift_of_data` otherwise.
* `dean_le2`: **unconditional** V Theorem 89 when `gcd(b, c, n) ≤ 2` (`a` the unit).
* `dean_V91`: **unconditional**, the triple of V Lemma 91 (`n ≡ 0 mod 4`, `h` odd ≥ 3; `x = 2`).
-/

namespace Alspach
namespace DeanV

open Finset

section Basic
variable {n : ℕ} [NeZero n]

/-- Two canonical differences that agree up to sign are equal. -/
theorem pm_inj {s t : ℕ} (hs : 1 ≤ s) (hs2 : 2 * s < n) (ht : 1 ≤ t) (ht2 : 2 * t < n)
    (h : (s : ZMod n) = t ∨ (s : ZMod n) = -(t : ZMod n)) : s = t := by
  rcases h with h | h
  · exact eq_of_natCast_eq (by omega) (by omega) h
  · have h2 : ((s + t : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
      push_cast; rw [h]; ring
    have := eq_of_natCast_eq (n := n) (by omega) (by omega) h2
    omega

/-- The Hamilton cycle `0, 1, ..., n - 1` of `⟨{1}⟩_n`. -/
def onePath (n : ℕ) : List (ZMod n) := (List.range n).map (fun i : ℕ => (i : ZMod n))

theorem onePath_length : (onePath n).length = n := by simp [onePath]

theorem onePath_getElem (i : ℕ) (hi : i < (onePath n).length) :
    (onePath n)[i] = (i : ZMod n) := by
  simp [onePath]

theorem onePath_cycle (hn : 3 ≤ n) : IsCycleList (onePath n) := by
  refine ⟨?_, by rw [onePath_length]; exact hn⟩
  unfold onePath
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj h
  rw [List.mem_range] at hi hj
  exact eq_of_natCast_eq hi hj h

theorem onePath_edges (hn : 3 ≤ n) : (cycleEdges (onePath n)).toFinset = circulant n {1} := by
  have h10 : (1 : ZMod n) ≠ 0 := by
    intro h
    have : ((1 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by simpa using h
    have := eq_of_natCast_eq (n := n) (by omega) (by omega) this
    omega
  ext e
  rw [List.mem_toFinset, mem_cycleEdges, mem_circulant]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < n := by rwa [onePath_length] at hi
    simp only [onePath_getElem, onePath_length, ZMod.natCast_mod]
    refine ⟨?_, (i : ZMod n), 1, Finset.mem_singleton_self _, by push_cast; rfl⟩
    rw [Sym2.mk_isDiag_iff]
    intro h
    apply h10
    have : (i : ZMod n) + 1 = i + 0 := by push_cast at h; rw [add_zero]; exact h.symm
    exact add_left_cancel this
  · rintro ⟨-, y, s, hs, rfl⟩
    rw [Finset.mem_singleton] at hs
    subst hs
    refine ⟨y.val, by rw [onePath_length]; exact ZMod.val_lt y, ?_⟩
    simp only [onePath_getElem, onePath_length, ZMod.natCast_mod]
    push_cast
    rw [ZMod.natCast_zmod_val]

/-- `⟨{a}⟩_n` is one Hamilton cycle when `a` is a unit. -/
theorem ham_unit {a : ℕ} (hn : 3 ≤ n) (ha : a < n) (hu : Nat.Coprime a n) :
    ∃ l : List (ZMod n), IsDecomp (circulant n {a}) [l] ∧ l.length = n := by
  have h1 : IsDecomp (circulant n {1}) [onePath n] := by
    rw [← onePath_edges hn]; exact isDecomp_single (onePath_cycle hn)
  have h2 := h1.mul (ZMod.unitOfCoprime a hu)
  have hS : mulDiffs ((ZMod.unitOfCoprime a hu : (ZMod n)ˣ) : ZMod n) {1} = {a} := by
    rw [mulDiffs, Finset.image_singleton, ZMod.coe_unitOfCoprime, Nat.cast_one, mul_one,
      ZMod.val_natCast, Nat.mod_eq_of_lt ha]
  rw [hS] at h2
  refine ⟨(onePath n).map (fun x => ((ZMod.unitOfCoprime a hu : (ZMod n)ˣ) : ZMod n) * x),
    by simpa only [List.map_cons, List.map_nil] using h2, by simp [onePath_length]⟩

/-- **Dean's case `x = 1`, unconditional**: `a` a unit and `gcd(b, c, n) = 1`. -/
theorem dean_gcd {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha2 : 2 * a < n) (hb2 : 2 * b < n) (hc2 : 2 * c < n)
    (hu : Nat.Coprime a n) (hx : Nat.gcd (Nat.gcd b c) n = 1) :
    ∃ cs : List (List (ZMod n)), IsDecomp (circulant n {a, b, c}) cs ∧
      cs.map List.length = [n, n, n] := by
  have hn : 3 ≤ n := by omega
  obtain ⟨l, hl, hll⟩ := ham_unit hn (by omega) hu
  obtain ⟨H1, H2, hH, h1, h2⟩ := bfm hb hc hbc hb2 hc2 hx
  have hd : Disjoint (circulant n {a}) (circulant n {b, c}) := by
    refine disjoint_circulant ?_ ?_ ?_
    · simp [hab, hac]
    · intro s hs; rw [Finset.mem_singleton] at hs; subst hs; omega
    · intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> omega
  have := hl.append hH hd
  rw [← circulant_union, ← Finset.insert_eq] at this
  exact ⟨[l] ++ [H1, H2], this, by simp [hll, h1, h2]⟩

end Basic

/-- **V Lemma 90's use of Theorem 89, unconditional**: for `n` odd and `h` odd with
`3 ≤ h ≤ (n-3)/2`, `⟨{(n-1)/2 - h, (n-1)/2 - h + 2, (n-1)/2}⟩_n` is three Hamilton cycles. -/
theorem dean_V90 {n h : ℕ} [NeZero n] (hn : n % 2 = 1) (hh : h % 2 = 1) (h3 : 3 ≤ h)
    (hle : 2 * h + 3 ≤ n) :
    ∃ cs : List (List (ZMod n)),
      IsDecomp (circulant n {(n - 1) / 2 - h, (n - 1) / 2 - h + 2, (n - 1) / 2}) cs ∧
        cs.map List.length = [n, n, n] := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 1 + 2 * k := ⟨n / 2, by omega⟩
  have hk : (1 + 2 * k - 1) / 2 = k := by omega
  rw [hk]
  have hu : Nat.Coprime k (1 + 2 * k) :=
    (Nat.coprime_add_mul_right_right k 1 2).2 (Nat.coprime_one_right k)
  have hx : Nat.gcd (Nat.gcd (k - h) (k - h + 2)) (1 + 2 * k) = 1 := by
    set g := Nat.gcd (Nat.gcd (k - h) (k - h + 2)) (1 + 2 * k) with hg
    have h1 : g ∣ k - h := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    have h2 : g ∣ k - h + 2 := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    have h3' : g ∣ 1 + 2 * k := Nat.gcd_dvd_right _ _
    have h4 : g ∣ 2 := (Nat.dvd_add_right h1).1 h2
    have h5 : g ≤ 2 := Nat.le_of_dvd (by omega) h4
    have h6 : g ≠ 0 := by
      intro h0; rw [h0, zero_dvd_iff] at h3'; omega
    have h7 : g ≠ 2 := by
      intro h0; rw [h0] at h3'; omega
    omega
  have hs : ({k - h, k - h + 2, k} : Finset ℕ) = {k, k - h, k - h + 2} := by
    ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [hs]
  exact dean_gcd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hu hx

/-! ## The reduction to Dean's normal form -/

/-- **Dean Lemma 2.2** in the form `Dean.lift` uses: every connected `⟨{p, q}⟩_m`,
`0 < p < q < m/2`, other than `⟨{1, 2}⟩_6`, has a Hamilton decomposition with a W-path
(`Dean.Data`, W-path translated to centre `q`). NOT PROVED here; a hypothesis of
`dean_unit`. -/
def WPathLemma : Prop :=
  ∀ (m p q : ℕ) [NeZero m], 0 < p → p < q → 2 * q < m → Nat.gcd (Nat.gcd p q) m = 1 →
    ¬ (m = 6 ∧ p = 1 ∧ q = 2) → ∃ H1 : Finset (Sym2 (ZMod m)), Dean.Data m p q H1

/-- **Dean Lemma 3.2** for `x ≥ 3` (`x = 2` is `DeanX2.x2`). NOT PROVED here; a hypothesis of
`dean_unit`, used only when `gcd(b, c, n) ≥ 3`. -/
def Lemma32 : Prop :=
  ∀ (x : ℕ) [NeZero (6 * x)], 3 ≤ x → ∃ cs : List (List (ZMod (6 * x))),
    IsDecomp (circulant (6 * x) {1, 1 * x, 2 * x}) cs ∧ cs.map List.length = [6 * x, 6 * x, 6 * x]

section Reduction
variable {n : ℕ} [NeZero n]

/-- Dean's normal form `⟨{1, B, C}⟩_n`, `2 ≤ B < C < n/2`. -/
theorem dean_normal {B C : ℕ} (hB : 2 ≤ B) (hBC : B < C) (hC2 : 2 * C < n)
    (hR : 3 ≤ Nat.gcd (Nat.gcd B C) n → WPathLemma ∧ Lemma32) :
    ∃ cs : List (List (ZMod n)), IsDecomp (circulant n {1, B, C}) cs ∧
      cs.map List.length = [n, n, n] := by
  by_cases hx1 : Nat.gcd (Nat.gcd B C) n = 1
  · exact dean_gcd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) hC2 (Nat.coprime_one_left n) hx1
  obtain ⟨x, hxdef⟩ : ∃ x, x = Nat.gcd (Nat.gcd B C) n := ⟨_, rfl⟩
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hx0 : 0 < x := by rw [hxdef]; exact Nat.gcd_pos_of_pos_right _ hn0
  have hx2 : 2 ≤ x := by rw [← hxdef] at hx1; omega
  obtain ⟨m, hm⟩ : x ∣ n := by rw [hxdef]; exact Nat.gcd_dvd_right _ _
  obtain ⟨p, hp⟩ : x ∣ B := by
    rw [hxdef]; exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  obtain ⟨q, hq⟩ : x ∣ C := by
    rw [hxdef]; exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  rw [Nat.mul_comm] at hm hp hq
  subst hm hp hq
  have hg : Nat.gcd (Nat.gcd p q) m = 1 := by
    rw [Nat.gcd_mul_right, Nat.gcd_mul_right] at hxdef
    have : x * 1 = x * Nat.gcd (Nat.gcd p q) m := by rw [mul_one, mul_comm x]; exact hxdef
    exact (Nat.eq_of_mul_eq_mul_left hx0 this).symm
  have hm0 : m ≠ 0 := by rintro rfl; simp at hn0
  haveI : NeZero m := ⟨hm0⟩
  haveI : NeZero x := ⟨by omega⟩
  have hp0 : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · rw [h] at hB; simp at hB
    · exact h
  have hpq : p < q := Nat.lt_of_mul_lt_mul_right hBC
  have hqm : 2 * q < m := by
    have : (2 * q) * x < m * x := by rw [mul_assoc]; exact hC2
    exact Nat.lt_of_mul_lt_mul_right this
  by_cases hxe2 : x = 2
  · subst hxe2
    exact DeanX2.x2 hp0 hpq hqm hg
  obtain ⟨hW, h32⟩ := hR (by rw [← hxdef]; omega)
  by_cases hex : m = 6 ∧ p = 1 ∧ q = 2
  · obtain ⟨rfl, rfl, rfl⟩ := hex
    exact h32 x (by omega)
  · obtain ⟨H1, hd⟩ := hW m p q hp0 hpq hqm hg hex
    exact Dean.lift_of_data ⟨hp0, hpq, hqm, fun h => by omega⟩ hd

/-- `d ∣ B` when `B ≡ W b (mod n)`, `d ∣ b` and `d ∣ n`. -/
theorem dvd_of_cong {B b d W : ℕ} (hB : B < n) (h : (B : ZMod n) = ((W * b : ℕ) : ZMod n))
    (hd : d ∣ b) (hdn : d ∣ n) : d ∣ B := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hB] at h
  rw [h, Nat.dvd_mod_iff hdn]
  exact Dvd.dvd.mul_left hd W

theorem unit_cong (w : (ZMod n)ˣ) {B b : ℕ}
    (h : (B : ZMod n) = (w : ZMod n) * b ∨ (B : ZMod n) = -((w : ZMod n) * b)) :
    ∃ W : ℕ, (B : ZMod n) = ((W * b : ℕ) : ZMod n) := by
  rcases h with h | h
  · exact ⟨(w : ZMod n).val, by rw [Nat.cast_mul, ZMod.natCast_zmod_val]; exact h⟩
  · exact ⟨(-(w : ZMod n)).val, by rw [Nat.cast_mul, ZMod.natCast_zmod_val, neg_mul]; exact h⟩

/-- A unit multiplier (up to sign) keeps `gcd(b, c, n)`. -/
theorem gcd_eq_of_cong {b c B C : ℕ} (hb : b < n) (hc : c < n) (hB : B < n) (hC : C < n)
    (h1 : ∃ W, (B : ZMod n) = ((W * b : ℕ) : ZMod n))
    (h2 : ∃ W, (C : ZMod n) = ((W * c : ℕ) : ZMod n))
    (h3 : ∃ W, (b : ZMod n) = ((W * B : ℕ) : ZMod n))
    (h4 : ∃ W, (c : ZMod n) = ((W * C : ℕ) : ZMod n)) :
    Nat.gcd (Nat.gcd B C) n = Nat.gcd (Nat.gcd b c) n := by
  obtain ⟨W1, h1⟩ := h1
  obtain ⟨W2, h2⟩ := h2
  obtain ⟨W3, h3⟩ := h3
  obtain ⟨W4, h4⟩ := h4
  apply Nat.dvd_antisymm
  · have dB : Nat.gcd (Nat.gcd B C) n ∣ B := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    have dC : Nat.gcd (Nat.gcd B C) n ∣ C := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    have dn : Nat.gcd (Nat.gcd B C) n ∣ n := Nat.gcd_dvd_right _ _
    exact Nat.dvd_gcd (Nat.dvd_gcd (dvd_of_cong hb h3 dB dn) (dvd_of_cong hc h4 dC dn)) dn
  · have db : Nat.gcd (Nat.gcd b c) n ∣ b := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    have dc : Nat.gcd (Nat.gcd b c) n ∣ c := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    have dn : Nat.gcd (Nat.gcd b c) n ∣ n := Nat.gcd_dvd_right _ _
    exact Nat.dvd_gcd (Nat.dvd_gcd (dvd_of_cong hB h1 db dn) (dvd_of_cong hC h2 dc dn)) dn

/-- The canonical representative in `[1, n/2)` of `± u b`. -/
theorem norm_rep (u : (ZMod n)ˣ) {b : ℕ} (hb : 1 ≤ b) (hb2 : 2 * b < n) :
    ∃ B : ℕ, 1 ≤ B ∧ 2 * B < n ∧
      ((B : ZMod n) = (u : ZMod n) * b ∨ (B : ZMod n) = -((u : ZMod n) * b)) := by
  obtain ⟨y, hy⟩ : ∃ y, y = (u : ZMod n) * b := ⟨_, rfl⟩
  rw [← hy]
  have hy0 : y ≠ 0 := by
    intro h0
    have hb0 : (b : ZMod n) = ((0 : ℕ) : ZMod n) := by
      rw [← Units.inv_mul_cancel_left u (b : ZMod n), ← hy, h0, mul_zero, Nat.cast_zero]
    have := eq_of_natCast_eq (n := n) (by omega) (by omega) hb0
    omega
  have h2y : y + y ≠ 0 := by
    intro h0
    have hb0 : ((b + b : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
      push_cast
      rw [← Units.inv_mul_cancel_left u (b : ZMod n), ← hy, ← mul_add, h0, mul_zero]
    have := eq_of_natCast_eq (n := n) (by omega) (by omega) hb0
    omega
  have hv := ZMod.val_lt y
  have hv0 : y.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
  by_cases h : 2 * y.val < n
  · exact ⟨y.val, by omega, h, Or.inl (ZMod.natCast_zmod_val y)⟩
  · have hne : 2 * y.val ≠ n := by
      intro he
      apply h2y
      have h3 : ((y.val + y.val : ℕ) : ZMod n) = 0 := by
        rw [show y.val + y.val = n by omega, ZMod.natCast_self]
      push_cast at h3
      rwa [ZMod.natCast_zmod_val] at h3
    refine ⟨n - y.val, by omega, by omega, Or.inr ?_⟩
    rw [Nat.cast_sub hv.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]

/-- V Theorem 89 with `a` a unit, conditional on the two remaining inputs when `gcd(b, c, n) ≥ 3`. -/
theorem dean_unit {a b c : ℕ} (hR : 3 ≤ Nat.gcd (Nat.gcd b c) n → WPathLemma ∧ Lemma32)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha2 : 2 * a < n) (hb2 : 2 * b < n)
    (hc2 : 2 * c < n) (hu : Nat.Coprime a n) :
    ∃ cs : List (List (ZMod n)), IsDecomp (circulant n {a, b, c}) cs ∧
      cs.map List.length = [n, n, n] := by
  obtain ⟨U, hUa⟩ : ∃ U : (ZMod n)ˣ, (U : ZMod n) = a :=
    ⟨ZMod.unitOfCoprime a hu, ZMod.coe_unitOfCoprime a hu⟩
  obtain ⟨B, hB1, hB2, hBe⟩ := norm_rep U⁻¹ hb hb2
  obtain ⟨C, hC1, hC2, hCe⟩ := norm_rep U⁻¹ hc hc2
  have key : ∀ t T : ℕ, ((T : ZMod n) = ((U⁻¹ : (ZMod n)ˣ) : ZMod n) * t ∨
      (T : ZMod n) = -(((U⁻¹ : (ZMod n)ˣ) : ZMod n) * t)) →
      ((U : ZMod n) * T = t ∨ (U : ZMod n) * T = -(t : ZMod n)) := by
    intro t T h
    rcases h with h | h
    · left; rw [h, Units.mul_inv_cancel_left]
    · right; rw [h, mul_neg, Units.mul_inv_cancel_left]
  have kB := key b B hBe
  have kC := key c C hCe
  have pm2 : ∀ {s t : ℕ}, 1 ≤ s → 2 * s < n → 1 ≤ t → 2 * t < n → s ≠ t → ∀ z : ZMod n,
      (z = s ∨ z = -(s : ZMod n)) → (z = t ∨ z = -(t : ZMod n)) → False := by
    intro s t hs hs2 ht ht2 hst z h1 h2
    apply hst
    apply pm_inj hs hs2 ht ht2
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr h2
    · exact Or.inr (by rw [← neg_neg (s : ZMod n), h2])
    · exact Or.inl (neg_injective h2)
  have hB1' : B ≠ 1 := by
    rintro rfl
    exact pm2 ha ha2 hb hb2 hab ((U : ZMod n) * ((1 : ℕ) : ZMod n))
      (Or.inl (by rw [Nat.cast_one, mul_one, hUa])) kB
  have hC1' : C ≠ 1 := by
    rintro rfl
    exact pm2 ha ha2 hc hc2 hac ((U : ZMod n) * ((1 : ℕ) : ZMod n))
      (Or.inl (by rw [Nat.cast_one, mul_one, hUa])) kC
  have hBC : B ≠ C := by
    rintro rfl
    exact pm2 hb hb2 hc hc2 hbc _ kB kC
  have hxeq : Nat.gcd (Nat.gcd B C) n = Nat.gcd (Nat.gcd b c) n := by
    have back : ∀ {t T : ℕ}, ((U : ZMod n) * T = t ∨ (U : ZMod n) * T = -(t : ZMod n)) →
        (t : ZMod n) = (U : ZMod n) * T ∨ (t : ZMod n) = -((U : ZMod n) * T) := by
      intro t T h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, neg_neg])
    exact gcd_eq_of_cong (by omega) (by omega) (by omega) (by omega) (unit_cong _ hBe)
      (unit_cong _ hCe) (unit_cong _ (back kB)) (unit_cong _ (back kC))
  have hnorm : ∃ cs : List (List (ZMod n)), IsDecomp (circulant n {1, B, C}) cs ∧
      cs.map List.length = [n, n, n] := by
    rcases Nat.lt_or_gt_of_ne hBC with h | h
    · exact dean_normal (by omega) h hC2 (fun h3 => hR (by rw [← hxeq]; exact h3))
    · have hs : ({1, B, C} : Finset ℕ) = {1, C, B} := by rw [Finset.pair_comm]
      rw [hs]
      exact dean_normal (by omega) h hB2 (fun h3 => hR (by rw [← hxeq, ← Nat.gcd_comm C B]; exact h3))
  obtain ⟨cs, hcs, hlen⟩ := hnorm
  have hmul := hcs.mul U
  have hcong : circulant n (mulDiffs (U : ZMod n) {1, B, C}) = circulant n {a, b, c} := by
    refine circulant_congr ?_ ?_
    · intro s hs
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hs
      rw [ZMod.natCast_zmod_val]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · exact ⟨a, by simp, Or.inl (by rw [Nat.cast_one, mul_one, hUa])⟩
      · refine ⟨b, by simp, ?_⟩
        rcases kB with h | h
        · exact Or.inl h.symm
        · exact Or.inr (by rw [h, neg_neg])
      · refine ⟨c, by simp, ?_⟩
        rcases kC with h | h
        · exact Or.inl h.symm
        · exact Or.inr (by rw [h, neg_neg])
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact ⟨((U : ZMod n) * ((1 : ℕ) : ZMod n)).val, Finset.mem_image_of_mem _ (by simp),
          Or.inl (by rw [ZMod.natCast_zmod_val, Nat.cast_one, mul_one, hUa])⟩
      · exact ⟨((U : ZMod n) * (B : ZMod n)).val, Finset.mem_image_of_mem _ (by simp),
          by rw [ZMod.natCast_zmod_val]; exact kB⟩
      · exact ⟨((U : ZMod n) * (C : ZMod n)).val, Finset.mem_image_of_mem _ (by simp),
          by rw [ZMod.natCast_zmod_val]; exact kC⟩
  rw [hcong] at hmul
  refine ⟨_, hmul, ?_⟩
  rw [List.map_map]
  simpa [Function.comp_def] using hlen

/-- **V Theorem 89, unconditional when `x ≤ 2`**: `a` a unit and `gcd(b, c, n) ≤ 2`. -/
theorem dean_le2 {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha2 : 2 * a < n) (hb2 : 2 * b < n) (hc2 : 2 * c < n) (hu : Nat.Coprime a n)
    (hx : Nat.gcd (Nat.gcd b c) n ≤ 2) :
    ∃ cs : List (List (ZMod n)), IsDecomp (circulant n {a, b, c}) cs ∧
      cs.map List.length = [n, n, n] :=
  dean_unit (fun h => absurd h (by omega)) ha hb hc hab hac hbc ha2 hb2 hc2 hu

end Reduction

/-- **V Lemma 91's use of Theorem 89, unconditional**: for `n ≡ 0 (mod 4)` and `h` odd with
`3 ≤ h ≤ (n-4)/2`, `⟨{n/2 - h - 1, n/2 - h + 1, (n-2)/2}⟩_n` is three Hamilton cycles
(Dean's case `x = 2`, `DeanX2.x2`; `n = 12, h = 3` is `⟨{2, 4, 5}⟩_12 ≅ ⟨{1, 2, 4}⟩_12`). -/
theorem dean_V91 {n h : ℕ} [NeZero n] (hn : n % 4 = 0) (hh : h % 2 = 1) (h3 : 3 ≤ h)
    (hle : 2 * h + 4 ≤ n) :
    ∃ cs : List (List (ZMod n)),
      IsDecomp (circulant n {n / 2 - h - 1, n / 2 - h + 1, (n - 2) / 2}) cs ∧
        cs.map List.length = [n, n, n] := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
  rw [show 2 * k / 2 = k by omega, show (2 * k - 2) / 2 = k - 1 by omega]
  have hu : Nat.Coprime (k - 1) (2 * k) := by
    have g1 : Nat.gcd (k - 1) (2 * k) ∣ k - 1 := Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd (k - 1) (2 * k) ∣ 2 * k := Nat.gcd_dvd_right _ _
    have g3 : Nat.gcd (k - 1) (2 * k) ∣ 2 * k - 2 * (k - 1) :=
      Nat.dvd_sub g2 (Dvd.dvd.mul_left g1 2)
    rw [show 2 * k - 2 * (k - 1) = 2 by omega] at g3
    rcases (Nat.dvd_prime Nat.prime_two).1 g3 with h1 | h1
    · exact h1
    · rw [h1] at g1; omega
  have hx : Nat.gcd (Nat.gcd (k - h - 1) (k - h + 1)) (2 * k) ≤ 2 := by
    have a1 : Nat.gcd (Nat.gcd (k - h - 1) (k - h + 1)) (2 * k) ∣ k - h - 1 :=
      (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    have a2 : Nat.gcd (Nat.gcd (k - h - 1) (k - h + 1)) (2 * k) ∣ k - h + 1 :=
      (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    have a3 := Nat.dvd_sub a2 a1
    rw [show k - h + 1 - (k - h - 1) = 2 by omega] at a3
    exact Nat.le_of_dvd (by norm_num) a3
  have hs : ({k - h - 1, k - h + 1, k - 1} : Finset ℕ) = {k - 1, k - h - 1, k - h + 1} := by
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> intro ht <;> omega
  rw [hs]
  exact dean_le2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hu hx

end DeanV
end Alspach
