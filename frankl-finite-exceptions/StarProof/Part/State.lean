module

public import StarProof.Slices.Dev
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

open Finset
namespace Parts
open StarProofLastStretch
open Slices
variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {V U P : Finset ℕ} {D : ι → Finset ℕ → Prop}
  {u l v w a : ℕ} {F : Finset ℕ → ℝ} {i : ι} {q τ : ℝ}

/-- mean plus barrier -/
noncomputable def pot (D : ι → Finset ℕ → Prop) (I : Finset ι) (V : Finset ℕ) (u : ℕ) (τ : ℝ) : ℝ :=
  avg V u (mn D I) + 0.9 * Gam D I V u τ

/-- the invariant -/
structure Inv (D : ι → Finset ℕ → Prop) (l u : ℕ) (I : Finset ι) (V : Finset ℕ) (τ : ℝ) : Prop where
  hI : I.card = l
  hV : V.card = l * u
  inc : ∀ i ∈ I, Inc V (ms D i)
  tau : 0.60 ≤ τ
  I1 : pot D I V u τ ≤ 0.02 + 0.24/((l:ℝ)-1)
  I2 : 20 * pot D I V u τ ≤ 1 - ld V u (mn D I)
  I3 : τ + 4 * pot D I V u τ ≤ 0.708

/-- the rate `1/l` -/
structure Rate (l : ℕ) (q : ℝ) : Prop where
  hl : 37 ≤ l
  hq : q = 1 / (l:ℝ)

namespace Rate
variable (r : Rate l q)
include r
theorem lR : (37:ℝ) ≤ l := by exact_mod_cast r.hl
theorem lpos : (0:ℝ) < l := by linarith [r.lR]
theorem q0 : 0 < q := by rw [r.hq]; exact one_div_pos.mpr r.lpos
theorem lq : (l:ℝ) * q = 1 := by rw [r.hq]; exact mul_one_div_cancel r.lpos.ne'
theorem q_small : q ≤ 1/37 := by have h1 := mul_le_mul_of_nonneg_right r.lR r.q0.le; have := r.lq; linarith
theorem of_dev {X Y : ℝ} (h : (((l+1:ℕ):ℝ) - 1) ^ 2 * X ≤ Y) : X ≤ q ^ 2 * Y := by
  have e : (((l+1:ℕ):ℝ)) - 1 = l := by push_cast; ring
  rw [e] at h
  have := div_sq_le r.lpos h
  rw [r.hq]; linarith
end Rate

/-! ### variance after one removal -/
section
variable (r : Rate l q) (g : Gr V (l+1) u v w) (bounds : UnitBounds F)
include r g bounds

theorem dev0 : avg V u (fun P => (avg (V \ P) u F - avg V u F)^2) ≤ q^2 * (avg V u F - avg V u F ^ 2) := by
  have := g.big; have := g.hu
  refine r.of_dev (dev (by omega) (by omega) ?_ bounds)
  rw [g.cR]; exact le_of_eq (by ring)

theorem dev1 : avg (V.erase v) (u-1) (fun P => (avg (V \ insert v P) u F - avg (V.erase v) u F)^2) ≤
      q^2 * (avg (V.erase v) u F - avg (V.erase v) u F ^ 2) := by
  exact r.of_dev (g.dev1 bounds)

end

/-! ### the average without one index -/
section
variable (r : Rate l q) (hi : i ∈ I) (hI : I.card = l + 1)
include r hi hI

theorem mn_erase (P : Finset ℕ) : mn D (I.erase i) P = mn D I P + q * (mn D I P - ms D i P) := by
  have h := mean_omit hi (by rw [hI]; have := r.hl; omega) (fun j => ms D j P)
  unfold mn
  rw [h, hI, r.hq]; push_cast
  rw [add_sub_cancel_right]; ring

theorem avg_mn_erase : avg U a (mn D (I.erase i)) =
    avg U a (mn D I) + q * (avg U a (mn D I) - avg U a (ms D i)) := by
  rw [avg_congr (g := fun P => mn D I P + q * (mn D I P - ms D i P)) fun P _ _ => mn_erase r hi hI P,
    avg_add, avg_mul_left, avg_sub]

theorem sum_erase_mn : ∑ j ∈ I.erase i, avg U a (ms D j) = l * avg U a (mn D (I.erase i)) := by
  have h1 : (I.erase i).card = l := by rw [card_erase_of_mem hi, hI]; rfl
  rw [avg_mn, h1, mul_div_cancel₀ _ r.lpos.ne']
end

theorem sum_mn (r : Rate l q) (hI : I.card = l + 1) :
    ∑ j ∈ I, avg U a (ms D j) = (l + 1) * avg U a (mn D I) := by
  rw [avg_mn, hI]; push_cast
  rw [mul_div_cancel₀ _ (by have := r.lpos; positivity)]

/-! ### the invariant at one step -/
theorem mn_avg0 : 0 ≤ avg U a (mn D I) := avg_nonneg fun P _ _ => mn_nonneg P
theorem mean_le_pot : avg V u (mn D I) ≤ pot D I V u τ := by
  unfold pot; linarith [Gam_nonneg (D := D) (I := I) (V := V) (u := u) (τ := τ)]

theorem Inv.gr (h : Inv D (l+1) u I V τ) (r : Rate l q) (hu : 1 ≤ u) :
    Gr V (l+1) u (top V) (top (V.erase (top V))) :=
  { two (by rw [h.hV]; have := r.hl; nlinarith) with hu := hu, hl := by have := r.hl; omega, hV := h.hV }

section
variable (h : Inv D (l+1) u I V τ) (r : Rate l q)
include h r

theorem Inv.I1' : pot D I V u τ ≤ 0.02 + 0.24 * q := by
  have h1 := h.I1
  push_cast at h1
  rw [add_sub_cancel_right] at h1
  rw [r.hq, mul_one_div]; exact h1

theorem Inv.pot_lt : pot D I V u τ ≤ 0.027 := by
  have h1 := h.I1' r
  have := r.q_small
  norm_num at *; linarith

omit h in
theorem next_bound : 0.02 + 0.24 * q + 0.24 * q ^ 2 ≤ 0.02 + 0.24/((l:ℝ)-1) ∧ 0.02 + 0.24/((l:ℝ)-1) ≤ 0.027 := by
  have hl := r.lR; have hq := r.q0
  constructor
  · have : 0.24 * q + 0.24 * q ^ 2 ≤ 0.24 / ((l:ℝ) - 1) := by
      rw [le_div_iff₀ (by linarith)]
      have e : (0.24 * q + 0.24 * q ^ 2) * ((l:ℝ) - 1) = 0.24 * (l * q) + 0.24 * q * (l * q) - 0.24 * q - 0.24 * q ^ 2 := by ring
      rw [e, r.lq]; nlinarith [sq_nonneg q]
    linarith
  · have : 0.24 / ((l:ℝ) - 1) ≤ 0.24 / 36 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    norm_num at *; linarith

theorem Inv.i1_next {x : ℝ} (hx : x ≤ pot D I V u τ + 0.24 * q ^ 2) : x ≤ 0.02 + 0.24/((l:ℝ)-1) := by
  have := h.I1' r; have := (next_bound r).1; linarith

theorem Inv.mean_lt : avg V u (mn D I) ≤ 0.027 := mean_le_pot.trans (h.pot_lt r)

omit r in
theorem Inv.row_lt (hi : i ∈ I) : avg V u (ms D i) ≤ 0.778 := by
  have h2 := h.I3
  have h0 : 0 ≤ avg V u (mn D I) := mn_avg0
  unfold pot at h2
  have h3 : (max (avg V u (ms D i) - τ) 0) ^ 2 ≤ Gam D I V u τ :=
    single_le_sum (f := fun i => (max (avg V u (ms D i) - τ) 0) ^ 2) (fun i _ => sq_nonneg _) hi
  have h4 := le_max_left (avg V u (ms D i) - τ) 0
  set y := max (avg V u (ms D i) - τ) 0
  norm_num at *; nlinarith [sq_nonneg (y - 5/36)]

omit r in
/-- `20 h ≤ α` -/
theorem Inv.twenty : 20 * avg V u (mn D I) ≤ 1 - ld V u (mn D I) := by
  have h2 := h.I2
  have := mean_le_pot (D := D) (I := I) (V := V) (u := u) (τ := τ)
  linarith

omit r in
/-- the step from `l+1` to `l` families -/
theorem Inv.next (hi : i ∈ I) (hP : P ⊆ V) (hc : P.card = u) (hD : D i P) {τ' : ℝ} (ht : 0.60 ≤ τ')
    (h1 : pot D (I.erase i) (V \ P) u τ' ≤ 0.02 + 0.24/((l:ℝ)-1))
    (h2 : 20 * pot D (I.erase i) (V \ P) u τ' ≤ 1 - ld (V \ P) u (mn D (I.erase i)))
    (h3 : τ' + 4 * pot D (I.erase i) (V \ P) u τ' ≤ 0.708) :
    ∃ i ∈ I, ∃ P ⊆ V, P.card = u ∧ D i P ∧ ∃ τ', Inv D l u (I.erase i) (V \ P) τ' :=
  ⟨i, hi, P, hP, hc, hD, τ',
  { hI := by rw [card_erase_of_mem hi, h.hI]; rfl
    hV := by rw [card_sdiff_of_subset hP, hc, h.hV, Nat.add_mul, one_mul, Nat.add_sub_cancel]
    inc := fun j hj => (h.inc j (mem_of_mem_erase hj)).mono sdiff_subset
    tau := ht
    I1 := h1
    I2 := h2
    I3 := h3 }⟩

/-- the step with the barrier reset to `.60` -/
theorem Inv.reset (hi : i ∈ I) (hP : P ⊆ V) (hc : P.card = u) (hD : D i P)
    (h1 : ∀ j ∈ I.erase i, avg (V \ P) u (ms D j) ≤ 0.60)
    (h2 : avg (V \ P) u (mn D (I.erase i)) ≤ avg V u (mn D I) + 0.24 * q ^ 2)
    (h3 : 20 * avg (V \ P) u (mn D (I.erase i)) ≤ 1 - ld (V \ P) u (mn D (I.erase i))) :
    ∃ i ∈ I, ∃ P ⊆ V, P.card = u ∧ D i P ∧ ∃ τ', Inv D l u (I.erase i) (V \ P) τ' := by
  have e : pot D (I.erase i) (V \ P) u 0.60 = avg (V \ P) u (mn D (I.erase i)) := by
    have : Gam D (I.erase i) (V \ P) u 0.60 = 0 := by
      refine sum_eq_zero fun j hj => ?_
      rw [max_eq_right (by linarith [h1 j hj])]; norm_num
    rw [pot, this, mul_zero, add_zero]
  have h4 := h.i1_next r (h2.trans (add_le_add mean_le_pot le_rfl))
  refine h.next hi hP hc hD le_rfl (e ▸ h4) (e ▸ h3) ?_
  rw [e]
  have := (next_bound r).2
  norm_num at *; linarith
end

/-- the mean of the last point without the index `i` -/
theorem ld_erase (r : Rate l q) (hi : i ∈ I) (hI : I.card = l + 1) :
    ld V u (mn D (I.erase i)) = ld V u (mn D I) + q * (ld V u (mn D I) - ld V u (ms D i)) := by
  unfold ld
  rw [avg_congr (g := fun P => mn D I (insert (top V) P) + q * (mn D I (insert (top V) P) - ms D i (insert (top V) P)))
    fun P _ _ => mn_erase r hi hI _, avg_add, avg_mul_left, avg_sub]

end Parts
