module

public import Joined.LastStretch.Removal

@[expose] public section

/-! Tools on the layers of a finite ordered set. Copied from earlier work on this problem (`Slices.Tools`, `Slices.Dev`,
`Part.State`, `Part.Last`, `Part.CaseCRow`), there from earlier work on this problem The rate `1/l` now needs only `l ≥ 13`.
Only the parts used here are kept. -/
open Finset
namespace One31
open LastStretch hiding Inv dev cheb pot
variable {V U P W : Finset ℕ} {F : Finset ℕ → ℝ} {u l a b v w : ℕ} {q : ℝ}

theorem div_sq_le {c X Y : ℝ} (hc : 0 < c) (h : c^2 * X ≤ Y) : X ≤ Y * (1/c)^2 := by
  have : Y * (1/c)^2 = Y / c^2 := by field_simp
  rw [this, le_div_iff₀ (by positivity)]; linarith

theorem inc_lin {c : ℕ → ℝ} (h : ∀ x ∈ V, ∀ y ∈ V, x < y → c x ≤ c y) : Inc V (lin c) := by
  intro A hA x hx y hy hyA hxy
  unfold lin
  rw [sum_insert fun e => hyA (mem_of_mem_erase e), ← add_sum_erase _ _ hx]
  linarith [h x (hA hx) y hy hxy]

theorem inc_coef (hu : 1 ≤ u) (hV : u < V.card) (hF : Inc V F) : Inc V (lin (coef V u F)) := by
  refine inc_lin fun x hx y hy hxy => ?_
  have h1 : deg V u F x ≤ deg V u F y := deg_mono hF hx hy hxy (by omega)
  have h2 : (0:ℝ) < V.card - u := by
    have : (u:ℝ) < V.card := by exact_mod_cast hV
    linarith
  have h3 : (0:ℝ) ≤ V.card - 1 := by
    have : (1:ℝ) ≤ V.card := by exact_mod_cast (by omega : 1 ≤ V.card)
    linarith
  unfold coef
  gcongr

/-! ### indicators (copied from earlier work on this problem, `Stars.Color`) -/
open Classical in
/-- indicator -/
noncomputable def ind (A : Prop) : ℝ := if A then 1 else 0

theorem ind_nonneg (A : Prop) : 0 ≤ ind A := by unfold ind; split_ifs <;> norm_num
theorem ind_le (A : Prop) : ind A ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem ind_of {A : Prop} (h : A) : ind A = 1 := by unfold ind; rw [ite_eq_left h]
theorem ind_not {A : Prop} (h : ¬ A) : ind A = 0 := by unfold ind; rw [ite_eq_right h]
theorem of_ind {A : Prop} (h : 0 < ind A) : A := by
  by_contra hn; rw [ind_not hn] at h; exact lt_irrefl _ h

/-- some set gives a positive value -/
theorem exists_pos {f : Finset ℕ → ℝ} (h : 0 < avg V a f) : ∃ A ⊆ V, A.card = a ∧ 0 < f A := by
  by_contra hn
  push Not at hn
  have h1 : avg V a f ≤ avg V a (fun _ => 0) := avg_mono hn
  have h2 : avg V a (fun _ => (0:ℝ)) = 0 := by unfold avg; simp
  linarith

theorem avg_sq_le (hF0 : ∀ A, 0 ≤ F A) (hF1 : ∀ A, F A ≤ 1) : avg V a (fun A => F A ^ 2) ≤ avg V a F :=
  avg_mono fun A _ _ => by nlinarith [hF0 A, hF1 A]

theorem avg_var (h : a ≤ V.card) {X : Finset ℕ → ℝ} {m : ℝ} (hm : avg V a X = m) :
    avg V a (fun A => (X A - m) ^ 2) = avg V a (fun A => X A ^ 2) - m ^ 2 := by
  rw [avg_congr (g := fun A => X A ^ 2 - 2 * m * X A + m ^ 2) fun _ _ _ => by ring, avg_add, avg_sub,
    avg_mul_left, avg_const h]
  rw [hm]; ring

/-- how much a mean moves when a random set is removed: `LastStretch.dev` with `m - m²` -/
theorem dev (hab : a + b ≤ V.card) (haM : a < V.card) {c : ℝ}
    (hcab : c ^ 2 * (a * b) ≤ (V.card - a) * (V.card - b))
    (hF0 : ∀ A, 0 ≤ F A) (hF1 : ∀ A, F A ≤ 1) :
    c ^ 2 * avg V b (fun B => (avg (V \ B) a F - avg V a F) ^ 2) ≤ avg V a F - avg V a F ^ 2 := by
  have hm0 : 0 ≤ avg V a F := avg_nonneg fun A _ _ => hF0 A
  have hm1 : avg V a F ≤ 1 := avg_le haM.le fun A _ _ => hF1 A
  have hmm : 0 ≤ avg V a F - avg V a F ^ 2 := by nlinarith
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0; simp only [avg_zero, sub_self] at *
    rw [avg_congr (g := fun _ => 0) (by intros; ring), avg_const (by omega)]; simpa using hmm
  set m := avg V a F with hm
  have hn : Null1 V a (fun A => F A - m) := null1_of_avg haM.le (by rw [avg_sub, avg_const haM.le, hm, sub_self])
  have h1 := var_disj h0 hab haM _ hn
  have h2 : avg V a (fun A => (F A - m)^2) ≤ m - m ^ 2 := by
    rw [avg_var haM.le hm.symm]
    linarith [avg_sq_le (V := V) (a := a) hF0 hF1]
  have h3 : avg V b (fun B => avg (V \ B) a (fun A => F A - m) ^ 2) =
      avg V b (fun B => (avg (V \ B) a F - m) ^ 2) := by
    refine avg_congr fun B hB hc => ?_
    rw [avg_sub, avg_const (by rw [card_sdiff_of_subset hB, hc]; omega)]
  rw [h3] at h1
  set X := avg V b (fun B => (avg (V \ B) a F - m) ^ 2)
  have hX : 0 ≤ X := avg_nonneg fun _ _ _ => sq_nonneg _
  have ha' : (0:ℝ) < a := by exact_mod_cast h0
  have hab' : (a:ℝ) + b ≤ V.card := by exact_mod_cast hab
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    have : X = 0 := by
      have h4 : (0:ℝ) < V.card - a := by
        have : (a:ℝ) < V.card := by exact_mod_cast haM
        linarith
      have h5 : (0:ℝ) < V.card := by linarith
      simp only [Nat.cast_zero, sub_zero, mul_zero, zero_mul] at h1
      have h6 := mul_pos h5 h4
      nlinarith
    rw [this]; simpa using hmm
  · have hb' : (0:ℝ) < b := by exact_mod_cast hb
    have hp := mul_pos ha' hb'
    refine le_of_mul_le_mul_left ?_ hp
    calc (a:ℝ) * b * (c^2 * X) = c^2 * (a*b) * X := by ring
      _ ≤ (V.card - a) * (V.card - b) * X := by gcongr
      _ ≤ a * b * avg V a (fun A => (F A - m)^2) := by linarith
      _ ≤ _ := by gcongr

/-- conditioning on an event raises a mean by at most a multiple of the standard deviation -/
theorem cov (h : a ≤ V.card) {S X : Finset ℕ → ℝ} (hS : ∀ P, 0 ≤ S P) (hS1 : ∀ P, S P ≤ 1)
    (hX : avg V a X = 0) :
    avg V a (fun P => S P * X P) ^ 2 ≤ (avg V a S - avg V a S ^ 2) * avg V a (fun P => X P ^ 2) := by
  have e : avg V a (fun P => S P * X P) = avg V a (fun P => (S P - avg V a S) * X P) := by
    rw [avg_congr (f := fun P => (S P - avg V a S) * X P) (g := fun P => S P * X P - avg V a S * X P)
      (fun _ _ _ => by ring), avg_sub, avg_mul_left]
    rw [hX]; ring
  rw [e]
  refine avg_mul_sq.trans (mul_le_mul_of_nonneg_right ?_ (avg_nonneg fun _ _ _ => sq_nonneg _))
  rw [avg_var h rfl]
  linarith [avg_sq_le (V := V) (a := a) hS hS1]

/-- the mean missing degree of the last point does not increase when the last point is deleted -/
theorem ld_step (ha : 1 ≤ a) (hV : a + 1 ≤ V.card) (hF : Inc V F) : ld (V.erase (top V)) a F ≤ ld V a F := by
  have h := two (V := V) (by omega)
  set v := top V
  set w := top (V.erase v) with hw
  have hc1 := card_erase_add_one h.v_mem
  have hc2 := card_erase_add_one h.w_mem
  have hwV := mem_of_mem_erase h.w_mem
  have hle : ∀ A ⊆ (V.erase v).erase w, F (insert w A) ≤ F (insert v A) := by
    intro A hA
    have hwA : w ∉ A := fun e => (mem_erase.mp (hA e)).1 rfl
    have hvA : v ∉ A := fun e => (mem_erase.mp (mem_of_mem_erase (hA e))).1 rfl
    have := hF (insert w A) (insert_subset hwV (hA.trans ((erase_subset _ _).trans (erase_subset _ _))))
      w (mem_insert_self _ _) v h.v_mem (by rw [mem_insert]; exact fun e => e.elim h.wv.ne' hvA) h.wv
    rwa [erase_insert hwA] at this
  change avg ((V.erase v).erase w) (a-1) (fun A => F (insert w A)) ≤ avg (V.erase v) (a-1) (fun A => F (insert v A))
  rcases hu : a - 1 with _ | b
  · simpa [avg_zero] using hle ∅ (empty_subset _)
  · rw [avg_split h.w_mem (by omega)]
    have h5 : avg ((V.erase v).erase w) (b+1) (fun A => F (insert w A)) ≤
        avg ((V.erase v).erase w) b (fun A => F (insert v (insert w A))) := by
      have hi := hF.ins hwV
      have hm : ∀ x ∈ (V.erase v).erase w, x < v := fun x hx =>
        (h.w_top ▸ le_top (mem_of_mem_erase hx)).trans_lt h.wv
      have := inc_last (V := (V.erase v).erase w) (m := v) (a := b) hm
        (fun e => (mem_erase.mp (mem_of_mem_erase e)).1 rfl)
        (hi.mono (insert_subset (mem_erase.mpr ⟨h.wv.ne', h.v_mem⟩)
          (by rw [erase_right_comm]; exact erase_subset _ _))) (by omega)
      refine this.trans (le_of_eq (avg_congr fun A _ _ => by rw [insert_comm]))
    have h6 := avg_mono (V := (V.erase v).erase w) (a := b+1) fun A hA _ => hle A hA
    set q := ((b:ℝ)+1) / (V.erase v).card
    have q0 : 0 ≤ q := by positivity
    have q1 : q ≤ 1 := by
      simp only [q]
      rw [div_le_one (by exact_mod_cast (by omega : 0 < (V.erase v).card))]
      exact_mod_cast (by omega : b + 1 ≤ (V.erase v).card)
    have := mul_le_mul_of_nonneg_left h5 q0
    have := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ 1 - q)
    linarith

/-! ### the rate -/
/-- the rate `1/l` -/
structure Rate (l : ℕ) (q : ℝ) : Prop where
  hl : 13 ≤ l
  hq : q = 1 / (l:ℝ)

namespace Rate
variable (r : Rate l q)
include r
theorem lR : (13:ℝ) ≤ l := by exact_mod_cast r.hl
theorem lpos : (0:ℝ) < l := by linarith [r.lR]
theorem q0 : 0 < q := by rw [r.hq]; exact one_div_pos.mpr r.lpos
theorem lq : (l:ℝ) * q = 1 := by rw [r.hq]; exact mul_one_div_cancel r.lpos.ne'
theorem q_small : q ≤ 1/13 := by have h1 := mul_le_mul_of_nonneg_right r.lR r.q0.le; have := r.lq; linarith
theorem of_dev {X Y : ℝ} (h : (((l+1:ℕ):ℝ) - 1) ^ 2 * X ≤ Y) : X ≤ q ^ 2 * Y := by
  have e : (((l+1:ℕ):ℝ)) - 1 = l := by push_cast; ring
  rw [e] at h
  have := div_sq_le r.lpos h
  rw [r.hq]; linarith
end Rate

/-! ### variance after one removal -/
section
variable (r : Rate l q) (g : Gr V (l+1) u v w) (hF0 : ∀ A, 0 ≤ F A) (hF1 : ∀ A, F A ≤ 1)
include r g hF0 hF1

theorem dev0 : avg V u (fun P => (avg (V \ P) u F - avg V u F)^2) ≤ q^2 * (avg V u F - avg V u F ^ 2) := by
  have := g.big; have := g.hu
  refine r.of_dev (dev (by omega) (by omega) ?_ hF0 hF1)
  rw [g.cR]; exact le_of_eq (by ring)

theorem dev1 : avg (V.erase v) (u-1) (fun P => (avg (V \ insert v P) u F - avg (V.erase v) u F)^2) ≤
      q^2 * (avg (V.erase v) u F - avg (V.erase v) u F ^ 2) := by
  have h1 := g.big; have h2 := g.hu; have h3 := g.card1
  simp only [g.sd]
  refine r.of_dev (dev (by omega) (by omega) ?_ hF0 hF1)
  rw [g.c1, g.u1]
  have := g.uR; have := g.lR
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ (l+1:ℕ) - 1) (by linarith : (0:ℝ) ≤ u),
    mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ (l+1:ℕ) - 1) (by linarith : (0:ℝ) ≤ u)) (by linarith : (0:ℝ) ≤ (l+1:ℕ) - 2)]

end

end One31
