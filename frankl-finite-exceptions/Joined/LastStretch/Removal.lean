module

public import Joined.LastStretch.State

@[expose] public section

open Finset
namespace LastStretch
variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {V P : Finset ℕ} {D : ι → Finset ℕ → Prop}
  {u l a v w : ℕ} {F : Finset ℕ → ℝ} {i : ι}

/-- standing assumptions on the ground set -/
structure Gr (V : Finset ℕ) (l u v w : ℕ) : Prop extends Two V v w where
  hu : 1 ≤ u
  hl : 3 ≤ l
  hV : V.card = l * u

namespace Gr
variable (h : Gr V l u v w)
include h

theorem card1 : (V.erase v).card + 1 = V.card := card_erase_add_one h.v_mem
theorem card2 : ((V.erase v).erase w).card + 2 = V.card := by
  have := card_erase_add_one h.w_mem; have := h.card1; omega
theorem big : 3 * u ≤ V.card := by rw [h.hV]; exact Nat.mul_le_mul_right _ h.hl
theorem cR : (V.card : ℝ) = l * u := by rw [h.hV]; push_cast; ring
theorem c1 : ((V.erase v).card : ℝ) = l * u - 1 := by rw [← h.cR, ← h.card1]; push_cast; ring
theorem c2 : (((V.erase v).erase w).card : ℝ) = l * u - 2 := by
  rw [← h.cR, ← h.card2]; push_cast; ring
theorem uR : (1:ℝ) ≤ u := by exact_mod_cast h.hu
theorem lR : (3:ℝ) ≤ l := by exact_mod_cast h.hl
theorem u1 : ((u - 1 : ℕ) : ℝ) = u - 1 := by rw [Nat.cast_sub h.hu]; simp

theorem dev0 (hF0 : ∀ A, 0 ≤ F A) (hF1 : ∀ A, F A ≤ 1) :
    ((l:ℝ)-1)^2 * avg V u (fun P => (avg (V \ P) u F - avg V u F)^2) ≤ avg V u F := by
  have := h.big; have := h.hu
  refine dev (by omega) (by omega) ?_ hF0 hF1
  rw [h.cR]; exact le_of_eq (by ring)

theorem sd (P : Finset ℕ) : V \ insert v P = V.erase v \ P := by
  rw [sdiff_insert, erase_sdiff_comm]

/-- mean after a removal through `v` -/
theorem dev1 (hF0 : ∀ A, 0 ≤ F A) (hF1 : ∀ A, F A ≤ 1) :
    ((l:ℝ)-1)^2 * avg (V.erase v) (u-1) (fun P => (avg (V \ insert v P) u F - avg (V.erase v) u F)^2) ≤
      avg (V.erase v) u F := by
  have h1 := h.big; have h2 := h.hu; have h3 := h.card1
  simp only [h.sd]
  refine dev (by omega) (by omega) ?_ hF0 hF1
  rw [h.c1, h.u1]
  have := h.uR; have := h.lR
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ l - 1) (by linarith : (0:ℝ) ≤ u),
    mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ l - 1) (by linarith : (0:ℝ) ≤ u)) (by linarith : (0:ℝ) ≤ l - 2)]

theorem ld_eq : ld V u F = avg (V.erase v) (u-1) (fun A => F (insert v A)) := by
  unfold ld; rw [h.v_top]

/-- degree of the last point after a removal avoiding `v` -/
theorem dev2 (hF0 : ∀ A, 0 ≤ F A) (hF1 : ∀ A, F A ≤ 1) :
    ((l:ℝ)-1)^2 * avg (V.erase v) u (fun P => (ld (V \ P) u F - ld V u F)^2) ≤ ld V u F := by
  have h1 := h.big; have h2 := h.hu; have h3 := h.card1
  rw [avg_congr (g := fun P => (avg ((V.erase v) \ P) (u-1) (fun A => F (insert v A)) -
    avg (V.erase v) (u-1) (fun A => F (insert v A)))^2)]
  · rw [h.ld_eq]
    refine dev (by omega) (by omega) ?_ (fun _ => hF0 _) (fun _ => hF1 _)
    rw [h.c1, h.u1]
    have := h.uR; have := h.lR
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ l - 1) (by linarith : (0:ℝ) ≤ u),
      mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ l - 1) (by linarith : (0:ℝ) ≤ u)) (by linarith : (0:ℝ) ≤ l - 2)]
  · intro P hP _
    rw [ld_sdiff1 h.toTwo (fun e => (mem_erase.mp (hP e)).1 rfl), h.ld_eq]

/-- mean degree of `w` among the sets avoiding `v` -/
noncomputable def ew (V : Finset ℕ) (u v w : ℕ) (F : Finset ℕ → ℝ) : ℝ :=
  avg ((V.erase v).erase w) (u-1) (fun A => F (insert w A))

/-- degree of the last point after a removal through `v`, avoiding `w` -/
theorem dev3 (hF0 : ∀ A, 0 ≤ F A) (hF1 : ∀ A, F A ≤ 1) :
    ((l:ℝ)-1)^2 * avg ((V.erase v).erase w) (u-1)
      (fun P => (ld (V \ insert v P) u F - ew V u v w F)^2) ≤ ew V u v w F := by
  have h1 := h.big; have h2 := h.hu; have h3 := h.card2
  rw [avg_congr (g := fun P => (avg (((V.erase v).erase w) \ P) (u-1) (fun A => F (insert w A)) -
    ew V u v w F)^2)]
  · unfold ew
    refine dev (by omega) (by omega) ?_ (fun _ => hF0 _) (fun _ => hF1 _)
    rw [h.c2, h.u1]
    have := h.uR; have := h.lR
    have e1 : ((l:ℝ)-1) * (u-1) ≤ l*u - 2 - (u-1) := by nlinarith
    have e2 : 0 ≤ ((l:ℝ)-1) * (u-1) := mul_nonneg (by linarith) (by linarith)
    calc ((l:ℝ)-1)^2 * ((u-1)*(u-1)) = (((l:ℝ)-1) * (u-1)) * (((l:ℝ)-1) * (u-1)) := by ring
      _ ≤ _ := mul_le_mul e1 e1 e2 (e2.trans e1)
  · intro P hP _
    rw [ld_sdiff2 h.toTwo (fun e => (mem_erase.mp (hP e)).1 rfl)]

theorem ew_le (hF : Inc V F) : ew V u v w F ≤ ld V u F := by
  have h1 := h.big; have h2 := h.hu; have h3 := h.card2; have h4 := h.card1
  have hwV := mem_of_mem_erase h.w_mem
  have hle : ∀ A ⊆ (V.erase v).erase w, F (insert w A) ≤ F (insert v A) := by
    intro A hA
    have hwA : w ∉ A := fun e => (mem_erase.mp (hA e)).1 rfl
    have hvA : v ∉ A := fun e => (mem_erase.mp (mem_of_mem_erase (hA e))).1 rfl
    have := hF (insert w A) (insert_subset hwV (hA.trans ((erase_subset _ _).trans (erase_subset _ _))))
      w (mem_insert_self _ _) v h.v_mem (by rw [mem_insert]; exact fun e => e.elim h.wv.ne' hvA) h.wv
    rwa [erase_insert hwA] at this
  rw [h.ld_eq]
  unfold ew
  rcases hu : u - 1 with _ | b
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

/-- sets through `v`, and sets avoiding `v` -/
theorem split_v (F : Finset ℕ → ℝ) : avg V u F = 1 / l * avg (V.erase v) (u-1) (fun A => F (insert v A)) +
    (1 - 1 / l) * avg (V.erase v) u F := by
  have h1 := h.big; have h2 := h.hu
  have := avg_split h.v_mem (a := u-1) (by omega) F
  rw [show u - 1 + 1 = u by omega, h.cR, h.u1] at this
  rw [this]
  have hu := h.uR; have hl := h.lR
  have e : ((u:ℝ) - 1 + 1) / (l * u) = 1 / l := by field_simp; ring
  rw [e]

theorem mean_v (hF : Inc V F) : avg (V.erase v) u F ≤ ld V u F := by
  have h1 := h.big; have h2 := h.hu; have h3 := h.card1
  have := inc_last (V := V.erase v) (m := v) (a := u-1) (fun x hx => h.v_top ▸ lt_top (h.v_top.symm ▸ hx))
    (notMem_erase _ _) (by rwa [insert_erase h.v_mem]) (by omega)
  rw [show u - 1 + 1 = u by omega] at this
  rwa [h.ld_eq]

/-- the mean without `v` -/
theorem mean_without (F : Finset ℕ → ℝ) :
    avg (V.erase v) u F = avg V u F - (ld V u F - avg V u F) / (l - 1) := by
  have h1 := h.split_v F
  rw [← h.ld_eq] at h1
  have hl := h.lR
  have : (l:ℝ) - 1 ≠ 0 := by linarith
  have : (l:ℝ) ≠ 0 := by linarith
  field_simp at h1 ⊢
  linarith

end Gr

/-! ### averages over the index set -/
noncomputable def mn (D : ι → Finset ℕ → Prop) (I : Finset ι) (A : Finset ℕ) : ℝ :=
  (∑ j ∈ I, ms D j A) / I.card

theorem mn_nonneg (A : Finset ℕ) : 0 ≤ mn D I A :=
  div_nonneg (sum_nonneg fun _ _ => ms_nonneg _ _) (Nat.cast_nonneg _)
theorem mn_le (A : Finset ℕ) : mn D I A ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  refine (sum_le_sum fun j _ => ms_le j A).trans ?_
  simp

theorem mn_inc (h : ∀ i ∈ I, Inc V (ms D i)) : Inc V (mn D I) := fun A hA x hx y hy hyA hxy =>
  div_le_div_of_nonneg_right (sum_le_sum fun i hi => h i hi A hA x hx y hy hyA hxy) (Nat.cast_nonneg _)

theorem avg_mn : avg V a (mn D I) = (∑ j ∈ I, avg V a (ms D j)) / I.card := by
  unfold mn
  rw [← avg_sum]
  simp only [div_eq_mul_inv]
  exact avg_mul_right _

theorem ld_mn : ld V u (mn D I) = (∑ j ∈ I, ld V u (ms D j)) / I.card := by
  unfold mn ld
  rw [← avg_sum]
  simp only [div_eq_mul_inv]
  exact avg_mul_right _

theorem ew_mn : Gr.ew V u v w (mn D I) = (∑ j ∈ I, Gr.ew V u v w (ms D j)) / I.card := by
  unfold mn Gr.ew
  rw [← avg_sum]
  simp only [div_eq_mul_inv]
  exact avg_mul_right _

theorem card_erase_R (hi : i ∈ I) : ((I.erase i).card : ℝ) = I.card - 1 := by
  rw [← card_erase_add_one hi]; push_cast; ring

/-- omitting one index -/
theorem mean_omit (hi : i ∈ I) (hI : 2 ≤ I.card) (x : ι → ℝ) :
    (∑ j ∈ I.erase i, x j) / (I.erase i).card = (∑ j ∈ I, x j) / I.card -
      (x i - (∑ j ∈ I, x j) / I.card) / (I.card - 1) := by
  have h2 : (2:ℝ) ≤ I.card := by exact_mod_cast hI
  rw [card_erase_R hi, ← add_sum_erase _ x hi]
  have : (I.card:ℝ) - 1 ≠ 0 := by linarith
  have : (I.card:ℝ) ≠ 0 := by linarith
  field_simp; ring

/-- total excess above the barrier -/
noncomputable def Gam (D : ι → Finset ℕ → Prop) (I : Finset ι) (V : Finset ℕ) (u : ℕ) (τ : ℝ) : ℝ :=
  ∑ j ∈ I, max (avg V u (ms D j) - τ) 0 ^ 2

theorem Gam_nonneg {τ : ℝ} : 0 ≤ Gam D I V u τ := sum_nonneg fun _ _ => sq_nonneg _

noncomputable def pot (D : ι → Finset ℕ → Prop) (I : Finset ι) (V : Finset ℕ) (u : ℕ) (τ : ℝ) : ℝ :=
  avg V u (mn D I) + Gam D I V u τ

/-- the invariant; `K = 50000` -/
structure Inv (D : ι → Finset ℕ → Prop) (l u : ℕ) (I : Finset ι) (V : Finset ℕ) (τ : ℝ) : Prop where
  hI : I.card = l
  hV : V.card = l * u
  inc : ∀ i ∈ I, Inc V (ms D i)
  tau : 1/2 ≤ τ
  I1 : pot D I V u τ ≤ 1/200000 + 1/(3*((l:ℝ)-1))
  I2 : 50000 * pot D I V u τ ≤ 1 - ld V u (mn D I)
  I3 : τ + 50/7 * pot D I V u τ ≤ 1/2 + 1/14000

theorem mean_nonneg (i : ι) : 0 ≤ avg V u (ms D i) := avg_nonneg fun A _ _ => ms_nonneg i A

/-- all facts used at one step, with `n = l - 1` -/
theorem Inv.next {τ τ' : ℝ} (h : Inv D (l+1) u I V τ) (hi : i ∈ I) (hP : P ⊆ V) (hc : P.card = u)
    (ht : 1/2 ≤ τ')
    (h1 : pot D (I.erase i) (V \ P) u τ' ≤ 1/200000 + 1/(3*((l:ℝ)-1)))
    (h2 : 50000 * pot D (I.erase i) (V \ P) u τ' ≤ 1 - ld (V \ P) u (mn D (I.erase i)))
    (h3 : τ' + 50/7 * pot D (I.erase i) (V \ P) u τ' ≤ 1/2 + 1/14000) :
    Inv D l u (I.erase i) (V \ P) τ' where
  hI := by rw [card_erase_of_mem hi, h.hI]; rfl
  hV := by rw [card_sdiff_of_subset hP, hc, h.hV, Nat.add_mul, one_mul, Nat.add_sub_cancel]
  inc := fun j hj => (h.inc j (mem_of_mem_erase hj)).mono sdiff_subset
  tau := ht
  I1 := h1
  I2 := h2
  I3 := h3

end LastStretch
