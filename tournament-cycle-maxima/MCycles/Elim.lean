module

public import MCycles.States

@[expose] public section

/-!
# Elimination of vertices of degree at most two
-/

namespace SavchenkoEight
open Finset Matrix

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sum of `aH H` over tuples injective on `S`. -/
noncomputable def TS (S : Finset ι) (H : Finset (ι × ι)) : Fn :=
  fun n A => iS S (fun y : ι → Fin n => aH H A y)
/-- The same with one factor `dE`. -/
noncomputable def FS (S : Finset ι) (H : Finset (ι × ι)) (x u : ι) : Fn :=
  fun n A => iS S (fun y : ι → Fin n => aH H A y * dE A (y x) (y u))

theorem small_one {R : Fn} {K : ℕ} (hK : Fintype.card ι + 3 ≤ K) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), 1 ≤ n → IsSgn A →
      n * |R n A| ≤ c * ((n : ℝ) ^ Fintype.card ι * sig A)) : Good K R := by
  refine Good.small c hc fun n A hn hA => ?_
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have s := sig_nonneg A
  have e := ee_nonneg A
  have p : (n : ℝ) ^ (Fintype.card ι + 3) ≤ (n : ℝ) ^ K := pow_le_pow_right₀ n1 hK
  calc (n : ℝ) ^ 6 * |R n A| = n ^ 5 * (n * |R n A|) := by ring
    _ ≤ n ^ 5 * (c * ((n : ℝ) ^ Fintype.card ι * sig A)) :=
        mul_le_mul_of_nonneg_left (h n A hn hA) (by positivity)
    _ = c * (n : ℝ) ^ (Fintype.card ι + 3) * (n ^ 2 * sig A) := by ring
    _ ≤ c * (n : ℝ) ^ K * bud A := by unfold bud; gcongr; linarith

theorem small_two {R : Fn} {K : ℕ} (hK : Fintype.card ι + 4 ≤ K) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), 1 ≤ n → IsSgn A →
      n ^ 2 * |R n A| ≤ c * ((n : ℝ) ^ Fintype.card ι * bud A)) : Good K R := by
  refine Good.small c hc fun n A hn hA => ?_
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have b := bud_nonneg A
  have p : (n : ℝ) ^ (Fintype.card ι + 4) ≤ (n : ℝ) ^ K := pow_le_pow_right₀ n1 hK
  calc (n : ℝ) ^ 6 * |R n A| = n ^ 4 * (n ^ 2 * |R n A|) := by ring
    _ ≤ n ^ 4 * (c * ((n : ℝ) ^ Fintype.card ι * bud A)) :=
        mul_le_mul_of_nonneg_left (h n A hn hA) (by positivity)
    _ = c * (n : ℝ) ^ (Fintype.card ι + 4) * bud A := by ring
    _ ≤ c * (n : ℝ) ^ K * bud A := by gcongr

theorem sum_rs_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : ι) :
    (n : ℝ) * ∑ y : ι → Fin n, rs A (y x) ^ 2 = (n : ℝ) ^ Fintype.card ι * sig A := by
  have := sum_one (V := Fin n) x (fun v => rs A v ^ 2)
  simpa [sig] using this

theorem sum_dE_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {x u : ι} (h : x ≠ u) :
    (n : ℝ) ^ 2 * ∑ y : ι → Fin n, dE A (y x) (y u) ^ 2 = (n : ℝ) ^ Fintype.card ι * ee A := by
  have := sum_two (V := Fin n) h (fun v w => dE A v w ^ 2)
  simpa [ee] using this

section
variable {S : Finset ι} {H : Finset (ι × ι)} {w : ι} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)

/-- Degree zero. -/
theorem TS_zero (hw : w ∈ S) (h0 : nb H w = ∅) :
    (n : ℝ) * TS S H n A = ((n : ℝ) - (S.erase w).card) * TS (S.erase w) H n A := by
  have := iS_elim hw (fun y : ι → Fin n => aH H A y)
  rw [Fintype.card_fin] at this
  rw [TS, this, TS, ← iS_mul]
  refine iS_congr fun y _ => ?_
  simp only [aH_update h0, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem FS_zero {x u : ι} (hw : w ∈ S) (hx : x ≠ w) (hu : u ≠ w) (h0 : nb H w = ∅) :
    (n : ℝ) * FS S H x u n A = ((n : ℝ) - (S.erase w).card) * FS (S.erase w) H x u n A := by
  have := iS_elim hw (fun y : ι → Fin n => aH H A y * dE A (y x) (y u))
  rw [Fintype.card_fin] at this
  rw [FS, this, FS, ← iS_mul]
  refine iS_congr fun y _ => ?_
  simp only [aH_update h0, Function.update_of_ne hx, Function.update_of_ne hu, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Degree one. -/
theorem elim_one {x : ι} {ε : ℝ} {H' : Finset (ι × ι)} {D : (ι → Fin n) → ℝ} (hw : w ∈ S)
    (hx : x ≠ w) (h0 : nb H' w = ∅) (hD : ∀ y v, D (Function.update y w v) = D y)
    (a : ∀ y, aH H A y = ε * (A (y x) (y w) * aH H' A y)) :
    (n : ℝ) * iS S (fun y => aH H A y * D y) = iS (S.erase w) (fun y =>
      ε * (aH H' A y * D y) * (rs A (y x) - ∑ z ∈ S.erase w, A (y x) (y z))) := by
  have := iS_elim hw (fun y : ι → Fin n => aH H A y * D y)
  rw [Fintype.card_fin] at this
  rw [this]
  refine iS_congr fun y _ => ?_
  simp only [a, aH_update h0, hD, Function.update_of_ne hx, Function.update_self, rs, mul_sub,
    mul_sum]
  congr 1 <;> exact sum_congr rfl fun v _ => by ring

/-- Degree two. -/
theorem elim_two (hA : IsSgn A) {x u : ι} {ε : ℝ} {H' : Finset (ι × ι)} {D : (ι → Fin n) → ℝ}
    (hw : w ∈ S) (hx : x ∈ S.erase w) (hu : u ∈ S.erase w) (hxu : x ≠ u)
    (h0 : nb H' w = ∅) (hD : ∀ y v, D (Function.update y w v) = D y)
    (a : ∀ y, aH H A y = ε * (A (y x) (y w) * A (y u) (y w) * aH H' A y)) :
    (n : ℝ) * iS S (fun y => aH H A y * D y) = iS (S.erase w) (fun y =>
      ε * (aH H' A y * D y) * (-1 + dE A (y x) (y u) -
        ∑ z ∈ S.erase w, A (y x) (y z) * A (y u) (y z))) := by
  have := iS_elim hw (fun y : ι → Fin n => aH H A y * D y)
  rw [Fintype.card_fin] at this
  rw [this]
  refine iS_congr fun y inj => ?_
  have ne : y x ≠ y u := fun e => hxu (inj hx hu e)
  rw [← hA.M_off ne, hA.M_eq]
  simp only [a, aH_update h0, hD, Function.update_of_ne (ne_of_mem_erase hx),
    Function.update_of_ne (ne_of_mem_erase hu), Function.update_self, mul_sub,
    mul_sum]
  congr 1 <;> exact sum_congr rfl fun v _ => by ring

end

/-! ### One factor `dE`, loss two -/

/-- If some vertex outside `x, u` has degree one or two, the sum is small. -/
theorem FS_small {S : Finset ι} {H : Finset (ι × ι)} (h : Ori S H) {x u w : ι} (hxu : x ≠ u)
    (hw : w ∈ S) (hx : x ≠ w) (hu : u ≠ w) (hd : dg H w = 1 ∨ dg H w = 2) :
    Good (Fintype.card ι + 3) (FS S H x u) := by
  apply Good.div
  have hD : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (y : ι → Fin n) (v : Fin n),
      dE A (Function.update y w v x) (Function.update y w v u) = dE A (y x) (y u) := by
    intro n A y v; rw [Function.update_of_ne hx, Function.update_of_ne hu]
  have pt : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsSgn A → ∀ (ε : ℝ), Sg ε →
      ∀ (H' : Finset (ι × ι)) (y : ι → Fin n) (r : ℝ),
      |ε * (aH H' A y * dE A (y x) (y u)) * r| ≤ |dE A (y x) (y u)| * |r| := by
    intro n A hA ε hε H' y r
    rw [abs_mul, abs_mul, abs_mul, hε.abs, one_mul]
    have := aH_abs (S := S) (H := H') A hA y
    have b := abs_nonneg (dE A (y x) (y u))
    gcongr
    nlinarith
  have cs : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsSgn A → ∀ (y : ι → Fin n)
      (f : ι → ℝ), (∀ z, |f z| ≤ 1) → |∑ z ∈ S.erase w, f z| ≤ S.card := by
    intro n A hA y f hf
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z _ => hf z).trans ?_)
    simp only [sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_le_card (erase_subset _ _)
  rcases hd with hd | hd
  · obtain ⟨a, ε, H', ha, hε, o, n0, -, q⟩ := pull_one h hd
    have aw := ne_of_mem_erase (h.nb_sub w ha)
    refine small_two (ι := ι) le_rfl (S.card + 1) (by positivity) fun n A hn hA => ?_
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [FS, elim_one A hw aw n0 (hD n A) (fun y => q _ A y hA)]
    have b := iS_abs_le (S := S.erase w) (F := fun y : ι → Fin n =>
      ε * (aH H' A y * dE A (y x) (y u)) * (rs A (y a) - ∑ z ∈ S.erase w, A (y a) (y z)))
      (G := fun y => (S.card + 1) * dE A (y x) (y u) ^ 2 + rs A (y a) ^ 2) ?_ ?_
    · refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
      rw [sum_add_distrib, ← mul_sum, mul_add, mul_left_comm, sum_dE_sq A hxu, pow_two, mul_assoc,
        sum_rs_sq A a]
      have s := sig_nonneg A
      have e := ee_nonneg A
      have t : (n : ℝ) * ((n : ℝ) ^ Fintype.card ι * sig A) ≤
          (S.card + 1) * ((n : ℝ) ^ Fintype.card ι * (n ^ 2 * sig A)) := by
        have : (n : ℝ) * sig A ≤ (S.card + 1) * (n ^ 2 * sig A) := by
          have c1 : (1 : ℝ) ≤ S.card + 1 := by linarith [(Nat.cast_nonneg S.card : (0 : ℝ) ≤ _)]
          calc (n : ℝ) * sig A ≤ n ^ 2 * sig A := by gcongr; nlinarith
            _ = 1 * (n ^ 2 * sig A) := (one_mul _).symm
            _ ≤ _ := by gcongr
        calc _ = (n : ℝ) ^ Fintype.card ι * (n * sig A) := by ring
          _ ≤ (n : ℝ) ^ Fintype.card ι * ((S.card + 1) * (n ^ 2 * sig A)) := by gcongr
          _ = _ := by ring
      unfold bud; linarith
    · intro y _
      refine (pt n A hA ε hε H' y _).trans ?_
      have c1 := cs n A hA y (fun z => A (y a) (y z)) fun z => hA.abs_le1 _ _
      have d1 := hA.dE_abs_le_sq (y x) (y u)
      have d0 := abs_nonneg (dE A (y x) (y u))
      have r0 := abs_nonneg (rs A (y a))
      have t := abs_sub (rs A (y a)) (∑ z ∈ S.erase w, A (y a) (y z))
      have g1 : |dE A (y x) (y u)| * |rs A (y a)| ≤ dE A (y x) (y u) ^ 2 + rs A (y a) ^ 2 := by
        rw [← sq_abs (dE A _ _), ← sq_abs (rs A _)]; nlinarith [sq_nonneg (|dE A (y x) (y u)| - |rs A (y a)|)]
      have g2 : |dE A (y x) (y u)| * |∑ z ∈ S.erase w, A (y a) (y z)| ≤
          dE A (y x) (y u) ^ 2 * S.card := mul_le_mul d1 c1 (abs_nonneg _) (sq_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left t d0]
    · intro y; positivity
  · obtain ⟨a, b, ε, H', ha, hb, hab, hε, o, n0, -, q⟩ := pull_two h hd
    refine small_two (ι := ι) le_rfl (S.card + 3) (by positivity) fun n A hn hA => ?_
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [FS, elim_two A hA hw (h.nb_sub w ha) (h.nb_sub w hb) hab n0 (hD n A)
      (fun y => q _ A y hA)]
    have bd := iS_abs_le (S := S.erase w) (F := fun y : ι → Fin n =>
      ε * (aH H' A y * dE A (y x) (y u)) * (-1 + dE A (y a) (y b) -
        ∑ z ∈ S.erase w, A (y a) (y z) * A (y b) (y z)))
      (G := fun y => (S.card + 2) * dE A (y x) (y u) ^ 2 + dE A (y a) (y b) ^ 2) ?_ ?_
    · refine (mul_le_mul_of_nonneg_left bd (by positivity)).trans ?_
      rw [sum_add_distrib, ← mul_sum, mul_add, mul_left_comm, sum_dE_sq A hxu, sum_dE_sq A hab]
      have s := sig_nonneg A
      have : 0 ≤ (S.card + 3 : ℝ) * ((n : ℝ) ^ Fintype.card ι * (n ^ 2 * sig A)) := by positivity
      unfold bud; linarith
    · intro y _
      refine (pt n A hA ε hε H' y _).trans ?_
      have c1 := cs n A hA y (fun z => A (y a) (y z) * A (y b) (y z)) fun z => by
        rw [abs_mul]
        nlinarith [hA.abs_le1 (y a) (y z), hA.abs_le1 (y b) (y z), abs_nonneg (A (y a) (y z)),
          abs_nonneg (A (y b) (y z))]
      have d1 := hA.dE_abs_le_sq (y x) (y u)
      have d0 := abs_nonneg (dE A (y x) (y u))
      have t := abs_sub (-1 + dE A (y a) (y b)) (∑ z ∈ S.erase w, A (y a) (y z) * A (y b) (y z))
      have t' := abs_add_le (-1) (dE A (y a) (y b))
      rw [abs_neg, abs_one] at t'
      have g1 : |dE A (y x) (y u)| * |dE A (y a) (y b)| ≤
          dE A (y x) (y u) ^ 2 + dE A (y a) (y b) ^ 2 := by
        rw [← sq_abs (dE A (y x) _), ← sq_abs (dE A (y a) _)]
        nlinarith [sq_nonneg (|dE A (y x) (y u)| - |dE A (y a) (y b)|)]
      have g2 : |dE A (y x) (y u)| * |∑ z ∈ S.erase w, A (y a) (y z) * A (y b) (y z)| ≤
          dE A (y x) (y u) ^ 2 * S.card := mul_le_mul d1 c1 (abs_nonneg _) (sq_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left t d0, mul_le_mul_of_nonneg_left t' d0]
    · intro y; positivity

end SavchenkoEight
