module

public import FracTT4.Local8.Certs
public import FracTT4.Local8.Cov

@[expose] public section

/-!
# The eight-vertex local lemma `L(0) ≥ 3/4`, closed

`FracTT4.L8.local8` has the same statement as `FracTT4.local8` in `Challenge.lean`.

Route: relabel the mark to `7` (`local8_of_good7`); relabel the seven other vertices onto a census
representative by the extension tables (`cov7`); pick the certificate of that case (`allCerts`,
114 kernel-checked shards); weak duality (`good_of_check`, `weakDual`).
-/

namespace FracTT4.L8

open Finset

section Real

open scoped Classical

theorem main7 (T : Tournament 8) (y : Fin 8 × Fin 8 → ℝ) : Good T y 7 := by
  let A : Fin 8 → Fin 8 → Bool := fun i j => decide (T.adj i j)
  have hA : IsTourB A := tourB_of T
  obtain ⟨R, hR, σ, hσ7, hag⟩ := cov7 A hA
  let B : Fin 8 → Fin 8 → Bool := fun i j => A (σ i) (σ j)
  have hB : IsTourB B := ⟨fun u => hA.1 _, fun u v huv => hA.2 _ _ (σ.injective.ne huv)⟩
  obtain ⟨m, hm, hbits⟩ := exists_mask (fun i => B ⟨7, by norm_num⟩ (fin8 i)) 7
  have hext := agree_ext (k := 7) (by norm_num) hB hag
    (fun i hi => by simpa [fin8_val] using hbits i hi)
  obtain ⟨c, hc⟩ := allCerts R hR m (lt_of_lt_of_eq hm (by norm_num))
  have hG : ∀ i j : Fin 8, (rel T σ).adj i j ↔ extArc 7 R m i j = true := by
    intro i j
    rw [← hext i j (by have := i.isLt; omega) (by have := j.isLt; omega)]
    simp [rel, B, A]
  have h2 := good_rel (good_of_check (rel T σ) _ hG c hc (rely y σ))
  rwa [hσ7] at h2

/-- **Local lemma `L(0) ≥ 3/4`** (statement of `FracTT4.local8`). -/
theorem local8 : Local8 := local8_of_good7 main7

theorem rcast_ite (p : Prop) [Decidable p] (a b : ℚ) :
    ((if p then a else b : ℚ) : ℝ) = if p then (a : ℝ) else (b : ℝ) := by
  split_ifs <;> rfl

/-- A feasible rational dual of value at least `3/4` for every Boolean tournament marked at `7`
suffices to prove `Local8`. -/
theorem local8_of_dual
    (cert : (Fin 8 → Fin 8 → Bool) → (Finset (Fin 8) → ℚ) × (Fin 8 → ℚ))
    (h : ∀ a, IsTourB a → DualOK a (cert a).1 (cert a).2) : Local8 := by
  apply local8_of_good7
  intro T y hc hmin
  let a : Fin 8 → Fin 8 → Bool := fun i j => decide (T.adj i j)
  obtain ⟨hμ, hν, hcoef, hval⟩ := h a (tourB_of T)
  refine weakDual T y hc hmin ((univ : Finset (Finset (Fin 8))).filter (IsTT4B a)) (fun Q => Q)
    (fun Q => ((cert a).1 Q : ℝ)) (fun u => ((cert a).2 u : ℝ)) ?_ ?_ ?_ ?_ ?_
  · intro Q hQ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsTT4B, a, decide_eq_true_eq] at hQ
    simp only [tt4, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hQ
  · intro Q _; exact_mod_cast hμ Q
  · intro u; exact_mod_cast hν u
  · intro i j hij
    have h2 := (Rat.cast_le (K := ℝ)).mpr (hcoef i j hij)
    simp only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, rcast_ite, Rat.cast_one,
      Rat.cast_zero] at h2
    exact h2
  · have h2 := (Rat.cast_le (K := ℝ)).mpr hval
    rw [Rat.cast_sum] at h2
    refine le_trans (le_of_eq ?_) h2
    norm_num

end Real

end FracTT4.L8
