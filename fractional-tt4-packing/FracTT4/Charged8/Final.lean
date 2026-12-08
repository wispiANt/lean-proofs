module

public import FracTT4.Charged8.Certs
public import FracTT4.Local8.Cov

@[expose] public section

/-!
# The charged eight-vertex lemma `9 * link + inside ≥ 9` (`L(1/9) ≥ 1`), closed

`FracTT4.C8.charged8` has the statement of `FracTT4.Charged8` (`FracTT4.Recurrence`);
`FracTT4.Main` applies it.

Route (as `FracTT4.Local8.Final`): relabel the mark to `7` (`charged_of_good7`); relabel the seven other
vertices onto a census representative by the extension tables (`cov7`); pick the certificate of that
case (`allCerts`, 114 kernel-checked shards); weak duality (`good_of_check`, `weakDual`).
-/

namespace FracTT4.C8

open FracTT4.L8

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

/-- **Charged lemma** (statement of `FracTT4.Charged8`). -/
theorem charged8 :
    ∀ (T : Tournament 8) (y : Fin 8 × Fin 8 → ℝ) (v : Fin 8), IsCover T y →
      (∀ u, inside T y (univ.erase v) ≤ inside T y (univ.erase u)) →
      9 * link T y v + inside T y (univ.erase v) ≥ 9 :=
  charged_of_good7 main7

end Real

end FracTT4.C8
