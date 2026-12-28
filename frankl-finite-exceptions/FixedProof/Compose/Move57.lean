module

public import FixedProof.Compose.Main57
public import FixedProof.Greedy.Lemma31

@[expose] public section

/-! A row at its fixed start and its central score, jointly, are the row at the start zero for another order. -/
open Finset
open scoped BigOperators Pointwise

namespace Last.Comp
open Greedy Lev
variable {M M' r K B L : ℕ} {e : ℕ → ℕ}

theorem row_move (z : Sizes M M' r K B L e) {i : ℕ} : ∃ (g : Equiv.Perm (Fin M)) (g' : Equiv.Perm (Fin M')), ∀ (π : Equiv.Perm (Fin M)) (π' : Equiv.Perm (Fin M')),
    (∀ G : Acc M M', T0 r K B L e G i π π' = Tc K B L e (tw G (π * g) (π' * g')) i 0 0) ∧
    ∀ (d : Fin M → ℝ) (d' : Fin M' → ℝ), y0 r K e d d' i π π' = sc d ((π * g) • iv M 0 K) + sc d' ((π' * g') • iv M' 0 (e i)) := by
  classical
  have a4 := z.LB; have a5 := z.BK; have hL := z.hL
  by_cases h : i + 1 < r
  · have rm : Room M M' K B L e i (i * K + 0) (E e i - 0) := z.room h (by simp only [Left.neg_nonpos_iff]; positivity) (by positivity) (fun _ => rfl)
    rw [add_zero, sub_zero] at rm
    obtain ⟨r1, r2, r3, r4⟩ := rm
    obtain ⟨g, hg⟩ := exists_rot (M := M) r1 (by omega)
    obtain ⟨g', hg'⟩ := exists_rot (M := M') r3 (by omega)
    refine ⟨g, g', fun π π' => ⟨fun G => ?_, fun d d' => ?_⟩⟩
    · unfold T0 Tc
      rw [ite_eq_left h]
      congr 2
      refine congrArg card (filter_congr fun l hl => ?_)
      rw [mem_Ioc] at hl
      unfold At tw
      rw [mul_smul, mul_smul, show (0 : ℤ) + K + l = K + l by ring, show (0 : ℤ) + e i - l = e i - l by ring, hg _ (by omega), hg' _ (by omega),
        show (i : ℤ) * K + (K + l) = i * K + K + l by ring, show E e i + (e i - l) = E e i + e i - l by ring]
    · unfold y0 sI sO
      rw [ite_eq_left h, ite_eq_left h, mul_smul, mul_smul, hg _ (by omega), hg' _ (by omega)]
  · refine ⟨Fin.revPerm, Fin.revPerm, fun π π' => ⟨fun G => ?_, fun d d' => ?_⟩⟩
    · unfold T0; rw [ite_eq_right h]
    · unfold y0 sI sO
      rw [ite_eq_right h, ite_eq_right h, mul_smul, mul_smul, rev_iv, rev_iv]

theorem row_Ew (z : Sizes M M' r K B L e) {Δ : Type*} [Fintype Δ] {ω : Δ → ℝ} {i : ℕ} (G : Δ → Acc M M') (d : Δ → Fin M → ℝ) (d' : Δ → Fin M' → ℝ) (Ψ : Δ → ℤ → ℝ → ℝ) :
    Ew M M' ω (fun δ π π' => Ψ δ (T0 r K B L e (G δ) i π π') (y0 r K e (d δ) (d' δ) i π π')) =
      Ew M M' ω fun δ π π' => Ψ δ (Tc K B L e (tw (G δ) π π') i 0 0) (sc (d δ) (π • iv M 0 K) + sc (d' δ) (π' • iv M' 0 (e i))) := by
  obtain ⟨g, g', h⟩ := row_move z (i := i)
  rw [Ew_congr fun δ π π' => by rw [(h π π').1, (h π π').2]]
  exact Ew_move (Φ := fun δ π π' => Ψ δ (Tc K B L e (tw (G δ) π π') i 0 0) (sc (d δ) (π • iv M 0 K) + sc (d' δ) (π' • iv M' 0 (e i)))) g g'

end Last.Comp
