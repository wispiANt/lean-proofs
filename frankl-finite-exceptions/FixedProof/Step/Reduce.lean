module

public import FixedProof.Last.Setting
public import Joined.Last.Avg

@[expose] public section

/-! The Main Theorem in range (I), and the reduction to shifted families with the numbers kept. -/
open Finset
open FranklLarge (Admissible IsFrankl IsLargest best IsBestFrankl frankl)

namespace Last


def MainTheoremI (r : ℕ) (C₁ : ℝ) : Prop :=
  ∃ T : ℕ, ∀ n k t : ℕ, T ≤ t → 1 ≤ t → t ≤ k → r * k ≤ (r - 1) * n →
    (t : ℝ) * (((r - 1) * n - r * k) + t + t) < C₁ * n * Real.log t →
    (n : ℝ) * t / (((r - 1) * n - r * k) + t + t) ≤ (t : ℝ) ^ (9 / 4 : ℝ) →
    (∃ F : Finset (Finset (Fin n)), Admissible r t k F ∧ F.card = best r t k n) ∧
    ∀ F : Finset (Finset (Fin n)), Admissible r t k F →
      F.card ≤ best r t k n ∧ (F.card = best r t k n ↔ IsBestFrankl r t k F)

open LargeR Ma in
/-- a shifted largest family of `k`-sets that is not a Frankl family, with its numbers -/
theorem situation_of {r n k t : ℕ} (hr : 3 ≤ r) (ht : 1 ≤ t) (htk : t ≤ k) (hk : r * k ≤ (r - 1) * n)
    {G : Finset (Finset (Fin n))} (h1 : IsLargest r t k G) (h2 : FranklLarge.Shifted G) (h3 : ¬ IsFrankl r t k G) :
    ∃ x : Situation r, x.n = n ∧ x.t = t ∧ (x.u : ℝ) = (r - 1) * n - r * k ∧ ¬ IsBall r x.t x.d x.F := by
  obtain ⟨hkn, hd⟩ := hyp hr hk
  have hs : Sized (n - k) (G.image compl) := fun X hX => by
    have := h1.1.1 _ (mem_co.mp hX)
    rw [card_compl, Fintype.card_fin] at this
    have h5 := card_le_univ X; rw [Fintype.card_fin] at h5; omega
  have hf : Feasible r t (G.image compl) := fun X hX => by have := adm_union h1.1 X hX; omega
  have hl : ∀ E : Finset (Finset (Fin n)), Sized (n - k) E → Feasible r t E → E.card ≤ (G.image compl).card := fun E hE hE' => by
    have h6 : Admissible r t k (E.image compl) := by
      refine union_adm (by omega) (fun X hX => ?_) fun X hX => ?_
      · have := hE _ (mem_co.mp hX)
        rw [card_compl, Fintype.card_fin] at this
        have h5 := card_le_univ X; rw [Fintype.card_fin] at h5; omega
      · have := hE' X fun i => by have := hX i; rwa [co_co] at this
        omega
    have := h1.2 _ h6
    rwa [card_image_of_injective _ compl_injective] at this ⊢
  have hsh : Last.Shifted (G.image compl) := by
    intro X hX y z hyz hy hz
    rw [mem_co] at hX ⊢
    have := h2 _ hX y z hyz (mem_compl.mpr hz) (by simpa using hy)
    have h8 := move_co (X := Xᶜ) (x := y) (y := z) hyz.ne
    rw [compl_compl] at h8
    rw [show insert z (X.erase y) = move y z X from rfl, h8, compl_compl]; exact this
  refine ⟨⟨⟨n, t, n - k, ht, by omega, hd⟩, G.image compl, ⟨hs, hf, hl⟩, hsh⟩, rfl, rfl, ?_, ?_⟩
  · change ((r * (n - k) - n : ℕ) : ℝ) = _
    rw [Nat.cast_sub hd, Nat.cast_mul, Nat.cast_sub hkn]; ring
  · rintro ⟨K, V, hV, h⟩
    refine h3 ⟨K, V, hV, ?_⟩
    have h7 : G.image compl = (frankl k K V).image compl := by rw [co_frankl hkn]; exact h
    rw [← co_co (F := G), h7, co_co]

/-- it is enough that a shifted largest family is a block -/
theorem reductionI {r : ℕ} {C₁ : ℝ} (hr : 3 ≤ r) (H : ∃ T : ℕ, ∀ x : Situation r, T ≤ x.t → x.Range C₁ → x.w ≤ (x.t : ℝ) ^ (9 / 4 : ℝ) →
    ∃ m K : ℕ, m = x.t + r * K ∧ m ≤ x.n ∧ x.F = block x.n x.d m K) : MainTheoremI r C₁ := by
  obtain ⟨T, H⟩ := H
  refine ⟨T, fun n k t hT ht htk hk hR hw => LargeR.unique hr ht htk hk fun G hG hs => ?_⟩
  by_contra hG'
  obtain ⟨x, rfl, rfl, xu, hx⟩ := situation_of hr ht htk hk hG hs hG'
  rw [← xu] at hR hw
  have e : (x.u : ℝ) + x.t + x.t = x.u + 2 * x.t := by ring
  obtain ⟨m, K, h1, h2, h3⟩ := H x hT (by unfold Data.Range; rwa [e] at hR) (by
    unfold Data.w; rwa [e, add_comm (x.u : ℝ)] at hw)
  exact hx ⟨K, inside x.n m, by rw [card_inside h2, h1], h3⟩

end Last
