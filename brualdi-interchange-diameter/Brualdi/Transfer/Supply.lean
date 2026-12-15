module

public import Brualdi.Transfer.Matching

@[expose] public section

namespace BipartiteFeedback

open Finset

/-- Choose, at each column, a probability law on sets of supplied row pairs.
Each pair has the prescribed marginal probability, and every positive-probability
outcome uses each incoming and outgoing arc at most once. -/
theorem choose_supply {r c : ℕ} (P N : Fin c → Finset (Fin r))
    (M : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (ha : ∀ x i j, 0 ≤ M x i j)
    (hr : ∀ x i, (∑ j, M x i j) ≤ 1)
    (hc : ∀ x j, (∑ i, M x i j) ≤ 1)
    (hs : ∀ x i j, 0 < M x i j → i ∈ P x ∧ j ∈ N x) :
    ∃ p : Fin c → Finset (Fin r × Fin r) → ℝ,
      (∀ x o, 0 ≤ p x o) ∧ (∀ x, ∑ o, p x o = 1) ∧
      (∀ x (a : Fin r × Fin r), (∑ o, if a ∈ o then p x o else 0) = M x a.1 a.2) ∧
      (∀ x o, 0 < p x o →
        (∀ a ∈ o, a.1 ∈ P x ∧ a.2 ∈ N x) ∧
        ∀ a ∈ o, ∀ b ∈ o, (a.1 = b.1 ∨ a.2 = b.2) → a = b) := by
  classical
  choose S w hw using fun x => partial_matching_distribution (M x) (ha x) (hr x) (hc x)
  let pairs (B : Matrix (Fin r) (Fin r) ℝ) : Finset (Fin r × Fin r) :=
    univ.filter (fun a => B a.1 a.2 = 1)
  let p (x : Fin c) (o : Finset (Fin r × Fin r)) :=
    ∑ B ∈ S x, if pairs B = o then w x B else 0
  -- Pushing the law through the support map preserves all expectations.
  have avg (x : Fin c) (f : Finset (Fin r × Fin r) → ℝ) :
      (∑ o, p x o * f o) = ∑ B ∈ S x, w x B * f (pairs B) := by
    simp only [p, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    exact sum_congr rfl fun B _ => by simp
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro x o
    exact sum_nonneg fun B hB => ite_nonneg ((hw x).1 B hB).le le_rfl
  · intro x
    simpa [(hw x).2.1] using avg x (fun _ => 1)
  · intro x a
    obtain ⟨_, _, hvalid, hmean, _⟩ := hw x
    have h := avg x (fun o => if a ∈ o then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at h
    rw [h, ← hmean]
    refine sum_congr rfl fun B hB => ?_
    rcases (hvalid B hB).1 a.1 a.2 with he | he <;> simp [pairs, he]
  · intro x o ho
    obtain ⟨_, _, hvalid, _, hsupport⟩ := hw x
    unfold p at ho
    obtain ⟨B, hB, hne⟩ := exists_ne_zero_of_sum_ne_zero ho.ne'
    have he : pairs B = o := by
      by_contra h
      simp [h] at hne
    subst o
    have hentry (a) (h : a ∈ pairs B) : B a.1 a.2 = 1 := (mem_filter.mp h).2
    refine ⟨fun a h => hs x _ _ (hsupport B hB _ _ (hentry a h)), ?_⟩
    rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl (h | h)
    · change i = k at h
      subst k
      exact Prod.ext rfl ((hvalid B hB).2.1 i j l (hentry _ hij) (hentry _ hkl))
    · change j = l at h
      subst l
      exact Prod.ext ((hvalid B hB).2.2 i k j (hentry _ hij) (hentry _ hkl)) rfl

end BipartiteFeedback
