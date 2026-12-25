module

public import Shen.Matching

@[expose] public section

namespace BrualdiShen

variable {m n : ℕ} {A : Board m n}

theorem sum_zero_of_flip (f : Fin n → ℤ)
    (p : Fin n → Fin n) (hp : Function.Involutive p) (hf : ∀ x, f (p x) = -f x) :
    ∑ x, f x = 0 := by
  have h : ∑ x, f (p x) = ∑ x, f x := Equiv.sum_comp (hp.toPerm p) f
  simp only [hf, Finset.sum_neg_distrib] at h
  omega

namespace Matching

variable (P : Matching A)

def weight (i j : Fin m) (x : Fin n) : ℤ :=
  if P.mate x i = j then A i x else 0

def skew (i j : Fin m) : ℤ := ∑ x, P.weight i j x

theorem reverse (x : Fin n) (i j : Fin m) : P.mate x i = j ↔ P.mate x j = i := by
  constructor <;> rintro rfl <;> exact P.inv x _

theorem antisymm (i j : Fin m) (x : Fin n) : P.weight j i x = -P.weight i j x := by
  unfold weight
  simp only [← P.reverse x i j]
  split
  · rename_i h
    subst j
    exact P.flip x i
  · simp

theorem skew_antisymm (i j : Fin m) : P.skew j i = -P.skew i j := by
  simp only [skew, P.antisymm i j, Finset.sum_neg_distrib]

/-- Reuse the same pairing for both endpoints of a passage. -/
theorem columnPairs (hA : Balanced A) (h : ∀ i j, P.skew i j = 0) :
    ∃ q : Fin m → Fin m → Fin n → Fin n,
      (∀ i j, Function.Involutive (q i j)) ∧ (∀ i j, q i j = q j i) ∧
      ∀ i j x, P.weight i j (q i j x) = -P.weight i j x := by
  have hs (i j x) : P.weight i j x = 0 ∨ IsSign (P.weight i j x) := by
    unfold weight
    split
    · exact Or.inr (hA.signs i x)
    · exact Or.inl rfl
  choose p hp hf using fun i j => pairOpposite _ (hs i j) (h i j)
  refine ⟨fun i j => p (min i j) (max i j), fun _ _ => hp _ _, ?_, ?_⟩
  · intro i j
    dsimp only
    rw [min_comm, max_comm]
  · intro i j x
    dsimp only
    rcases le_total i j with hij | hji
    · rw [min_eq_left hij, max_eq_right hij]
      exact hf i j x
    · rw [min_eq_right hji, max_eq_left hji, P.antisymm j i, hf, P.antisymm j i]

theorem tiles (hA : Balanced A) (h : ∀ i j, P.skew i j = 0) : Tiles A := by
  obtain ⟨q, hi, hs, hf⟩ := P.columnPairs hA h
  refine ⟨fun i j x y => P.mate x i = j ∧ q i j x = y, ?_, ?_⟩
  · intro i j x y hxy
    obtain ⟨hx, rfl⟩ := hxy
    have ha := hA.signs i x
    have hb := P.flip x i
    rw [hx] at hb
    have hh := hf i j x
    unfold weight at hh
    rw [ite_eq_left hx] at hh
    split at hh
    · rename_i hy
      have hc := P.flip (q i j x) i
      rw [hy, hh, neg_neg] at hc
      refine ⟨?_, ?_, ha, hb, hh, hc, ⟨(P.reverse x i j).mp hx, ?_⟩, hy, hi i j x⟩
      · rintro rfl
        exact ha.ne_neg hb
      · intro he
        rw [← he] at hh
        exact ha.ne_neg hh
      · rw [hs j i]
    · rcases ha with ha | ha <;> omega
  · intro i x
    refine ⟨(P.mate x i, q i (P.mate x i) x), ⟨rfl,rfl⟩, ?_⟩
    rintro ⟨j,y⟩ ⟨hj,hy⟩
    change P.mate x i = j at hj
    subst j
    exact Prod.ext rfl hy.symm

end Matching
end BrualdiShen
