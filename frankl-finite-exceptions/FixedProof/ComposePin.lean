module

public import FixedProof.PrescribedComparison
public import FixedProof.Compose.Test57

@[expose] public section

open Finset
open scoped Pointwise

namespace Last.Signs

variable {n m d K L r t u : ℕ}

theorem frameOf (f : Last.Frame r n t u d m K L) : Frame r n t u d m K L :=
  ⟨f.hr, f.hm, f.hu, f.ht, f.hL, f.hK, f.he, f.htK⟩

/-- The cutoff evaluated as a function of the sets of the clipped row. -/
noncomputable def readCut (f : Last.Test n m d K ((r - 1) * L) L)
    (X : Clip r L → Finset (Fin n)) : ℤ := by
  classical
  let ranks := Ioc (-(((r - 1) * L : ℕ) : ℤ)) (L : ℤ)
  exact -(((r - 1) * L : ℕ) : ℤ) + (ranks.filter fun j =>
    if h : j ∈ ranks then f.acc j (X ⟨j, h⟩) else False).card

theorem read_rowCut (f : Last.Test n m d K ((r - 1) * L) L) (D : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    readCut f (rowSets n m d K L r D σ) = f.rowCut D σ := by
  classical
  unfold readCut Last.Test.rowCut
  refine congrArg (fun A : Finset ℤ => -(((r - 1) * L : ℕ) : ℤ) + (A.card : ℤ)) ?_
  refine filter_congr fun j hj => ?_
  rw [dite_eq_left hj]
  rfl

theorem read_cut (f : Last.Test n m d K ((r - 1) * L) L)
    (σ : Equiv.Perm (Fin n)) :
    readCut f (chainSets n m d K L r σ) = f.cut σ := by
  classical
  unfold readCut Last.Test.cut
  refine congrArg (fun A : Finset ℤ => -(((r - 1) * L : ℕ) : ℤ) + (A.card : ℤ)) ?_
  refine filter_congr fun j hj => ?_
  rw [dite_eq_left hj]
  rfl

/-- Theorem 57′ with a single prescribed designation. The moment input
is the ordinary uniform-chain moment. The exception input is the
probability in the uniform designation experiment. -/
theorem prescribed57 {c : Fin n → ℝ} {S h A e : ℝ}
    (U : Last.Long r n t u d m K L c S h A) (ht : 2 ≤ t)
    (f : Last.Test n m d K ((r - 1) * L) L)
    (p : Prescription) {G : Finset (Fin n)} (hG : G ⊆ p.side n m) (hnG : G.Nonempty)
    {rep : Finset ℕ} (hrep : rep ⊆ range r) (hrep2 : rep.card = 2)
    (moment : (5 * (r : ℝ)) * avg n m (fun σ => (f.cut σ : ℝ) ^ 16) ≤ A * S ^ 16)
    (exc : Last.dmean n m t u (fun H R => by classical exact if f.NoPartition r rep H R then 0 else 1)
      (fun _ => 1) ≤ e)
    {F : Finset (Fin n) → Finset (Fin n) → Fin r → ℝ → (Fin r → ℝ) → ℝ}
    (hF : ∀ H R i, Last.Comp.Smo (F H R i) A)
    (hn : ∀ H R, ∀ x : Fin r → ℝ, ∑ i, x i = 0 → ∀ z : Fin r → ℝ,
      ∑ i, z i ≤ 0 → ∑ i, F H R i (z i) x ≤ 0) :
    ∑ i : Fin r, Last.dmean n m t u (pin p m G) (fun σ =>
      √m * Last.Comp.barP i
        (Last.freeQ m c (σ • Last.holes n m t) (σ • Last.reps n (u + t - 1)))
        (F (σ • Last.holes n m t) (σ • Last.reps n (u + t - 1)) i
          (f.rowCut (Last.repN t u rep i) σ / √m))
        (Last.freeY m c (σ • Last.holes n m t) (σ • Last.reps n (u + t - 1))
          (σ • Last.rowPos n m d (Last.repN t u rep i) K))) ≤
      (r * Last.Comp.cst r (6 * A) + r * (6 * A)) * (Last.Comp.Rr S h √m +
        (√m + ((r - 1) * L : ℕ)) *
          (pinCap p n m t u * e)) := by
  classical
  let s := frameOf U.frame
  obtain ⟨nonneg, mass⟩ := pin_probability p s ht hG hnG
  let Q := fun σ : Equiv.Perm (Fin n) =>
    if f.NoPartition r rep (σ • Last.holes n m t) (σ • Last.reps n (u + t - 1)) then
      (0 : ℝ) else 1
  have eq : Last.dmean n m t u
      (fun H R => if f.NoPartition r rep H R then 0 else pin p m G H R) (fun _ => 1) =
      dmean n m t u (pin p m G) Q := by
    unfold Last.dmean dmean
    apply avg_congr
    intro σ _
    simp only [Q, holes, Last.holes, reps, Last.reps]
    split_ifs <;> simp
  have exc' := designation_event p s ht hnG Q (fun σ _ => by dsimp only [Q]; split <;> norm_num)
    (show avg n m Q ≤ e by simpa [Q, Last.dmean] using exc)
  have hmom (i : ℕ) (_ : i < r) : Last.dmean n m t u (pin p m G)
      (fun σ => (f.rowCut (Last.repN t u rep i) σ : ℝ) ^ 16) ≤ A * S ^ 16 := by
    have hD : Last.repN t u rep i = u + t - 1 ∨ Last.repN t u rep i = 0 := by
      unfold Last.repN
      split <;> simp
    have hm := prescribed_row_moment p s ht hD hG hnG
      (fun X => (readCut f X : ℝ) ^ 16) (fun _ => by positivity)
      (show avg n m (fun σ => (readCut f (chainSets n m d K L r σ) : ℝ) ^ 16) ≤
        avg n m (fun σ => (f.cut σ : ℝ) ^ 16) by simp only [read_cut, le_refl])
    simp only [read_rowCut] at hm
    exact hm.trans moment
  exact Last.theorem57_test U f hrep hrep2 nonneg mass.le hmom
    (eq.trans_le exc') hF hn

end Last.Signs
