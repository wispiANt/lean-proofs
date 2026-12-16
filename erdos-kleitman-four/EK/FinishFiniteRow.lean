module

public import EK.FinishFiniteAlgebra
public import EK.SquareRow

@[expose] public section


open Finset EMC
noncomputable section
namespace EK.FinishFinite
open EK.Refined EK.Finite EK.Finite.Box EK.GlobalSpec EK.Counting

variable {k : ℕ} {F : Family k} {v : Row}

private def dq (k : ℚ) := (k-1)/(3*k)
private def uq (k : ℚ) := dq k*(k-2)/(3*k-1)
private def kq (k j : ℚ) := j*(n k-j)/(n k*(n k-1))
private def q (v : Row) := -2*v.M/(1+v.M*v.M)
private def sig (v : Row) := (1-v.M*v.M)/(1+v.M*v.M)
private def aq (v : Row) := 3/5*(1-q v)*v.B
private def Dq (k : ℚ) (v : Row) := v.J^2/(2*v.B)-dq k
private def Hq (k : ℚ) (v : Row) :=
  (v.C-(1-q v)*(v.W-v.B*v.tau^2)-q v*Dq k v)/sig v
private def Vq (k : ℚ) := 2*k/(9*k-3)

private lemma cast_A : (aq v:ℝ) = (Square.params k v).A₂ := by
  unfold aq q Square.Params.A₂ Square.Params.Q Square.params
  push_cast
  simp [sq]

private lemma cast_D : (Dq k v:ℝ) = (Square.params k v).D := by
  unfold Dq dq Square.Params.D Square.params d
  push_cast
  rfl

private lemma cast_H : (Hq k v:ℝ) = (Square.params k v).H := by
  unfold Hq q sig Square.Params.H
  push_cast
  rw [cast_D]
  simp [Square.Params.Q,Square.Params.σ,Square.params,sq]

set_option maxHeartbeats 1000000 in
theorem raw_nonneg (hk : 4 ≤ k) (hf : NoFour F) (hs : Shifted F)
    (hy : ∀ X ∈ layer k univ, 0 ≤ Slope.Y F X)
    {y : ℚ} (hv : v ∈ rows k y) (hsig : signs k (g k y) v = true) :
    0 ≤ rawValue F (g k y) v := by
  have h := Square.row_bound hk hf hs hy hv hsig
  obtain ⟨h2,h3,h4⟩ := Square.moment_values F (by omega : 3 ≤ k) (by omega)
  obtain ⟨s2,s3,s4⟩ := Square.moment_values F (by omega : 3 ≤ k+1) (by omega)
  simp only [Nat.cast_add, Nat.cast_one] at s2 s3 s4
  let X := moment (n k) k
  let Y := moment (n k) ((k:ℚ)+1)
  let c := coeff k (ind F)
  have e := expansion k (g k y) v (dq k) (uq k) (kq k k) ( (k+1 : ℚ)*(n k-k-1)/(n k*(n k-1)) )
    X.1 X.2.1 X.2.2 Y.1 Y.2.1 Y.2.2 (Square.slope v) (aq v)
    (Square.heightQ k v) (Square.intercept k v) (Dq k v) (Hq k v) (Vq k)
    (density F k) (density (univ \ F) (k+1)) (three (tri F)) (mass F)
    (GlobalSpec.weight F) (S c 2) (S c 3) (S c 4) (kap_pos hk F (g k y) v) h2
  refine le_of_le_of_eq ?_ e.symm
  have ed : (dq k : ℝ) = d k := by unfold dq d; push_cast; rfl
  have eu : (uq k : ℝ) = u k := by unfold uq; push_cast; rw [ed]; rfl
  have ev : (Vq k : ℝ) = Square.V k := by unfold Vq Square.V; push_cast; rfl
  rw [ed,eu,ev,cast_A (k:=k),cast_H,cast_D,Square.slope_cast (k:=k)]
  dsimp only [Square.correctionBound] at h
  rw [show n k-((k:ℚ)+1) = n k-k-1 by ring] at s2
  rw [h3,h4,s2,s3,s4,← density_avg] at h
  exact h

end EK.FinishFinite
