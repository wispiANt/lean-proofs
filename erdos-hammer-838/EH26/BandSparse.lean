module

public import EH26.BandPair

/-! The sparse observation, with a rational inverse
square degree threshold. The expectation is over the true label. -/

@[expose] public section
namespace EH26.Band.Posterior
open Erdos838.Geometry Erdos838.Core

variable {k d : Nat} {F : Frame k d} (P : Posterior F)
variable {t : Nat} {s γ τ : Rat}

theorem high_mean (pg : 0 ≤ γ) (pt : 0 ≤ τ) (sparse : ∀ i < F.q, P.density i ≤ τ) :
    P.double (P.highCost γ) ≤ γ*τ := by
  unfold highCost
  rw [P.double_sum _ (P.high γ)]
  have bound (i : Nat) (hi : i ∈ List.range F.q) :
      P.double (fun x y => P.high γ x y i) ≤ γ*τ*P.density i := by
    unfold high
    rw [P.double_scale,double]
    simp only [P.scale,P.scaleR]
    have h := Rat.mul_le_mul_of_nonneg_right (sparse i (List.mem_range.mp hi)) (P.density_nn i)
    rw [Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_left h pg
  have a := total_le (List.range F.q) _ _ bound
  rw [total_mul] at a
  exact Rat.le_trans a (by
    have := Rat.mul_le_mul_of_nonneg_left P.density_total (Rat.mul_nonneg pg pt)
    rwa [Rat.mul_one] at this)

noncomputable def progress (ht : 0 < t) :=
  P.avg (fun x => F.potential P.xs - F.potential (P.cell ht x))

theorem low_mean (ht : 0 < t) (ps : 0 ≤ s) :
    P.double (P.lowCost ht s) ≤ s * P.progress ht := by
  rw [progress,← P.scale,double]
  apply P.mono
  intro x _
  rw [← P.drop_total,← total_mul]
  unfold lowCost
  rw [P.sum _ (P.low ht s x)]
  apply total_le
  intro i _
  by_cases b : P.degree x i ≤ s
  · simp only [low,if_pos b,P.scale]
    rw [Rat.mul_comm s]
    exact Rat.mul_le_mul_of_nonneg_left b (P.drop_nn ht x i)
  simp only [low,if_neg b,P.const]
  exact Rat.mul_nonneg ps (P.drop_nn ht x i)

theorem ties_mean (ht : 0 < t) (many : 16*(F.q+1) ≤ t) :
    P.double (P.tiesCost t) ≤ 1/8 := by
  unfold tiesCost
  rw [P.double_sum _ (fun x y i => P.tie t i x y)]
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr ht)
  rw [← total_mul]
  have a := total_le (List.range (F.q+1)) (fun i => (t:Rat)*P.double (P.tie t i))
    (fun _ => 2) (fun i _ => P.ties ht i)
  rw [total_const,List.length_range] at a
  have b := Rat.natCast_le_natCast.mpr many
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at b
  have e : (1:Rat)/8*8 = 1 := Rat.div_mul_cancel (by decide)
  apply Rat.le_trans a
  apply Rat.le_of_mul_le_mul_right _ (show (0:Rat) < 8 by decide)
  rw [Rat.mul_assoc (t:Rat),e]
  grind

theorem same_mean (light : ∀ x ∈ P.xs, P.μ x ≤ 1/4) :
    P.double (fun x y => bit (x = y)) ≤ 1/4 := by
  apply P.bound
  intro x hx
  rw [P.diagonal hx]
  exact light x hx

theorem sparse_step (ht : 0 < t) (many : 16*(F.q+1) ≤ t)
    (light : ∀ x ∈ P.xs, P.μ x ≤ 1/4)
    (ps : 0 ≤ s) (pg : 0 ≤ γ) (pt : 0 ≤ τ)
    (big : 1 ≤ γ*(s*s)) (small : γ*τ ≤ 1/8)
    (sparse : ∀ i < F.q, P.density i ≤ τ) :
    1 ≤ 4*s*P.progress ht := by
  have m := P.double_mono (f:=fun _ _ => 1) (g:=fun x y =>
    bit (x = y) + P.tiesCost t x y + P.highCost γ x y +
      P.lowCost ht s x y + P.lowCost ht s y x)
    (fun _ hx _ hy => P.split_pair ht ps pg big hx hy)
  simp only [P.double_const,P.double_add,← P.swap (P.lowCost ht s)] at m
  have a := P.same_mean light
  have b := P.ties_mean ht many
  have c := P.high_mean pg pt sparse
  have l := P.low_mean ht ps
  have q : (1:Rat)/4*4 = 1 := Rat.div_mul_cancel (by decide)
  have r : (1:Rat)/8*8 = 1 := Rat.div_mul_cancel (by decide)
  grind

end EH26.Band.Posterior
