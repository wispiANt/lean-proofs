module

public import Shift335
public import OddPattern335

@[expose] public section

noncomputable section
open Classical Matrix Filter Topology
namespace Trees335.Odd

variable {s : ℕ}

/-- Scale of the low positive eigenvalue. -/
def scale (s m : ℕ) := Real.sqrt ((m:ℝ)/(4*s+1))

theorem scale_sq (s m : ℕ) : (scale s m)^2 = (m:ℝ)/(4*s+1) :=
  Real.sq_sqrt (by positivity)

theorem scale_tendsto (s : ℕ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun i => scale s (m i)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp
    (Tendsto.atTop_div_const (by positivity : (0:ℝ) < 4*s+1)
      (tendsto_natCast_atTop_atTop.comp hm))

def Pattern.cost (P : Pattern s) : ℝ :=
  (s:ℝ)*P.t*(1-P.t) - (1-2*P.t)^2/16 + (P.value:ℝ)/144

def Pattern.limitMatrix (P : Pattern s) : Matrix (Fin s) (Fin s) ℝ :=
  shifted P.A (fun i => (P.f i : ℝ)) P.g P.d 0 0

section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {C : Set V}
    (x : Option (Fin s) ≃ C) {m : ℕ}

theorem pattern_cost (size : Fintype.card V = m+1)
    (tree : G.IsTree) (cover : G.IsVertexCover C)
    (noHigh : ∀ i j, ¬ G.Adj (x (some i)) (x (some j))) :
    let P := pattern x G m
    P.cost = (P.limitMatrix^2).trace + 4*P.limitMatrix.trace^2 := by
  dsimp only [Pattern.limitMatrix]
  rw [pattern_d, pattern_A]
  exact (score_of_cover x size tree cover noHigh (pattern x G m).g).symm

theorem pattern_threshold [DecidableEq V] (tree : G.IsTree) (cover : G.IsVertexCover C)
    (noHigh : ∀ i j, ¬ G.Adj (x (some i)) (x (some j)))
    (P : Pattern s) (fixed : pattern x G m = P)
    {z : ℝ} (hw : 0 < scale s m)
    (hy : 0 < 4*(scale s m)^2+z)
    (pivotPos : P.d < 3*(scale s m)^2 + z) (i : Fin s) :
    z < ((positives G)[i.val]?.getD 0)^2 - (2*scale s m)^2 ↔
    negDim (z • (1 : Matrix (Fin s) (Fin s) ℝ) -
      shifted P.A (fun j => (P.f j : ℝ)) P.g P.d z (scale s m)⁻¹) (i.val+1) := by
  subst P
  rw [pattern_d, pattern_A]
  rw [pattern_d, lowOffset_eq, ← scale_sq] at pivotPos
  exact shifted_count x tree cover noHigh hw (scale_sq _ _) hy (by linarith) i
end

/-- The loss of every family with a fixed pattern converges to its explicit
integer score after rescaling, including at repeated spectral roots. -/
theorem fixed_loss {m : ℕ → ℕ} {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i)) (C : ∀ i, Set (V i)) (x : ∀ i, Option (Fin s) ≃ ↥(C i))
    (P : Pattern s) (hm : Tendsto m atTop atTop)
    (data : ∀ᶠ i in atTop, Fintype.card (V i) = m i + 1 ∧ (G i).IsTree ∧
      (G i).IsVertexCover (C i) ∧ (∀ j k, ¬ (G i).Adj (x i (some j)) (x i (some k))) ∧
      pattern (x i) (G i) (m i) = P) :
    Tendsto (fun i => 16*(scale s (m i))^2 *
      sqLoss (positives (G i)) s (2*scale s (m i)) (scale s (m i))) atTop (𝓝 P.cost) := by
  have h : P.A.IsHermitian ∧
      P.cost = (P.limitMatrix^2).trace + 4*P.limitMatrix.trace^2 := by
    obtain ⟨i,hi,ht,hc,hn,eq⟩ := data.exists
    rw [← eq]
    exact ⟨highMatrix_hermitian _ _ _, pattern_cost (x i) hi ht hc hn⟩
  have hw := scale_tendsto s hm
  have len : ∀ᶠ i in atTop, (positives (G i)).length ≤ s+1 := by
    filter_upwards [data] with i e
    have bound := positive_count_le_cover e.2.2.1
    rw [← Set.fintypeCard_eq_ncard, ← Fintype.card_congr (x i)] at bound
    simpa using bound
  rw [h.2]
  refine spectral_loss (P := fun i => positives (G i)) h.1
    (fun j => (P.f j : ℝ)) P.g P.d hw len
    (Eventually.of_forall fun i => positives_nonneg (G i)) ?_ ?_
  · filter_upwards [data,len] with i e le
    rw [positive_mass e.2.1 le, e.1, Nat.add_sub_cancel, scale_sq, mul_comm (s:ℝ)]
    exact (mul_div_cancel₀ _ (by positivity : 4*(s:ℝ)+1 ≠ 0)).symm
  · intro j z
    filter_upwards [data, hw.eventually (eventually_gt_atTop 0),
      hw.eventually (eventually_gt_atTop (1-z)), hw.eventually (eventually_gt_atTop (P.d-z+1))]
        with i e pos a b
    obtain ⟨_,tree,cover,noHigh,eq⟩ := e
    apply pattern_threshold (x i) tree cover noHigh P eq pos _ _ j
    · nlinarith [sq_nonneg (scale s (m i) - 1)]
    · nlinarith [sq_nonneg (scale s (m i) - 1)]
end Trees335.Odd
