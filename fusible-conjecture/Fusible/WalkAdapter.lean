-- `WalkAdapter`: the Walk slot of `Integration`.
module

public import Fusible.Integration
public import Fusible.S3Core
public import Fusible.S3Project
public import Fusible.Walk6

@[expose] public section

/-! `Integration.Walk` is `Local … → Exit V r l H` (conclusion (12)).
Exit consists of two kinds of facts:

* the objects of the visit: the strict lag of V, its limit core a with α = S^j a, a ≥ 1,
  the first infinite point N above a and the threshold lag s of (10) for the stage-one
  core of U. These are proved here from `Local` with S3Core and
  S3Project;
* the visit itself and the four inequalities of (12) (the
  count closing at (12)). No module formalizes the column induction of (start,
  carry, one and two lowerings with resets); it is the one named input `ColumnWalk`.

Nothing in Integration is restated. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.WalkAdapter
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
noncomputable section

/-- **Named input.** For the column-l ceiling core of V and the
stage-one projection Y = (a+N)/2 of its core a (b = 1 since U is exact omega),
the reference r reaches Y with precision K and elapsed time d satisfying (12):
K ≥ m_A + 1 − δ_A, K − s ≥ σ − 1 + j_A − δ_B, d + K ≥ l − 1, δ_A + δ_B ≤ 1, where
m_A = `S3Core.clock l p i` and σ = H − l. The core and the projection are unique
(`StrictCharts.lag_unique`, `S3Core.core_unique`, `S3Project.Lag.unique`, `First.unique`),
so quantifying over them asks nothing beyond the argument. -/
def ColumnWalk : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ (c : S3Core.CeilingCore P v V l) {s : ℕ} {N : ℚ},
    S3Project.Projection omegaBaseOne c.core s N → N ≤ V →
    ∃ d k δA δB : ℕ, CellTrace 2 r d (cellR ((c.core + N) / 2) k) ∧ δA + δB ≤ 1 ∧
      S3Core.clock l c.p c.i + 1 ≤ hmax ((c.core + N) / 2) + 1 + k + δA ∧
      s + (H - l) + c.j ≤ hmax ((c.core + N) / 2) + 1 + k + 1 + δB ∧
      l ≤ d + (hmax ((c.core + N) / 2) + 1 + k) + 1

/-- The successor run `Splits.sj x j` of S3Core is the iterate `S^[j] x` of Exit. -/
theorem iter_S {x : ℚ} (fx : IsFusible x) : ∀ j : ℕ,
    S^[j] x = Splits.sj x j ∧ IsFusible (S^[j] x) ∧ hmax (S^[j] x) = hmax x + j
  | 0 => ⟨by simp [Splits.sj], fx, rfl⟩
  | j+1 => by
    obtain ⟨e, f, h⟩ := iter_S fx j
    rw [Function.iterate_succ_apply']
    have gs : S (S^[j] x) = S^[j] x + 1 / 2 ^ (hmax (S^[j] x) + 1) := rfl
    have fs := succ_eq f
    have hs := hmax_succ f
    rw [gs]
    refine ⟨?_, fs.1, by rw [hs]; omega⟩
    rw [h, e, Splits.sj_c, Splits.sj_c, ← add_assoc, pow_succ]
    ring

/-- The core of a stage at least 1 is at least 1 (a run cannot cross the limit 1). -/
theorem core_one {P v A : ℚ} {k : ℕ} (c : S3Core.CeilingCore P v A k) : 1 ≤ c.core := by
  by_contra hlt
  have lt := Walk6.run_below_limit c.limit.1 R2.one_fus S3Core.one_not_succ (not_le.mp hlt) c.j
  rw [c.run] at lt
  linarith [c.lag.2.1]

/-- V is at most v+1 (indeed at most r − d < v+1). -/
theorem V_le {P v X V r : ℚ} {n D l H : ℕ} (data : Integration.Local P v X V r n D l H) : V ≤ v + 1 := by
  have lt : r - (v + 1 - Integration.width v n) < Integration.width v n := data.widthOK.2.1
  have wpos : 0 < Integration.width v n := by rw [Integration.width_eq]; exact bit_pos _
  linarith [data.sum, data.highX]

/-- **The Walk slot, PROVED UNDER `ColumnWalk`.** -/
theorem walk_proved (hCol : ColumnWalk) : Integration.Walk := by
  intro P v X V r n D l H data
  obtain ⟨c⟩ := S3Core.ceiling_core data.ih data.belowV.le (V_le data) data.infiniteV data.gridV
  have fa : IsFusible c.core := c.limit.1
  have a1 : 1 ≤ c.core := core_one c
  have aα : c.core ≤ c.stage := by
    have h := S3Core.sj_ge c.core c.j
    rwa [c.run] at h
  have aV : c.core < V := by linarith [c.above]
  obtain ⟨s, N, pr, NV⟩ := S3Project.projection data.ih omegaBaseOne fa a1 aV data.belowV.le
    ((orderedOmegaDerivative_one_iff V).mpr data.infiniteV)
  obtain ⟨d, k, δA, δB, tr, hδ, h1, h2, h3⟩ := hCol data c pr NV
  obtain ⟨⟨lagLo, lagHi⟩, ⟨aN, wN, firstN⟩, -⟩ := pr
  have one : (omegaBaseOne : OmegaBase).val = 1 := rfl
  have hm : S3Core.clock l c.p c.i = l + 1 - c.p - (if c.i = 0 then 0 else 1) := by
    unfold S3Core.clock; split_ifs <;> omega
  refine ⟨c.stage, c.core, N, c.p, c.i, c.j, s, d, k, δA, δB, c.lag, c.limit, a1, aα,
    ((iter_S fa c.j).1.trans c.run).symm, aN, (orderedOmegaDerivative_one_iff N).mp wN,
    fun z az iz => firstN z az ((orderedOmegaDerivative_one_iff z).mpr iz),
    by linarith [lagLo, one], fun t ht => by linarith [lagHi t ht, one], tr, ?_⟩
  dsimp only
  rw [← hm]
  exact ⟨hδ, by omega, by omega, by omega⟩

#print axioms iter_S
#print axioms core_one
#print axioms V_le
#print axioms walk_proved

end
end FusibleNumber.TheoremC.HeightBridge.EB.WalkAdapter
