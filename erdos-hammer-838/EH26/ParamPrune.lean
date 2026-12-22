module

public import EH26.ParamGain

/-! Uniform pruning costs at the same grid, including the passive
vector count and the segment stopping exponents. -/

@[expose] public section
namespace EH26.Param
open Geo.Words.Game.Marker Cells Cells.Grid Registers
open Extract (penalty penalty_pos tol tol_pos)

def cutError (B S C K d : Nat) :=
  ((B:Rat)+multiplier B+2*C)/logL d +
  (S:Rat)*precision (Scale.scale K B S d) +
  (C:Rat)*(vectors B d*precision (Scale.scale K B S d))

structure Cheap {X : Type} (p : Registers.Pruning X) (B S C K q d : Nat) (ρ : Rat) : Prop where
  leaves : p.B ≤ B
  threshold : p.ρ ≤ ρ
  old : p.δ*logL d ≤ 1
  stopped : p.stopping ≤ (S:Rat)*precision (Scale.scale K B S d)
  paths : p.paths.budget ≤ trunc B q d + (C:Rat)/logL d
  discards : p.discard.budget ≤ (C:Rat)/logL d +
    (C:Rat)*(vectors B d*precision (Scale.scale K B S d))

variable {X : Type} {p : Registers.Pruning X} {B S C K q d k b : Nat} {ρ : Rat}

theorem Cheap.bound (v : Cheap p B S C K q d ρ) (pd : 0 < d) (h : q ≤ d)
    (g : (largest B d:Rat)^2 ≤ d) :
    (p.B:Rat)*p.ρ + p.extra ≤ (B:Rat)*ρ + cutError B S C K d := by
  have s := v.stopped
  have t := v.discards
  have a := v.paths
  have r := trunc_bound B pd h g
  have y := Rat.natCast_le_natCast.mpr v.leaves
  have z := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right y p.new_nn)
    (Rat.mul_le_mul_of_nonneg_left v.threshold Rat.natCast_nonneg)
  have l : (p.B:Rat)*p.δ ≤ (B:Rat)/logL d := by
    apply Rat.le_of_mul_le_mul_right _ (lpos d)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (lpos d)),Rat.mul_assoc]
    have u := Rat.mul_le_mul_of_nonneg_left v.old (Rat.natCast_nonneg (a:=p.B))
    rw [Rat.mul_one] at u
    exact Rat.le_trans u y
  rw [Registers.Pruning.extra,cutError]
  simp only [Rat.div_def] at t a r l ⊢
  grind

theorem cheap_limit (B S C K : Nat) {ε : Rat} (pe : 0 < ε) :
    Eventually fun d => cutError B S C K d ≤ ε := by
  have u := quotient_pos pe (by decide : (0:Rat) < 2)
  obtain ⟨t,v⟩ := small_precision ((S:Rat)+C) _ u
  obtain ⟨w,_,_,j⟩ := EH25.Opt.Log.huge _ ((B:Rat)+multiplier B+2*C) u 0
  obtain ⟨D,r⟩ := Grid.eventual K B S B t
  obtain ⟨E,e⟩ := grows w
  refine ⟨D+E, fun d hd => ?_⟩
  have a := (e d (by omega)).2.1
  have f := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr a) (Rat.le_of_lt u)
  obtain ⟨_,_,_,_,l,m⟩ := r d (by omega)
  have i := Rat.mul_le_mul_of_nonneg_left l (Rat.natCast_nonneg (a:=S))
  have o := Rat.mul_le_mul_of_nonneg_left (m _ (Nat.le_refl _)) (Rat.natCast_nonneg (a:=C))
  have h : ((B:Rat)+multiplier B+2*C)/logL d ≤ ε/2 := by
    apply Rat.le_of_mul_le_mul_right _ (lpos d)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (lpos d)),Rat.mul_comm (ε/2)]
    exact Rat.le_trans (Rat.le_of_lt j) f
  have y : ε/2*2 = ε := Rat.div_mul_cancel (by decide)
  dsimp only [cutError]
  grind

/-- The positive retained-mass threshold is fixed before the sample
size, the number of slots, the formats, or the evaluator precision. -/
def Keeps (k b B : Nat) (ρ : Rat) :=
  2*penalty b*((B:Rat)*ρ) ≤ tol k/2

theorem retention (hk : 8 ≤ k) (b B : Nat) :
    ∃ ρ : Rat, 0 < ρ ∧ ρ ≤ 1 ∧ Keeps k b B ρ := by
  obtain ⟨t,h⟩ := small_precision (2*penalty b*(B:Rat)) _
    (quotient_pos (tol_pos hk) (by decide : (0:Rat) < 2))
  refine ⟨precision t,Rat.inv_pos.mpr (Scale.pos _),(precision_range _).2,?_⟩
  unfold Keeps
  rwa [← Rat.mul_assoc]

theorem pruning (hk : 8 ≤ k) (hρ : Keeps k b B ρ) (S C K : Nat) :
    Eventually fun d => ∀ q ≤ d, ∀ (X : Type) (p : Registers.Pruning X),
      Cheap p B S C K q d ρ →
      2*penalty b*((p.B:Rat)*p.ρ+p.extra) ≤ tol k := by
  have p : 0 < 2*penalty b := by
    unfold penalty
    have := Rat.natCast_nonneg (a:=b)
    grind
  have u := quotient_pos (quotient_pos (tol_pos hk) (by decide : (0:Rat) < 2)) p
  apply ((grid_ready B).and (cheap_limit B S C K u)).map
  intro d e q h X z v
  have a := Rat.mul_le_mul_of_nonneg_left (v.bound e.1.1 h e.1.2) (Rat.le_of_lt p)
  apply Rat.le_trans a
  have r := Rat.mul_le_mul_of_nonneg_right e.2 (Rat.le_of_lt p)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p)] at r
  have s : tol k/2*2 = tol k := Rat.div_mul_cancel (by decide)
  unfold Keeps at hρ
  grind

end EH26.Param
