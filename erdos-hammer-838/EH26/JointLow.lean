module

public import EH26.JointCover

/-! Lower detection and its converse use disjoint hypotheses. If detection
never succeeds, all slightly higher prices admit marked products for
every sufficiently large k. This implication is unconditional. -/

@[expose] public section
namespace EH26.Joint
open EH25.Opt Erdos838.Core EH26.Geo.Words.Game EH26.Cofinal EH26.Tail
open EH26.Sweep.Scalar.Field.Uni.R.Enum

def blocked (x : Rat) (k i : Nat) :=
  decide (100 ≤ k ∧ x+12*step k ≤ 1/2) && !hit x (step k) k i

def low (x : Rat) (n : Nat) :=
  let p := Code.split n
  decide (x < 1/8) || blocked x p.1 p.2

/-- A single prescribed strict price and entropy at each cheap level.
No law or game is required near or above the half incumbent. -/
def Lift :=
  ∀ k, 100 ≤ k → ∀ z, z+11*step k ≤ 1/2 → Geo.tests.aboveInf z → Near k z

variable {x y z : Rat}

theorem low_iff :
    (∃ n, low x n = true) ↔ x < 1/8 ∨ ∃ k i, blocked x k i = true := by
  constructor
  · rintro ⟨n,h⟩
    exact (Bool.or_eq_true _ _ |>.mp h).imp of_decide_eq_true (fun b => ⟨_,_,b⟩)
  rintro (h|⟨k,i,b⟩)
  · exact ⟨0,by simp [low,h]⟩
  obtain ⟨n,e⟩ := Code.onto k i
  exact ⟨n,by simp [low,e,b]⟩

theorem small_steps (lt : x < y) :
    Eventually (fun k => 100 ≤ k ∧ x+12*step k ≤ y) := by
  obtain ⟨K,_,_,a⟩ := Log.huge _ 48 (show 0 < y-x by grind) 100
  refine ⟨K+100,fun k hk => ⟨by omega,?_⟩⟩
  have b := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (show K ≤ k by omega))
    (show 0 ≤ y-x by grind)
  have p : 0 < (k:Rat) := Rat.natCast_pos.mpr (by omega)
  have t : step k*k = 4 := Rat.div_mul_cancel (Rat.ne_of_gt p)
  apply Rat.le_of_mul_le_mul_right _ p
  grind

theorem full (lt : x < z) (capZ : z ≤ 1/2) (no : ¬∃ n, low x n = true) :
    0 < z ∧ Full z := by
  have px : 0 ≤ x := by
    have : ¬ x < 1/8 := fun q => no (low_iff.mpr (.inl q))
    grind
  refine ⟨by grind,(small_steps lt).map ?_⟩
  rintro k ⟨hk,b⟩
  obtain ⟨i,e⟩ := Render.stabilizes (Family.all k)
  have a : hit x (step k) k i = true := by
    apply Classical.byContradiction
    intro miss
    have m : x+12*step k ≤ 1/2 := Rat.le_trans b capZ
    exact no (low_iff.mpr (.inr ⟨k,i,by simp [blocked,hk,m,miss]⟩))
  exact price_of_hit px (step_pos hk) capZ b (e i (Nat.le_refl _)) a

theorem full_bound (pz : 0 < z) (h : Full z) : Bound Marked z := by
  obtain ⟨K,e⟩ := h
  obtain ⟨a,m,w,p,d,l,u⟩ := e (K+100) (by omega)
  have := scale_floor (k:=K+100) (by omega)
  exact ⟨pz,_,by omega,a,m,w,p,d,_,by grind,l,u⟩

/-- The opposite implication. A passing trial has a strict margin
below the lower limit, assuming only cheap extraction. -/
theorem floor (h : Lift) {n} (a : low x n = true) :
    ∃ b > x, ∀ z, Geo.tests.aboveInf z → b ≤ z := by
  rcases low_iff.mp ⟨n,a⟩ with t|⟨k,i,u⟩
  · exact ⟨1/8,t,Geo.eighth⟩
  obtain ⟨w,miss⟩ := (Bool.and_eq_true _ _).mp u
  obtain ⟨hk,c⟩ := of_decide_eq_true w
  by_cases px : 0 ≤ x
  · have p := step_pos hk
    refine ⟨x+step k,by grind,?_⟩
    rintro z ⟨b,l,s⟩
    apply Classical.byContradiction
    intro no
    have f := h k hk (x+step k) (by grind) ⟨b,by grind,s⟩
    have yes := hit_of_near (by omega) px p Rat.le_refl f i
    simp [yes] at miss
  exact ⟨1/8,by grind,Geo.eighth⟩

end EH26.Joint
