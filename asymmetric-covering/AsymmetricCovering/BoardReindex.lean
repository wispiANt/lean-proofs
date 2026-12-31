module
public import AsymmetricCovering.BoardLine
public import AsymmetricCovering.BoardEnergy
public import AsymmetricCovering.Degrees
public import AsymmetricCovering.ShiftSum
set_option synthInstance.maxSize 4096

/-! Live-vertex reindexing for the reserved matching. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.Tower
open Finset Cells
open scoped Classical
noncomputable section
variable {F I K U : Type} [Field F] [Field I] [Field K] [DecidableEq I]
  [Fintype I] [Fintype Iˣ] [Fintype Fˣ] [Fintype U] [Fintype K]
variable (T : Tower F I K) (W : Finset K)
abbrev Choice (I : Type) [Field I] {K : Type} (W : Finset K) := Iˣ × W

abbrev Draw (F I K U : Type) [Field F] :=
  (I → Space I K → Bool) × (I → Space I K → Bool) × Exclusions F I K U

def seed (s : Draw F I K U) : Seeds I K (Choice I W) :=
  ⟨fun i z => s.1 i z = true,fun i z => s.2.1 i z = true,fun u => u.1.val,
   fun u => u.2.val,fun u => u.1.ne_zero⟩

def system (d : ℕ) (s : Draw F I K U) :=
  (T.secondOffers (seed W s) U d).board univ (T.liveSet (seed W s) s.2.2) s.2.2

def sample (s : Draw F I K U) (x : Point I K U) (κ : Iˣ) :=
  (s.2.1 (x.1.1 + κ.val),s.2.2)

def lineSample (s : Draw F I K U) (x : Point I K U) (κ : Iˣ) (a : Dir F I) :
    LineSample F I K U :=
  (fun u => s.1 x.1.1 (x.2 + ray T.frame a u),sample s x κ)

theorem point_index (d : ℕ) (s : Draw F I K U) (x : Point I K U)
    (hv : Sum.inl x ∈ (T.system W d s).live) :
    (T.system W d s).deg (.inl x) =
      ∑ κ : Iˣ, ∑ w ∈ W, T.allowed κ.val x.2 x.1.2 (sample s x κ) w := by
  have h : (seed W s).reserved x.1.1 x.2 := (mem_filter.mp hv).2
  unfold system secondOffers
  rw [Web.initial_point,Fintype.sum_prod_type]
  refine sum_congr rfl fun κ _ => ?_
  rw [← sum_attach W (fun w => T.allowed κ.val x.2 x.1.2 (sample s x κ) w)]
  refine sum_congr rfl fun w _ => ?_
  unfold Web.eligible allowed
  simp only [T.eligibility,h,true_and]
  congr 1

theorem line_index (d : ℕ) (s : Draw F I K U) (x : Point I K U)
    (u : Choice I W) (a : Dir F I) (hx : first x.2 = 0)
    (hv : Sum.inr (u,a,x) ∈ (T.system W d s).live) :
    (T.system W d s).deg (.inr (u,a,x)) =
      ∑ b, T.lineCheck x.2 u.2.val a x.1.2 u.1.val (T.lineSample s x u.1 a) b := by
  have h : T.passes u.1.val x.2 u.2.val x.1.2 (sample s x u.1).1 (sample s x u.1).2 a :=
    (mem_filter.mp hv).2
  unfold system secondOffers
  rw [Web.initial_line]
  have hf := fiber T.frame a x hx
  rw [show (univ.filter fun y => (T.secondWeb U).line a y = x) =
      univ.image (fun b => (x.1,x.2 + ray T.frame a b)) from hf,sum_image]
  · refine sum_congr rfl fun b _ => ?_
    unfold Web.eligible lineCheck
    simp only [T.eligibility]
    have ht := T.live_rem x.2 u.2.val a x.1.2 u.1.ne_zero b _ _ h
    apply if_congr _ rfl rfl
    exact and_congr_right fun _ => ht
  · intro b _ v _ he
    exact ray_inj T.frame a (add_left_cancel (congrArg Prod.snd he))

end
end AsymmetricCovering.Geometry.Tower
