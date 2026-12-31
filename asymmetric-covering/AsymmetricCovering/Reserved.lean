module
public import AsymmetricCovering.Universe
public import AsymmetricCovering.Actions

set_option synthInstance.maxSize 2048
/-! Reserved-state matching in Ye §5.3. A cell contains the entire
short-label table for a given row and normalized long increment. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.Tower
open Finset
open scoped Classical
noncomputable section
variable {F I K U W : Type} [Field F] [Field I] [Field K] [DecidableEq I]
  [Fintype I] [Fintype Fˣ] [DecidableEq Fˣ] [DecidableEq K]
  [Fintype K] [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]

abbrev Point (I K U : Type) := (I × (I → U)) × Space I K
abbrev Exclusions (F I K U : Type) [Field F] := I × K → Set (Fˣ × U)
abbrev Nodes (F I K U W : Type) [Field F] :=
  Web.Vertex (Point I K U) (Dir F I) (Point I K U) W

structure Seeds (I K W : Type) [Field I] where
  reserved : I → Space I K → Prop
  marked : I → Space I K → Prop
  shift : W → I
  target : W → K
  nz : ∀ w, shift w ≠ 0

variable (T : Tower F I K) (s : Seeds I K W)

def secondWeb (U : Type) := lineWeb T.frame (I × (I → U))

def test (B : Exclusions F I K U) (x : Point I K U) (w : W) (a : Dir F I) :=
  s.marked (x.1.1 + s.shift w) (T.testMark (s.shift w) x.2 (s.target w) a) ∧
    (a.2,x.1.2 a.1) ∈ B (T.testBlock (s.shift w) x.2 (s.target w) a)

def secondLive (B : Exclusions F I K U) : Nodes F I K U W → Prop
  | .inl x => s.reserved x.1.1 x.2
  | .inr (w,a,x) => T.test s B x w a

def liveSet (B : Exclusions F I K U) :=
  ((T.secondWeb U).vertices W).filter (T.secondLive s B)

def cells (x : Point I K U) (w : W) :=
  univ.image (T.testBlock (s.shift w) x.2 (s.target w))

omit [Fintype Fˣ] [DecidableEq Fˣ] [DecidableEq K] [Fintype K] [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W] in
theorem at_foot (B : Exclusions F I K U) (x : Point I K U) (w : W) (a : Dir F I) :
    T.test s B ((T.secondWeb U).line a x) w a ↔ T.test s B x w a := by
  have h := T.tests_along (z := x.2) (w := s.target w) (s.nz w) a (0-first x.2)
  rw [ray_sub,ray_zero,zero_sub,← sub_eq_add_neg] at h
  simp only [test,secondWeb,lineWeb,foot,h.1,h.2]

theorem eligibility {p : ℕ} (B : Exclusions F I K U) (x : Point I K U) (w : W) :
    (T.secondWeb U).tile (p := p) (.inl (x,w)) ⊆ T.liveSet s B ↔
      s.reserved x.1.1 x.2 ∧ ∀ a, T.test s B x w a := by
  rw [liveSet,Web.tile_live]
  simp only [secondLive,T.at_foot]

theorem locality {p : ℕ} (x : Point I K U) (w : W) (B B' : Exclusions F I K U)
    (agree : ∀ b ∈ T.cells s x w, B b = B' b) :
    ((T.secondWeb U).tile (p := p) (.inl (x,w)) ⊆ T.liveSet s B ↔
     (T.secondWeb U).tile (p := p) (.inl (x,w)) ⊆ T.liveSet s B') := by
  rw [eligibility,eligibility]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro a
  rw [test,test,agree _ (mem_image_of_mem _ (mem_univ a))]

def secondOffers (U : Type) [Fintype U] [DecidableEq U] (d : ℕ) :=
  (T.secondWeb U).offers d (T.cells s) (T.liveSet s) (T.locality s)

theorem reads_bound (d : ℕ) (e : Web.Edge (Point I K U) W (Web.pad (Point I K U) W d)) :
    ((T.secondOffers s U d).reads e).card ≤ Fintype.card (Dir F I) := by
  rcases e with ⟨x,w⟩|i
  · exact (card_image_le (s := univ) (f := T.testBlock (s.shift w) x.2 (s.target w))).trans card_univ.le
  · exact Nat.zero_le _

theorem second_scale (B : Exclusions F I K U) (d q : ℕ) (H : ℝ)
    (hd : 0 < d) (hn : 0 < Fintype.card (Point I K U))
    (hw : Fintype.card W ≤ q*Fintype.card K)
    (hw' : Fintype.card W ≤ d) (hk : Fintype.card K ≤ d)
    (large : 2*(Fintype.card (Dir F I):ℝ) ≤ Fintype.card (Point I K U))
    (cap : (d:ℝ) ≤ H*Fintype.card (Point I K U))
    (hh : 1+(q:ℝ)*Fintype.card (Dir F I) ≤ H) :
    ((T.secondOffers s U d).board univ (T.liveSet s B) B).Scale
      (Fintype.card (Dir F I)) d (Fintype.card (Point I K U)) H := by
  refine (T.secondWeb U).scale d (T.cells s) (T.liveSet s) (T.locality s) B H hd hn hw'
    (fun a l => (fiber_le T.frame a l).trans hk) large cap ?_
  · have hs := (T.secondWeb U).vertices_size (Fintype.card K) Fintype.card_pos
      (lines_count T.frame (I × (I → U))) q hw
    apply le_trans _ (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))
    exact_mod_cast (card_filter_le _ _).trans hs
end
end AsymmetricCovering.Geometry.Tower
