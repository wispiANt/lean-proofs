module
public import FourHoles.Sharp.Side
import Mathlib.Data.Nat.Find
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
variable {n m : Nat} (d : Drawing n) (e : Drawing m)

def startRecord (i : Nat) := i < n ∧ ∀ k, k < i → d.below i k
def endRecord (i : Nat) := i < n ∧ ∀ k, i < k → k < n → d.below i k

theorem ridge {a b : Nat} (bn : b < n) (middle : ∀ j, a < j → j < b →
    d.below a j ∧ d.below b j) : ¬hidden d a b := by
  rintro ⟨k,ak,kb,u⟩
  obtain ⟨p,q⟩ := middle k ak kb
  exact ((heights _ _ _ (d.sorted ak (kb.trans bn)) (d.sorted kb bn)).2.1.resolve_left
    (not_not.mpr p) |>.resolve_left (not_lt.mpr (le_of_lt q))) u

theorem firstClear {j : Nat} (jn : j < n) (j0 : d.below j 0)
    (high : ∀ k, 0 < k → k < j → d.below 0 k) : ¬covered d .first j 0 := by
  rintro ⟨k,kn,kj,k0,p,q,u⟩
  have kpos : 0 < k := Nat.pos_of_ne_zero k0
  have jp : 0 < j := Nat.pos_of_ne_zero (fun h => by subst j; exact lt_irrefl _ j0)
  rcases lt_or_gt_of_ne kj with h|h
  · exact (lt_asymm (high k kpos h) q)
  have s := (heights _ _ _ (d.sorted jp jn) (d.sorted h kn)).2.2
  have t := (s.resolve_left (not_lt.mpr (le_of_lt j0))).resolve_left (not_not.mpr p)
  unfold Drawing.up Turn at u
  rw [reverseArea] at u
  exact (not_lt.mpr (le_of_lt t)) (neg_pos.mp u)

theorem twoRecords (lo : Bottom d) (hy : distinctY d)
    (blue : ∀ i j, i < n → j < n → d.below i j → ¬d.red i → ¬d.red j → covered d .first i j)
    (hn : 0 < n) (lower : ∃ j < n, d.below j 0) :
    (∃ i, startRecord d i ∧ d.red i) ∧ ∃ j, startRecord d j ∧ ¬d.red j := by
  let j := Nat.find lower
  obtain ⟨jn,j0⟩ := show j < n ∧ d.below j 0 from Nat.find_spec lower
  have jp : 0 < j := Nat.pos_of_ne_zero (fun h => by rw [h] at j0; exact lt_irrefl _ j0)
  have high : ∀ k, 0 < k → k < j → d.below 0 k := by
    intro k kp kj
    exact lt_of_le_of_ne (le_of_not_gt (fun p => Nat.find_min lower kj ⟨kj.trans jn,p⟩))
      (hy 0 k hn (kj.trans jn) kp.ne)
  have z : startRecord d 0 := ⟨hn,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  have r : startRecord d j := by
    refine ⟨jn,?_⟩
    intro k kj
    rcases Nat.eq_zero_or_pos k with h|h
    · rwa [h]
    · exact lt_trans j0 (high k h kj)
  have x := ridge d jn (a := 0) fun k kp kj => ⟨high k kp kj,lt_trans j0 (high k kp kj)⟩
  have y := firstClear d jn j0 high
  by_cases c : d.red 0
  · exact ⟨⟨0,z,c⟩,j,r,fun p => x (lo.pair _ _ jp jn c p)⟩
  · exact ⟨⟨j,r,Classical.byContradiction fun p => y (blue j 0 jn hn j0 p c)⟩,0,z,c⟩

/-- Consequences of the mixed-edge clear-pair and cap tests in the two charts. -/
structure Mixed : Prop where
  pair : ∀ i j, endRecord e i → startRecord d j → e.red i → d.red j → False
  cap : ∀ i k j, i < k → endRecord e i → endRecord e k → startRecord d j →
    ¬hidden e i k → ¬e.red i → ¬e.red k → ¬d.red j → False

theorem lastLowest (hy : distinctY e) (hn : 0 < m) (mix : Mixed d e)
    (red : ∃ i, startRecord d i ∧ d.red i) (blue : ∃ j, startRecord d j ∧ ¬d.red j) :
    (∀ a, a < m → a ≠ m-1 → e.below (m-1) a) ∧ ¬e.red (m-1) := by
  obtain ⟨i,ri,ci⟩ := red
  obtain ⟨j,rj,cj⟩ := blue
  have last : endRecord e (m-1) := ⟨by omega,fun k h g => False.elim (by omega)⟩
  have cl := fun col => mix.pair _ _ last ri col ci
  refine ⟨?_,cl⟩
  intro a am an
  by_contra fail
  have lower : ∃ t, t < m ∧ e.below (m-1-t) (m-1) := by
    refine ⟨m-1-a,by omega,?_⟩
    rw [show m-1-(m-1-a) = a by omega]
    exact lt_of_le_of_ne (le_of_not_gt fail) (hy a _ am last.1 an)
  let t := Nat.find lower
  obtain ⟨tm,l⟩ := show t < m ∧ e.below (m-1-t) (m-1) from Nat.find_spec lower
  have lt : m-1-t < m-1 := by
    have ne : m-1-t ≠ m-1 := fun h => by rw [h] at l; exact lt_irrefl _ l
    omega
  have mid : ∀ k, m-1-t < k → k < m-1 → e.below (m-1) k ∧ e.below (m-1-t) k := by
    intro k a b
    have h : ¬e.below k (m-1) := by
      intro p
      apply Nat.find_min lower (show m-1-k < t by omega)
      exact ⟨by omega,by rwa [show m-1-(m-1-k) = k by omega]⟩
    have g := lt_of_le_of_ne (le_of_not_gt h) (hy _ _ last.1 (by omega) b.ne')
    exact ⟨g,lt_trans l g⟩
  have prev : endRecord e (m-1-t) := by
    refine ⟨by omega,?_⟩
    intro k a b
    by_cases h : k = m-1
    · rwa [h]
    exact (mid k a (by omega)).2
  exact mix.cap _ _ _ lt prev last rj (ridge e last.1 fun k a b => (mid k a b).symm)
    (fun c => mix.pair _ _ prev ri c ci) cl cj
end FourHoles.CornerGeometry
