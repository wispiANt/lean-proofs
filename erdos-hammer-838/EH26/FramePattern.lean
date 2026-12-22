module

public import EH26.FrameBracket
public import EH26.FrameMultilinear

/-! Deterministic necessity and sufficiency for one observation
on one color pattern. Input comparisons are ordered-field comparisons.
No prespecified winner or group type is needed for necessity. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Natural
open Lean.Grind Std
open scoped Classical
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

def mag (x : F) : F := if 0 < x then x else -x

theorem mag_pos {x : F} (h : x ≠ 0) : 0 < mag x := by
  unfold mag
  split <;> grind

theorem mag_val (x : F) : val (mag x) = val x := by
  unfold mag
  split
  · rfl
  · exact neg x

theorem le_iff {x y : F} (h : x ≠ 0) (k : y ≠ 0) :
    val x ≤ val y ↔ Bounded (mag x) (mag y) := by
  have e : val (mag x) ≤ val (mag y) ↔ Bounded (mag x) (mag y) := by
    rw [pos (mag_pos h),pos (mag_pos k)]
    rfl
  simpa only [mag_val] using e

variable {X R I : Type} {dim amb : R → Nat}

def Uniform (U : X → Columns F dim) (rs : List R) (c : Key dim → F) : Prop :=
  ∀ j k x y, ∀ n : Nat,
    mag (monomial (U x) j (c j) rs) ≤ n • mag (monomial (U x) k (c k) rs) →
    mag (monomial (U y) j (c j) rs) ≤ n • mag (monomial (U y) k (c k) rs)

theorem uniform_group (U : X → Columns F dim) (pos : ∀ x r s, 0 < U x r s)
    (rs : List R) (keys : List (Key dim)) (c : Key dim → F) (h : Uniform U rs c) :
    Homogeneous (value F) U rs keys c := by
  have eq (x : X) (j k : Key dim) (nj : c j ≠ 0) (nk : c k ≠ 0) :
      score (value F) U rs c x j ≤ score (value F) U rs c x k ↔
      Bounded (mag (monomial (U x) j (c j) rs)) (mag (monomial (U x) k (c k) rs)) := by
    have e t := term (value F) (U x) (pos x) t (c t) rs
    unfold score
    rw [← (e j).2.2 nj,← (e k).2.2 nk]
    exact le_iff (mt (e j).1.mp nj) (mt (e k).1.mp nk)
  intro j _ k _ nj nk x y le
  obtain ⟨n,b⟩ := (eq x j k nj nk).mp le
  exact (eq y j k nj nk).mpr ⟨n,h j k x y n b⟩

/-- At each role two selections agree elsewhere. At that role
the adjacent ratios increase by every integer factor. -/
def Varies (U : X → Columns F dim) : Prop :=
  ∀ r, ∃ x y, (∀ s, s ≠ r → U x s = U y s) ∧
    ∀ i j : Fin (dim r), i.val+1 = j.val →
      Tiny (U y r i * U x r j) (U x r i * U y r j)

theorem vary_group (U : X → Columns F dim) (pos : ∀ x r s, 0 < U x r s)
    (h : Varies U) : Vary (fun x => valuationCols (value F) (U x)) := by
  intro r
  obtain ⟨x,y,e,g⟩ := h r
  refine ⟨x,y,fun s ne => ?_,?_⟩
  · simp only [valuationCols,e s ne]
  · exact chain (fun i => val (U y r i) - val (U x r i)) (fun i j ij =>
      (larger (pos y r i) (pos x r j) (pos x r i) (pos y r j)).mp (g i j ij))

variable [DecidableEq R]

theorem pattern {T : Columns F amb → F} (lin : Multilinear T)
    (C : Inverse F dim amb) (U : X → Columns F dim) (pos : ∀ x r s, 0 < U x r s)
    (rs : List R) (nd : rs.Nodup) (full : ∀ r, r ∈ rs) (seed : Key dim)
    (vary : Varies U) (hom : Uniform U rs (coefficient T C)) (x : X) :
    ((∀ k, coefficient T C k = 0) ∧ ∀ y, T (assemble C (U y)) = 0) ∨
      ∃ k, Winner (value F) U rs (enumerate rs seed) (coefficient T C) k ∧
      ∀ y, T (assemble C (U y)) ≠ 0 ∧
        (0 < T (assemble C (U y)) ↔ 0 < coefficient T C k) ∧
        val (T (assemble C (U y))) =
          cost (valuationCols (value F) (U y)) k (val (coefficient T C k)) rs := by
  have e y := lin.expansion C (U y) rs nd full seed
  rcases expansion (value F) U pos rs nd full (enumerate rs seed) (enumerate_unique rs nd seed)
      (coefficient T C) (vary_group U pos vary) (uniform_group U pos rs _ _ hom) x with
    ⟨all,zero⟩ | ⟨k,win,ok⟩
  · exact .inl ⟨fun j => all j (all_keys rs _ j (fun r out => False.elim (out (full r)))),
      fun y => (e y).trans (zero y)⟩
  · refine .inr ⟨k,win,fun y => ?_⟩
    rw [e]
    exact ok y

end EH26.Frame.Natural
