module

public import EH26.FrameGrowth

/-! Unbounded cross ratios. A uniform integer bound would
bound both adjacent gaps by a fixed multiple of the other one.
Subdivision then gives a contradiction without a closest-pair choice. -/

@[expose] public section
namespace EH26.Frame
open Lean.Grind Std
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
variable {I : Type} [LE I] [LT I] [LawfulOrderLT I] [IsLinearOrder I]

/-- An integer bound on a projective cross ratio written without division. -/
def CrossBound (n : Nat) (a b c e : F) :=
  (c-a)*(e-b) ≤ n • ((b-a)*(e-c))

theorem gaps {a b c e : F} (ab : a < b) (bc : b < c) (ce : c < e)
    {n : Nat} (h : CrossBound n a b c e) :
    c-b ≤ n • (b-a) ∧ c-b ≤ n • (e-c) := by
  unfold CrossBound at h
  constructor
  · rw [← Natural.mul_factor] at h
    by_cases le : c-b ≤ n • (b-a)
    · exact le
    have lt : n • (b-a) < c-a := by grind
    have h1 := OrderedRing.mul_lt_mul_of_pos_right lt (show 0 < e-c by grind)
    have h2 := OrderedRing.mul_lt_mul_of_pos_left (show e-c < e-b by grind)
      (show 0 < c-a by grind)
    exact False.elim (Preorder.not_ge_of_lt (Preorder.lt_trans h1 h2) h)
  · rw [CommSemiring.mul_comm (b-a),← Natural.mul_factor] at h
    by_cases le : c-b ≤ n • (e-c)
    · exact le
    have lt : n • (e-c) < e-b := by grind
    have h1 := OrderedRing.mul_lt_mul_of_pos_right lt (show 0 < b-a by grind)
    have h2 := OrderedRing.mul_lt_mul_of_pos_left (show b-a < c-a by grind)
      (show 0 < e-b by grind)
    rw [CommSemiring.mul_comm (c-a)] at h
    exact False.elim (Preorder.not_ge_of_lt (Preorder.lt_trans h1 h2) h)

theorem large_cross (dense : Dense I) {l r : I} (lr : l < r)
    (t : I → F) (inc : ∀ i j, i < j → t i < t j) (n : Nat) :
    ∃ a b c e, a < b ∧ b < c ∧ c < e ∧ ¬CrossBound n (t a) (t b) (t c) (t e) := by
  classical
  apply Classical.byContradiction
  intro no
  have bound (a b c e : I) (ab : a < b) (bc : b < c) (ce : c < e) :=
    gaps (inc _ _ ab) (inc _ _ bc) (inc _ _ ce)
      (Classical.byContradiction (fun h => no ⟨a,b,c,e,ab,bc,ce,h⟩))
  obtain ⟨x,lx,xr⟩ := dense _ _ lr
  obtain ⟨y,xy,yr⟩ := dense _ _ xr
  obtain ⟨z,yz,zr⟩ := dense _ _ yr
  have low (k : Nat) (a : I) (ay : a < y) : k • (t z-t y) ≤ n • (t y-t a) := by
    induction k generalizing a with
    | zero =>
      rw [NatModule.zero_nsmul]
      exact OrderedAdd.nsmul_nonneg (by have := inc _ _ ay; grind)
    | succ k ih =>
      obtain ⟨b,ab,by'⟩ := dense _ _ ay
      have step := (bound a b z r ab (Preorder.lt_trans by' yz) zr).1
      have less : t z-t y ≤ n • (t b-t a) := by have := inc _ _ by'; grind
      rw [NatModule.add_one_nsmul,show t y-t a = (t y-t b)+(t b-t a) by grind,
        NatModule.nsmul_add]
      exact OrderedAdd.add_le_add (ih b by') less
  have high := (bound l x y z lx xy yz).2
  have final := le_trans (low (n*n+1) x xy) (OrderedAdd.nsmul_le_nsmul (k:=n) high)
  rw [NatModule.add_one_nsmul,NatModule.mul_nsmul] at final
  have := inc _ _ yz
  grind

/-- Any proposed integer bound on one marked quadruple propagates by
homogeneity. The projective chart need only exist on a subinterval. -/
theorem cross_growth {p q : F} (dense : Dense I) {l r : I} (lr : l < r)
    (t : I → F) (inc : ∀ i j, i < j → t i < t j)
    (uniform : ∀ n : Nat, q ≤ n • p → ∀ a b c e, a < b → b < c → c < e →
      CrossBound n (t a) (t b) (t c) (t e)) : Tiny p q := by
  rw [tiny_iff]
  rintro ⟨n,h⟩
  obtain ⟨a,b,c,e,ab,bc,ce,fail⟩ := large_cross dense lr t inc n
  exact fail (uniform n h _ _ _ _ ab bc ce)

end EH26.Frame
