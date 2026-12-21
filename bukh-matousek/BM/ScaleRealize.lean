module

public import BM.Scale
public import EH26.FrameCut

@[expose] public section

/-! Transfer finite systems of integer comparisons. The source may use
a preorder, so the same proof handles both lexicographic powers and
comparison modulo infinitesimals without constructing a quotient. -/
namespace BM.Scale
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
variable {G M : Type} [IntModule G] [IntModule M]
  [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]

structure Comparison (M : Type) [IntModule M] where
  lt : M → M → Prop
  irrefl : ∀ x, ¬lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  split : ∀ {x y}, lt x y → ∀ z, lt x z ∨ lt z y
  add : ∀ a b c, lt (a+c) (b+c) ↔ lt a b
  scale : ∀ n : Nat, ∀ a b, lt ((n+1) • a) ((n+1) • b) ↔ lt a b

namespace Comparison
variable (R : Comparison M) (d : Divisible G) (nz : Nonzero G) (e : Divisible M)

include d nz in
theorem cut (a : Threshold → G) (b : Threshold → M) (ps : List Threshold)
    (same : ∀ p ∈ ps, ∀ q ∈ ps, a p < a q ↔ R.lt (b p) (b q)) (y : M) :
    ∃ x, ∀ p ∈ ps, (x < a p ↔ R.lt y (b p)) ∧ (a p < x ↔ R.lt (b p) y) := by
  by_cases tie : ∃ p ∈ ps, ¬R.lt (b p) y ∧ ¬R.lt y (b p)
  · obtain ⟨p,hp,left,right⟩ := tie
    refine ⟨a p,fun q hq => ?_⟩
    rw [same p hp q hq,same q hq p hp]
    exact ⟨⟨fun h => (R.split h y).resolve_left left,
            fun h => (R.split h (b p)).resolve_left right⟩,
      ⟨fun h => (R.split h y).resolve_right right,
       fun h => (R.split h (b p)).resolve_right left⟩⟩
  obtain ⟨x,l,h⟩ := finite_cut d nz a (fun p => R.lt (b p) y) (fun q => R.lt y (b q)) ps
    (fun p hp q hq lp hq' => (same p hp q hq).mpr (R.trans lp hq'))
  refine ⟨x,fun p hp => ?_⟩
  by_cases lo : R.lt (b p) y
  · exact ⟨iff_of_false (Preorder.not_gt_of_lt (l p hp lo))
      (fun hi => R.irrefl _ (R.trans lo hi)),iff_of_true (l p hp lo) lo⟩
  have hi : R.lt y (b p) := Classical.byContradiction fun nh => tie ⟨p,hp,lo,nh⟩
  exact ⟨iff_of_true (h p hp hi) hi,iff_of_false (Preorder.not_gt_of_lt (h p hp hi)) lo⟩

theorem difference (x y : M) : R.lt (x + -y) 0 ↔ R.lt x y := by
  simpa only [AddCommGroup.add_neg_cancel] using R.add x y (-y)

theorem root_lt (xs : List M) (p q : Threshold) :
    R.lt (root e xs p) (root e xs q) ↔
      R.lt (dot (times ((q.1+1 : Nat) : Int) p.2) xs)
        (dot (times ((p.1+1 : Nat) : Int) q.2) xs) := by
  rw [dot_times,dot_times,IntModule.zsmul_natCast_eq_nsmul,IntModule.zsmul_natCast_eq_nsmul,
    ← root_eq e xs p,← root_eq e xs q,← NatModule.mul_nsmul,Nat.mul_comm, NatModule.mul_nsmul,
    R.scale,R.scale]

def cross (p q : Threshold) : Row :=
  Linear.sum (times ((q.1+1 : Nat) : Int) p.2)
    (times (-1) (times ((p.1+1 : Nat) : Int) q.2))

theorem roots (xs : List G) (ys : List M) (p q : Threshold)
    (same : dot (cross p q) xs < 0 ↔ R.lt (dot (cross p q) ys) 0) :
    root d xs p < root d xs q ↔ R.lt (root e ys p) (root e ys q) := by
  rw [root_order,R.root_lt]
  unfold cross at same
  rw [dot_sum,dot_sum,dot_neg,dot_neg,R.difference] at same
  grind

theorem pos (xs : List M) (n : Nat) (p : Row) (x : M) :
    R.lt (dot (((n+1 : Nat) : Int) :: p) (x::xs)) 0 ↔ R.lt x (root e xs (n,times (-1) p)) := by
  rw [← R.scale n x,show (n+1) • root e xs (n,times (-1) p) = dot (times (-1) p) xs
        from root_eq e xs (n,times (-1) p),dot_neg,dot,IntModule.zsmul_natCast_eq_nsmul]
  simpa only [AddCommGroup.neg_add_cancel] using R.add ((n+1) • x) (-dot p xs) (dot p xs)

theorem neg (xs : List M) (n : Nat) (p : Row) (x : M) :
    R.lt (dot ((-((n+1 : Nat) : Int)) :: p) (x::xs)) 0 ↔ R.lt (root e xs (n,p)) x := by
  rw [← R.scale n (root e xs (n,p)),show (n+1) • root e xs (n,p) = dot p xs from root_eq e xs (n,p),
    dot,IntModule.neg_zsmul,IntModule.zsmul_natCast_eq_nsmul,AddCommMonoid.add_comm,R.difference]

def limits : Row → List Threshold
  | [] => []
  | .ofNat 0 :: _ => []
  | .ofNat (n+1) :: p => [(n,times (-1) p)]
  | .negSucc n :: p => [(n,p)]

include nz d e in
theorem realize (ys : List M) (rs : List Row) :
    ∃ xs : List G, xs.length = ys.length ∧
      ∀ r ∈ rs, dot r xs < 0 ↔ R.lt (dot r ys) 0 := by
  induction ys generalizing rs with
  | nil =>
    refine ⟨[],rfl,fun r _ => ?_⟩
    rw [Linear.empty,Linear.empty]
    exact iff_of_false (Preorder.lt_irrefl _) (R.irrefl _)
  | cons y ys ih =>
    let ps := rs.flatMap limits
    obtain ⟨xs,len,h⟩ := ih (rs.map List.tail ++ ps.flatMap fun p => ps.map (cross p))
    obtain ⟨x,hx⟩ := R.cut d nz (root d xs) (root e ys) ps
      (fun p hp q hq => R.roots d e xs ys p q (h _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩)))) y
    refine ⟨x::xs,by simp [len],fun r hr => ?_⟩
    have key := h _ (List.mem_append_left _ (List.mem_map.mpr ⟨r,hr,rfl⟩))
    have hit (a : Threshold) (ha : a ∈ limits r) := hx a (List.mem_flatMap.mpr ⟨r,hr,ha⟩)
    cases r with
    | nil => exact iff_of_false (Preorder.lt_irrefl _) (R.irrefl _)
    | cons i r =>
      cases i with
      | ofNat n =>
        cases n with
        | zero =>
          change dot (0::r) (x::xs) < 0 ↔ R.lt (dot (0::r) (y::ys)) 0
          rw [dot,dot,IntModule.zero_zsmul,IntModule.zero_zsmul,
            AddCommMonoid.zero_add,AddCommMonoid.zero_add]
          exact key
        | succ n =>
          exact (positive d xs n r x).trans (((hit (n,times (-1) r) (by simp [limits])).1).trans
            (R.pos e ys n r y).symm)
      | negSucc n =>
        exact (negative d xs n r x).trans (((hit (n,r) (by simp [limits])).2).trans
          (R.neg e ys n r y).symm)
open EH26.Sweep.Scalar.Field
open scoped Classical

noncomputable def sign (x : M) : Sign := if R.lt x 0 then .neg else if R.lt 0 x then .pos else .zero

include nz d e in
theorem signs (ys : List M) (rs : List Row) :
    ∃ xs : List G, xs.length = ys.length ∧
      ∀ r ∈ rs, sgn (dot r xs) = R.sign (dot r ys) := by
  obtain ⟨xs,len,h⟩ := R.realize d nz e ys (rs ++ rs.map (times (-1)))
  refine ⟨xs,len,fun r hr => ?_⟩
  have neg := h r (List.mem_append_left _ hr)
  have pos := h (times (-1) r) (List.mem_append_right _ (List.mem_map.mpr ⟨r,hr,rfl⟩))
  rw [dot_neg,dot_neg] at pos
  have key : R.lt (-dot r ys) 0 ↔ R.lt 0 (dot r ys) := by
    simpa only [AddCommMonoid.zero_add,AddCommGroup.add_neg_cancel] using R.add 0 (dot r ys) (-dot r ys)
  rw [key] at pos
  unfold sign sgn
  rw [← neg,← pos]
  split
  · rfl
  split <;> split <;> grind

end Comparison
end BM.Scale
