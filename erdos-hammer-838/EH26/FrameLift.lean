module

public import EH26.FrameRows

/-! Lifting an arbitrary joint finite tuple over a matched linear type.
Only realization of countable strict cuts, with possibly empty sides,
is used. Equalities among cuts transfer by the old type alone. -/

@[expose] public section
namespace EH26.Frame.Linear
open Lean.Grind Std
variable {G M : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
    [OrderedAdd G] [IntModule M] [LE M] [LT M] [LawfulOrderLT M] [IsLinearOrder M]
    [OrderedAdd M]

def Saturated (G : Type) [LT G] : Prop :=
  ∀ (a : Threshold → G) (lo hi : Threshold → Prop),
    (∀ p q, lo p → hi q → a p < a q) →
      ∃ x, (∀ p, lo p → a p < x) ∧ ∀ p, hi p → x < a p

omit [IntModule G] [IntModule M] [OrderedAdd G] [OrderedAdd M] in
theorem transfer_cut (sat : Saturated G) (a : Threshold → G) (b : Threshold → M)
    (same : ∀ p q, a p < a q ↔ b p < b q) (y : M) :
    ∃ x, ∀ p, (x < a p ↔ y < b p) ∧ (a p < x ↔ b p < y) := by
  by_cases e : ∃ p, b p = y
  · obtain ⟨p,rfl⟩ := e
    exact ⟨a p,fun q => ⟨same _ _,same _ _⟩⟩
  obtain ⟨x,l,h⟩ := sat a (fun p => b p < y) (fun q => y < b q)
    (fun p q lp hq => (same p q).mpr (Preorder.lt_trans lp hq))
  refine ⟨x,fun p => ?_⟩
  rcases LinearOrder.trichotomy (b p) y with lt | eq | gt
  · exact ⟨iff_of_false (Preorder.not_gt_of_lt (l p lt)) (Preorder.not_gt_of_lt lt),
      iff_of_true (l p lt) lt⟩
  · exact False.elim (e ⟨p,eq⟩)
  exact ⟨iff_of_true (h p gt) gt,
    iff_of_false (Preorder.not_gt_of_lt (h p gt)) (Preorder.not_gt_of_lt gt)⟩

theorem positive (d : Divisible G) (xs : List G) (n : Nat) (p : Row) (x : G) :
    cone (x::xs) (((n+1 : Nat) : Int) :: p) ↔ x < root d xs (n,times (-1) p) := by
  rw [← scale_lt n,show (n+1) • root d xs (n,times (-1) p) = dot (times (-1) p) xs
        from root_eq d xs (n,times (-1) p),dot_neg]
  simp only [cone,dot,IntModule.zsmul_natCast_eq_nsmul]
  grind

theorem negative (d : Divisible G) (xs : List G) (n : Nat) (p : Row) (x : G) :
    cone (x::xs) ((-((n+1 : Nat) : Int)) :: p) ↔ root d xs (n,p) < x := by
  rw [← scale_lt n,show (n+1) • root d xs (n,p) = dot p xs from root_eq d xs (n,p)]
  simp only [cone,dot,IntModule.neg_zsmul,IntModule.zsmul_natCast_eq_nsmul]
  grind

theorem lift_one (d : Divisible G) (e : Divisible M) (sat : Saturated G)
    {xs : List G} {ys : List M} (h : cone xs = cone ys) (y : M) :
    ∃ x, cone (x::xs) = cone (y::ys) := by
  obtain ⟨x,hx⟩ := transfer_cut sat _ _ (same_roots d e h) y
  refine ⟨x,?_⟩
  funext p
  apply propext
  cases p with
  | nil => simp [cone,dot,Preorder.lt_irrefl]
  | cons a p =>
    cases a with
    | ofNat n =>
      cases n with
      | zero =>
        have eq := congrFun h p
        change cone (x::xs) (0::p) ↔ cone (y::ys) (0::p)
        simpa only [cone,dot,IntModule.zero_zsmul,AddCommMonoid.zero_add] using Iff.of_eq eq
      | succ n =>
        exact (positive d xs n p x).trans ((hx _).1.trans (positive e ys n p y).symm)
    | negSucc n =>
      exact (negative d xs n p x).trans ((hx _).2.trans (negative e ys n p y).symm)

theorem lift_tuple (d : Divisible G) (e : Divisible M) (sat : Saturated G)
    {xs : List G} {ys : List M} (h : cone xs = cone ys) (extra : List M) :
    ∃ zs : List G, zs.length = extra.length ∧ cone (zs ++ xs) = cone (extra ++ ys) := by
  induction extra with
  | nil => exact ⟨[],rfl,h⟩
  | cons y extra ih =>
    obtain ⟨zs,len,eq⟩ := ih
    obtain ⟨z,hz⟩ := lift_one d e sat eq y
    exact ⟨z::zs,by simp [len],hz⟩

end EH26.Frame.Linear
