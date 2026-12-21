module

public import BM.CompileSymbols
public import BM.Anchor

@[expose] public section

/-! A maximal nonzero contribution identifies its unique scale.
Only coefficients at this scale or earlier matter. -/
namespace BM.Scale
open Std Lean.Grind EH26.Frame EH26.Frame.Linear EH26.Trajectory BM.Compile
open scoped Classical
variable {G M : Type} [IntModule G] [LT G] [LE G] [LawfulOrderLT G]
  [IsLinearOrder G] [OrderedAdd G] [IntModule M] [LT M] [LE M]
  [LawfulOrderLT M] [IsLinearOrder M] {c r : Nat}

def parts (n : Nat) : List (Option Nat) := none :: (List.range n).map some

def atName : Name c r → Option Nat
  | .inl _ => none
  | .inr (_,i) => some i

theorem in_parts {a : Name c r} {n : Nat} (h : Inside n a) : atName a ∈ parts n := by
  rcases a with a|⟨b,i⟩
  · exact .head _
  exact .tail _ (List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩)

theorem parts_nd (n : Nat) : (parts n).Nodup := by
  rw [parts,List.nodup_cons]
  exact ⟨by simp,List.nodup_range.map some (fun _ _ ne e => ne (Option.some.inj e))⟩

omit [IsLinearOrder M] in
theorem sign_zero (x : M) : sgn x = .zero ↔ x = 0 := by
  unfold sgn
  split
  · next h => simp; intro e; subst x; exact Preorder.lt_irrefl _ h
  split <;> simp_all

theorem preserved (u : Option Nat → G) (n : Nat) (i : Option Nat)
    (hi : i ∈ parts n) (nz : u i ≠ 0)
    (tiny : ∀ j ∈ parts n, j ≠ i → Tiny (magnitude (u j)) (magnitude (u i))) :
    sgn (aggregate (parts n) u) = sgn (u i) := by
  have t := leading_sum (parts_nd n) hi nz tiny
  unfold polarity at t
  unfold sgn
  split at t <;> split at t <;> grind

omit [IsLinearOrder M] in
theorem detects (t : Table c r) (vt : Valid t) (D : Dir M c r) (p : Test)
    (u : Option Nat → G) (size : Name c r → G)
    (ok : sgn (aggregate (parts p.each.length) u) = p.sign)
    (pos : ∀ a, Inside p.each.length a → 0 < size a)
    (order : ∀ a b, Inside p.each.length a → Inside p.each.length b →
      (above t a b = true ↔ Tiny (size b) (size a)))
    (cover : ∀ i ∈ parts p.each.length, u i ≠ 0 →
      ∃ a, Inside p.each.length a ∧ atName a = i ∧ Comparable (magnitude (u i)) (size a))
    (key : ∀ a, Inside p.each.length a →
      (∀ j ∈ parts p.each.length, j ≠ atName a → Tiny (magnitude (u j)) (size a)) →
      Bounded (magnitude (u (atName a))) (size a) →
      sgn (D.coeff p a) = if Tiny (magnitude (u (atName a))) (size a) then .zero else sgn (u (atName a))) :
    D.Passes t p := by
  let is := parts p.each.length
  have vanish (a) (ha : Inside p.each.length a)
      (z : ∀ j ∈ is, Tiny (magnitude (u j)) (size a)) : D.coeff p a = 0 := by
    have q := z _ (in_parts ha)
    exact (sign_zero _).mp ((key a ha (fun j hj _ => z j hj) q.bounded).trans (ite_eq_left q))
  by_cases ne : ∃ i ∈ is, u i ≠ 0
  · obtain ⟨i,hi,nz,top⟩ := largest (fun i => magnitude (u i)) _ is ne
    obtain ⟨a,ha,ai,tie⟩ := cover i hi nz
    have below (j) (hj : j ∈ is) : Bounded (magnitude (u j)) (size a) := by
      by_cases z : u j = 0
      · rw [z]; exact (zero_tiny (pos _ ha)).bounded
      exact (bounded_of_le (top j hj z)).trans tie.1
    have strict (j) (hj : j ∈ is) (dif : j ≠ i) : Tiny (magnitude (u j)) (size a) := by
      by_cases z : u j = 0
      · rw [z]; exact zero_tiny (pos _ ha)
      obtain ⟨b,hb,bj,bt⟩ := cover j hj z
      rcases vt.total a b with e|ab|ba
      · subst b; exact False.elim (dif (bj.symm.trans ai))
      · exact ((order a b ha hb).mp ab).left bt.1
      exact False.elim ((tiny_iff ..).mp ((order b a hb ha).mp ba) (bt.2.trans (below j hj)))
    have k := key a ha (by rw [ai]; exact strict) (below _ (in_parts ha))
    rw [ai,ite_eq_right (fun q => q.not_tied tie)] at k
    have eq := preserved u _ i hi nz (fun j hj e => (strict j hj e).right tie.2)
    refine .inr ⟨a,ha,fun z => nz ((sign_zero _).mp (k.symm.trans ((sign_zero _).mpr z))),
      k.trans (eq.symm.trans ok),fun b hb ba => vanish b hb ?_⟩
    exact fun j hj => ((order b a hb ha).mp ba).left (below j hj)
  have all (i) (hi : i ∈ is) : u i = 0 := Classical.byContradiction fun k => ne ⟨i,hi,k⟩
  have z : aggregate is u = 0 := by
    suffices ∀ xs : List (Option Nat), (∀ i ∈ xs, u i = 0) → aggregate xs u = 0 from this is all
    intro xs
    induction xs with
    | nil => intro; rfl
    | cons x xs ih =>
      intro h
      change u x + aggregate xs u = 0
      rw [h x (.head _),ih (fun i m => h _ (.tail _ m)),AddCommMonoid.zero_add]
  exact .inl ⟨ok.symm.trans ((sign_zero _).mpr z),
    fun a ha => vanish a ha (fun j hj => by rw [all j hj]; exact zero_tiny (pos a ha))⟩
end BM.Scale
