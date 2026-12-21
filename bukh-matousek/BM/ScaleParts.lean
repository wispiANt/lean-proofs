module

public import BM.Leader
public import BM.ScaleDirections

@[expose] public section

/-! Split each linear test into one fixed contribution and one
anchored increment per repeated row. Cover the nonzero terms by
representatives of the finite families of row sizes. -/
noncomputable section
namespace BM.Scale
open Std Lean.Grind EH26.Frame EH26.Frame.Linear EH26.Trajectory BM.Compile
open scoped Classical
variable {G : Type} [IntModule G] [LT G] [LE G] [LawfulOrderLT G]
  [IsLinearOrder G] [OrderedAdd G] {s : Sample G} {d k c r : Nat} {ts : List Test}
  {ps : Fin r → Row} {cs : Fin c → Test} {t : Test}

def piece (s : Sample G) (l r : Index) (t : Test) (f : Nat → Index) : Option Nat → G
  | none => fixed s l r t
  | some i => residual s l r (t.each[i]?.getD []) (f i)

def sizeAt {D : Fin r → Index → Index → G} (H : Anchors D)
    (common : Fin c → G) (f : Nat → Index) (a : Name c r) :=
  Symbols.size H common (label a) (f (pos a))

omit [LE G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem decompose (s : Sample G) (l r : Index) (t : Test) (f : Nat → Index) :
    EH26.Frame.aggregate (parts t.each.length) (piece s l r t f) =
      t.val s.y (((List.range t.each.length).map f).map s.x) := by
  have split (bs : List Row) (g : Nat → Index) :
      (bs.map (base s l r)).sum +
        EH26.Frame.aggregate (List.range bs.length)
          (fun i => residual s l r (bs[i]?.getD []) (g i)) =
      (bs.zipWith dot (((List.range bs.length).map g).map s.x)).sum := by
    induction bs generalizing g with
    | nil => simp [EH26.Frame.aggregate,AddCommMonoid.zero_add]
    | cons b bs ih =>
      rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.sum_cons,
        List.map_cons,List.map_cons,List.zipWith_cons_cons,List.sum_cons]
      have eq := ih (g ∘ Nat.succ)
      simp only [EH26.Frame.aggregate,List.foldr_cons,List.foldr_map,List.map_map,
        List.getElem?_cons_zero,Option.getD_some,List.getElem?_cons_succ,
        Function.comp_def] at eq ⊢
      unfold residual at eq ⊢
      rw [← eq]
      exact (show ∀ a b c d : G, a+b+(c-a+d)=c+(b+d) by intros; grind) _ _ _ _
  rw [parts,EH26.Frame.aggregate,List.foldr_cons,List.foldr_map,piece,fixed,Test.val,
    AddCommMonoid.add_assoc]
  exact congrArg (dot t.common s.y + ·) (split t.each f)

omit [LE G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem piece_ok (h : Homogeneous s d k ts) (ht : t ∈ ts) (l r : Index)
    (f : Nat → Index) (inc : ∀ i j, i < j → j < t.each.length → f i < f j) :
    sgn (EH26.Frame.aggregate (parts t.each.length) (piece s l r t f)) = t.sign := by
  rw [decompose]
  apply h.tests _ _ t ht (by simp)
  rw [Increasing,List.pairwise_map,List.pairwise_iff_getElem]
  intro i j hi hj ij
  rw [List.getElem_range,List.getElem_range]
  exact inc i j ij (by simpa using hj)

theorem size_pos (H : Anchors (fun b => delta s (ps b))) (cs : Fin c → Test)
    (nz : ∀ a, magnitude (fixed s H.l H.r (cs a)) ≠ 0)
    {n : Nat} {f : Nat → Index} (ins : ∀ i, i < n → H.Inside (f i)) :
    ∀ a, Inside n a → 0 < sizeAt H (fun a => magnitude (fixed s H.l H.r (cs a))) f a := by
  rintro (a|⟨b,i⟩) ha
  · change 0 < magnitude (fixed s H.l H.r (cs a))
    have ne := nz a
    unfold magnitude at ne ⊢
    split <;> grind
  change 0 < H.rep b (f i)
  by_cases q : Distance.Rising (delta s (ps b))
  · rw [H.left q]
    exact (H.dist b).pos _ _ (ins i ha).1
  rw [H.right q]
  exact (H.dist b).pos _ _ (ins i ha).2

theorem residual_ne_delta (h : Homogeneous s d k ts) {l r p : Index}
    (lp : l < p) (pr : p < r) (a : Row) (ne : residual s l r a p ≠ 0) :
    delta s a l r ≠ 0 := by
  have left := h.pair (Preorder.lt_trans lp pr) lp a
  have right := h.pair (Preorder.lt_trans lp pr) pr a
  unfold delta magnitude
  unfold residual base at ne
  split at ne <;> split <;> grind

theorem piece_cover (h : Homogeneous s d k ts) (ht : t ∈ ts)
    (H : Anchors (fun b => delta s (ps b))) (cs : Fin c → Test)
    (fullC : ∀ u ∈ ts, magnitude (fixed s H.l H.r u) ≠ 0 →
      ∃ a, Comparable (magnitude (fixed s H.l H.r u)) (magnitude (fixed s H.l H.r (cs a))))
    (fullR : ∀ u ∈ ts.flatMap Test.each, delta s u H.l H.r ≠ 0 →
      ∃ b, Comparable (delta s u H.l H.r) (delta s (ps b) H.l H.r))
    {f : Nat → Index} (ins : ∀ i, i < t.each.length → H.Inside (f i)) :
    ∀ i ∈ parts t.each.length, piece s H.l H.r t f i ≠ 0 →
      ∃ a, Inside t.each.length a ∧ atName a = i ∧
        Comparable (magnitude (piece s H.l H.r t f i))
          (sizeAt H (fun a => magnitude (fixed s H.l H.r (cs a))) f a) := by
  rintro (_|i) hi ne
  · change fixed s H.l H.r t ≠ 0 at ne
    have m : magnitude (fixed s H.l H.r t) ≠ 0 := by
      unfold magnitude
      split <;> grind
    obtain ⟨a,tie⟩ := fullC t ht m
    exact ⟨.inl a,trivial,rfl,tie⟩
  have lt : i < t.each.length := by simpa [parts] using hi
  have ip := ins i lt
  let a := t.each[i]?.getD []
  have ma : a ∈ t.each := by
    simp [a,List.getElem?_eq_getElem lt]
  obtain ⟨b,tie⟩ := fullR a (List.mem_flatMap.mpr ⟨t,ht,ma⟩)
    (residual_ne_delta h ip.1 ip.2 a ne)
  refine ⟨.inr (b,i),lt,rfl,?_⟩
  have key := h.residual_comparable ip.1 ip.2 tie
  rw [residual_rep H b] at key
  exact key

end BM.Scale
