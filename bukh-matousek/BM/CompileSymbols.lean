module

public import BM.CompileTables
public import EH26.FrameOrder

@[expose] public section

/-! Instantiate the three-position order table from separated anchored
sizes. Common names occur once even when there are no repeated positions. -/
namespace BM.Compile
open Lean.Grind Std EH26.Frame
open scoped Classical
variable {c r : Nat} {G I : Type}
  [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]
  [LE I] [LT I] [LawfulOrderLT I] [IsLinearOrder I]
  {D : Fin r → I → I → G} {H : Anchors D} {common : Fin c → G}

def Accurate (H : Anchors D) (common : Fin c → G) (t : Table c r) :=
  ∀ (f : Nat → I) (n : Nat), (∀ i, i < n → H.Inside (f i)) →
    (∀ i j, i < j → j < n → f i < f j) →
    ∀ a b, Inside n a → Inside n b →
    (above t a b = true ↔ Tiny (Symbols.size H common (label b) (f (pos b)))
      (Symbols.size H common (label a) (f (pos a))))

private theorem accurate (s : Symbols H common) : ∃ t : Table c r, Accurate H common t := by
  obtain ⟨f,ins,inc⟩ := Symbols.embed H 2
  let p := f 0
  let q := f 1
  have hp : H.Inside p := ins 0 (by decide)
  have hq : H.Inside q := ins 1 (by decide)
  have pq : p < q := inc 0 1 (by decide) (by decide)
  let m := Symbols.size H common
  let t : Table c r := fun (a,b,o) =>
    decide (Tiny (m b (if o = .lt then q else p)) (m a (if o = .gt then q else p)))
  refine ⟨t,?_⟩
  intro g n mem strict a b ha hb
  simp only [above,t,decide_eq_true_eq]
  rcases a with a|⟨a,i⟩ <;> rcases b with b|⟨b,j⟩
  · exact Iff.rfl
  · exact (s.mixed a b p (g j) hp (mem _ hb)).lt
  · exact (show Anchors.Alike (common b) (H.rep a p) (common b) (H.rep a (g i)) from
      fun n => (s.mixed b a p (g i) hp (mem _ ha) n).symm).lt
  have hi := mem i ha
  have hj := mem j hb
  simp only [ord,label,pos,m,Symbols.size]
  rcases Nat.lt_trichotomy i j with lt|rfl|lt
  · simp only [Nat.compare_eq_lt.mpr lt,reduceCtorEq,ite_false,ite_true]
    have ij := strict i j lt hb
    exact (s.repeated b a q p (g j) (g i) hq hp hj hi
      (by simp [Anchors.SameOrder,pq,ij,Preorder.not_gt_of_lt pq,Preorder.not_gt_of_lt ij])).lt
  · simp only [Nat.compare_eq_eq.mpr rfl]
    exact (s.repeated b a p p (g i) (g i) hp hp hi hi
      (by simp [Anchors.SameOrder,Preorder.lt_irrefl])).lt
  simp only [Nat.compare_eq_gt.mpr lt,reduceCtorEq,ite_false,ite_true]
  have ji := strict j i lt ha
  exact (s.repeated b a p q (g j) (g i) hp hq hj hi
    (by simp [Anchors.SameOrder,pq,ji,Preorder.not_gt_of_lt pq,Preorder.not_gt_of_lt ji])).lt

theorem from_symbols (s : Symbols H common) : ∃ t : Table c r, Valid t ∧ Accurate H common t := by
  obtain ⟨t,h⟩ := accurate s
  refine ⟨t,(valid_iff t).mp ?_,h⟩
  obtain ⟨f,mem,strict⟩ := Symbols.embed H 3
  have key := h f 3 mem strict
  simp only [testOrder,List.all_eq_true,mem_names,decide_eq_true_eq]
  intro a ha b hb z hz
  rw [← Bool.not_eq_true,key a a ha ha,key a b ha hb,key b a hb ha,
    key b z hb hz,key a z ha hz]
  refine ⟨fun bad => bad.asymm bad,?_,fun x y => y.trans x⟩
  by_cases e : a = b
  · exact .inl e
  apply Or.inr
  apply dichotomy
  intro tie
  have pa : pos a < 3 := by cases a <;> first | exact ha | exact Nat.zero_lt_succ _
  have pb : pos b < 3 := by cases b <;> first | exact hb | exact Nat.zero_lt_succ _
  have eq := s.labels (mem _ pb) (mem _ pa) _ _ tie
  rcases a with i|⟨a,i⟩ <;> rcases b with j|⟨b,j⟩ <;> simp_all only [label,Sum.inl.injEq,
    Sum.inr.injEq,reduceCtorEq,Prod.mk.injEq,pos]
  subst b
  rcases Nat.lt_trichotomy i j with lt|rfl|lt
  · exact H.distinct a (mem _ pa) (mem _ pb) (strict i j lt pb) tie.symm
  · exact e ⟨trivial,rfl⟩
  exact H.distinct a (mem _ pb) (mem _ pa) (strict j i lt pa) tie

end BM.Compile
