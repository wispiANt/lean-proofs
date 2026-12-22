module

public import EH26.MinimalDecode

/-! At a fixed tuple length use a single formula with explicit
finite raw support. Eliminate generated constants by their defining
graphs. Conversely every such raw formula belongs to the cut language. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Cell48
open Std Trajectory Gap45 Cells Field47 EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {C F : Type} [Lean.Grind.Field F] [LT F]

def binders (e : Env F) : List F → Env F
  | [] => e
  | x::xs => Fiber.push x (binders e xs)

def test (p : Sentence) (e : Env F) (xs : List F) := p.holds (ops F) (binders e xs)

def raise (f : Env Term) : Nat → Env Term
  | 0 => f
  | n+1 => Subst.lift (raise f n)

theorem raised {f : Env Term} {e e' : Env F} (h : Subst.Realizes f e e') (xs : List F) :
    Subst.Realizes (raise f xs.length) (binders e xs) (binders e' xs) := by
  induction xs with
  | nil => exact h
  | cons x xs ih => exact Subst.extend_ok ih (fun (_ _ : Fin 1) => x)

theorem shifted (e : Env F) (xs : List F) :
    Subst.Realizes (fun d i j => .var (xs.length+d) i j) (binders e xs) e := by
  intro d i j
  induction xs with
  | nil => simp [Term.eval,binders]
  | cons x xs ih =>
    simp only [Term.eval,List.length_cons,show xs.length+1+d = xs.length+d+1 by omega]
    exact ih

theorem closed_query (e : Env F) (xs : List F) (h : ∀ a ∈ xs, Defined e a)
    (k : Nat) (p : Sentence) :
    ∃ q, ∀ ys : List F, ys.length = k → (test q e ys ↔ p.holds (ops F) (binders (binders e ys) xs)) := by
  induction xs generalizing p with
  | nil => exact ⟨p,fun _ _ => Iff.rfl⟩
  | cons x xs ih =>
    obtain ⟨⟨u,r⟩,hxs⟩ := List.forall_mem_cons.mp h
    let g : Env Term := fun d i j => .var (xs.length+(k+d)) i j
    obtain ⟨q,hq⟩ := ih hxs (.ex 1 1 (.both (Subst.apply (Subst.lift g) u) p))
    refine ⟨q,fun ys hy => (hq ys hy).trans ?_⟩
    let w := binders (binders e ys) xs
    have root : Subst.Realizes g w e := by
      intro d i j
      exact (shifted (binders e ys) xs (k+d) i j).trans (hy ▸ shifted e ys d i j)
    rw [Fiber.one]
    have unique (z : F) : Fiber.Eval (Subst.apply (Subst.lift g) u) w z ↔ z = x :=
      (Subst.holds (Subst.extend_ok root (fun (_ _ : Fin 1) => z)) u).trans (r z)
    change (∃ z, Fiber.Eval (Subst.apply (Subst.lift g) u) w z ∧ Fiber.Eval p w z) ↔ Fiber.Eval p w x
    simp [unique]

theorem coord (e : Env F) (xs : List F) (i : Nat) (lt : i < xs.length) :
    binders e xs i 0 0 = xs[i]?.getD 0 := by
  induction xs generalizing i with
  | nil => simp at lt
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih _ (by simpa using lt)

theorem removePool (e : Env F) (pool : List F) (h : ∀ a ∈ pool, Defined e a)
    (k : Nat) (p : Sentence) :
    ∃ q, ∀ ys : List F, ys.length = k → (test q e ys ↔ p.holds (ops F) (Fiber.read pool ys)) := by
  let g : Env Term := fun _ i _ => if i < pool.length then .var i 0 0 else .int 0
  have real (v : Env F) : Subst.Realizes g (binders v pool) (Fiber.read pool []) := by
    intro d i j
    unfold g
    split
    · exact coord v pool i (by assumption)
    rename_i lt
    simp [Term.eval,Subst.zero,Fiber.read,lt]
  let f : Env Term := fun d i j => .var (pool.length+d) i j
  let u : Env Term := fun d i j => if d < k then f d i j else g (d-k) i j
  obtain ⟨q,hq⟩ := closed_query e pool h k (Subst.apply u p)
  refine ⟨q,fun ys hy => (hq ys hy).trans (Subst.holds ?_ p)⟩
  intro d i j
  unfold u
  split
  · rename_i lt
    refine (shifted (binders e ys) pool d i j).trans ?_
    rw [← hy] at lt
    clear hy
    induction ys generalizing d with
    | nil => simp at lt
    | cons x xs ih =>
      cases d with
      | zero => rfl
      | succ d => exact ih _ (by simpa using lt)
  · rename_i lt
    refine (real (binders e ys) (d-k) i j).trans ?_
    rw [← hy] at lt ⊢
    clear hy
    induction ys generalizing d with
    | nil => rfl
    | cons x xs ih =>
      cases d with
      | zero => simp at lt
      | succ d => exact ih _ (by simpa using lt)

def atArity (A : F → Prop) (k : Nat) (E : List F → Prop) :=
  ∃ s : List F, (∀ a ∈ s, A a) ∧ ∀ pool : List F, (∀ a ∈ s, a ∈ pool) →
    ∃ p : Sentence, ∀ xs : List F, xs.length = k → (E xs ↔ p.holds (ops F) (Fiber.read pool xs))

theorem cell {A : Nat → F → Prop} {n : Nat} (bs : List (Band F))
    (av : ∀ b ∈ bs, Fiber.Available A n b) : atArity (A n) bs.length (Inside bs) := by
  induction bs with
  | nil =>
    refine ⟨[],by simp,fun _ _ => ⟨.truth true,fun xs h => ?_⟩⟩
    have t : xs = [] := List.length_eq_zero_iff.mp h
    subst xs
    exact iff_of_true trivial rfl
  | cons b bs ih =>
    obtain ⟨⟨D,defD,eq⟩,rest⟩ := List.forall_mem_cons.mp av
    obtain ⟨s,hs,f⟩ := defD (bs.length+1)
    obtain ⟨t,ht,g⟩ := ih rest
    refine ⟨s++t,fun a m => (List.mem_append.mp m).elim (hs a) (ht a),fun pool inc => ?_⟩
    obtain ⟨p,hp⟩ := f pool (fun a m => inc a (List.mem_append_left _ m))
    obtain ⟨q,hq⟩ := g pool (fun a m => inc a (List.mem_append_right _ m))
    let skip : Env Term := fun d i j => .var (d+1) i j
    refine ⟨.both p (Subst.apply skip q),fun xs hx => ?_⟩
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      have real : Subst.Realizes skip (Fiber.read pool (x::xs)) (Fiber.read pool xs) :=
        fun _ _ _ => rfl
      exact and_congr ((eq x xs).symm.trans (hp _ hx))
        ((hq _ (Nat.succ.inj hx)).trans (Subst.holds real q).symm)

def data (r : Min47.World C F) : Data C F :=
  ⟨r.color,r.colors,r.X,r.Z,r.base,0,0,fun _ _ => 0,r.goals,
    fun _ => False,fun _ => False,fun _ => False,fun _ => False⟩

def ctx (r : Min47.World C F) (s : Support) := (data r).ctx s []

variable [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]

def cutField (r : Min47.World C F) (cut : Index → Prop) := field (data r) cut

theorem present (r : Min47.World C F) (cut : Index → Prop) (k : Nat) (E : List F → Prop)
    (h : atArity (cutField r cut) k E) :
    ∃ (s : Support) (p : Sentence), (∀ i ∈ s.zs, cut i) ∧
      ∀ xs : List F, xs.length = k → (E xs ↔ test p (ctx r s) xs) := by
  obtain ⟨pool,m,f⟩ := h
  obtain ⟨p,hp⟩ := f pool (fun _ a => a)
  obtain ⟨s,l,g⟩ := unite (data r) cut pool (fun a u => support _ _ a (m a u))
  obtain ⟨q,hq⟩ := removePool (ctx r s) pool g k p
  exact ⟨s,q,l,fun xs hx => (hp xs hx).trans (hq xs hx).symm⟩

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F] in
theorem language_env (D : F → Prop) (e : Env F) (all : ∀ d i j, D (e d i j)) (p : Sentence) :
    Fiber.language (fun _ => D) 0 (test p e) := by
  intro k
  let collect : Fiber.Slot → F := fun (d,i,j) => e (d-k) i j
  let t := (Fiber.used p).map collect
  refine ⟨t,?_,fun pool inc => ?_⟩
  · intro a m
    obtain ⟨⟨_,_,_⟩,_,rfl⟩ := List.mem_map.mp m
    exact all _ _ _
  let f : Env Term := fun d i j => .var 0 (Fiber.pos (e d i j) pool) 0
  let u : Env F := fun d i j => (f d i j).eval (ops F) (Fiber.read pool [])
  have real : Subst.Realizes f (Fiber.read pool []) u := fun _ _ _ => rfl
  refine ⟨Subst.apply (raise f k) p,fun xs hx => ?_⟩
  have eq : Fiber.read pool xs = binders (Fiber.read pool []) xs := by
    clear hx
    induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (Fiber.push x) ih
  rw [eq,← hx]
  refine Iff.trans ?_ (Subst.holds (raised real xs) p).symm
  apply Fiber.formulas
  intro d i j m
  have a : e (d-xs.length) i j ∈ pool := by
    rw [hx]
    exact inc _ (List.mem_map.mpr ⟨_,m,rfl⟩)
  clear hx eq m
  induction xs generalizing d with
  | nil =>
    simp only [List.length_nil,Nat.sub_zero] at a
    simp [binders,u,f,Term.eval,Fiber.read,Fiber.pos_ok a]
  | cons x xs ih =>
    cases d with
    | zero => rfl
    | succ d => exact ih d (by simpa using a)

theorem express (r : Min47.World C F) (cut : Index → Prop) (s : Support)
    (h : ∀ i ∈ s.zs, cut i) (p : Sentence) :
    Fiber.language (fun _ => cutField r cut) 0 (test p (ctx r s)) := by
  let e := ctx r s
  have zero : cutField r cut 0 := by
    simpa [ops,Lean.Grind.Ring.intCast_zero] using! (closed (raw r.X r.Z r.base cut)).int 0
  have all (d i j : Nat) : cutField r cut (e d i j) := by
    match d with
    | 0 | 1 | _+6 => exact zero
    | 2 => exact mem (.inl ⟨i,j,rfl⟩)
    | 3 | 4 =>
      simp only [e,ctx,Data.ctx,Data.rows]
      split
      · exact mem (.inr (.inl ⟨_,j,rfl⟩))
      · exact zero
    | 5 =>
      simp only [e,ctx,Data.ctx,Data.rows]
      split
      · rename_i a u
        exact mem (.inr (.inr ⟨a,h a (List.mem_of_getElem? u),j,rfl⟩))
      · exact zero
  exact language_env _ _ all p

end EH26.Frame.Cell48
