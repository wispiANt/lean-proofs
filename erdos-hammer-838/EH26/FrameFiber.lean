module

public import EH26.FrameCells

/-! A formula uses a finite list of
parameters from the current cut. Each coordinate occupies a singleton
block, last coordinate first. Projection really binds that block. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Cells.Fiber
open Std EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
variable {F : Type} [Lean.Grind.Field F] [LT F]

def push (x : F) (e : Env F) := extend (ops F) (fun (_ _ : Fin 1) => x) e

def read (pool : List F) : List F → Env F
  | [] => fun _ i _ => pool[i]?.getD 0
  | x::xs => push x (read pool xs)

def language (A : Nat → F → Prop) : Language F := fun n E =>
  ∀ k : Nat, ∃ s : List F, (∀ a ∈ s, A n a) ∧ ∀ pool : List F, (∀ a ∈ s, a ∈ pool) →
    ∃ p : Sentence, ∀ xs : List F, xs.length = k → (E xs ↔ p.holds (ops F) (read pool xs))

variable {A : Nat → F → Prop} {n : Nat} {E D : List F → Prop}

theorem promote (h : language A n E) {m : Nat} (inc : ∀ a, A n a → A m a) :
    language A m E := by
  intro m₀
  obtain ⟨s,hs,p⟩ := h m₀
  exact ⟨s,fun a ha => inc a (hs a ha),p⟩

theorem conj (h : language A n E) (k : language A n D) :
    language A n (fun xs => E xs ∧ D xs) := by
  intro m₀
  obtain ⟨s,hs,p⟩ := h m₀
  obtain ⟨t,ht,q⟩ := k m₀
  refine ⟨s++t,fun a ha => (List.mem_append.mp ha).elim (hs a) (ht a),?_⟩
  intro pool hp
  obtain ⟨u,hu⟩ := p pool (fun a ha => hp a (List.mem_append_left _ ha))
  obtain ⟨v,hv⟩ := q pool (fun a ha => hp a (List.mem_append_right _ ha))
  exact ⟨.both u v,fun xs hxs => and_congr (hu xs hxs) (hv xs hxs)⟩

theorem neg (h : language A n E) : language A n (fun xs => ¬ E xs) := by
  intro m₀
  obtain ⟨s,hs,p⟩ := h m₀
  refine ⟨s,hs,fun pool hp => ?_⟩
  obtain ⟨u,hu⟩ := p pool hp
  exact ⟨.neg u,fun xs hxs => not_congr (hu xs hxs)⟩

theorem bind (h : language A n E) : language A n (fun xs => ∃ x, E (x::xs)) := by
  intro m₀
  obtain ⟨s,hs,p⟩ := h (m₀+1)
  refine ⟨s,hs,fun pool hp => ?_⟩
  obtain ⟨u,hu⟩ := p pool hp
  refine ⟨.ex 1 1 u,fun xs hxs => ?_⟩
  rw [Sentence.holds]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨fun _ _ => x,(hu _ (by simp [hxs])).mp hx⟩
  · rintro ⟨M,hM⟩
    refine ⟨M 0 0,(hu _ (by simp [hxs])).mpr ?_⟩
    have e : (fun (_ _ : Fin 1) => M 0 0) = M := by
      funext i j
      rw [show i = 0 by omega, show j = 0 by omega]
    unfold read push
    rwa [e]

def Available (A : Nat → F → Prop) (n : Nat) (b : Band F) :=
  ∃ D, language A n D ∧ ∀ x xs, D (x::xs) ↔ b.atPoint xs x

theorem projections {b : Band F} (h : Available A (n+1) b)
    (inc : ∀ a, A n a → A (n+1) a) :
    (∀ E, language A n E → language A (n+1)
      (fun ys => ∀ t, b.atPoint ys t → E (t::ys))) ∧
    language A (n+1) (fun ys => ∃ t, b.atPoint ys t) := by
  obtain ⟨D,hd,e⟩ := h
  constructor
  · intro E he
    have k := neg (bind (conj hd (neg (promote he inc))))
    simpa only [e,not_exists,not_and,Classical.not_not] using k
  · simpa only [e] using bind hd

variable [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
structure Closed (K : F → Prop) : Prop where
  int : ∀ z, K ((ops F).int z)
  add : ∀ a b, K a → K b → K (a+b)
  mul : ∀ a b, K a → K b → K (a*b)
  root : ∀ l : List F, (∀ a ∈ l, K a) → P.H l ≠ 0 → ∀ x, P.H l x = 0 → K x

variable {K : F → Prop}

theorem transcendental (c : Closed K) {y : F} (out : ¬ K y) :
    ∀ l : List F, (∀ a ∈ l, K a) → P.H l ≠ 0 → P.H l y ≠ 0 :=
  fun l h nz eq => out (c.root l h nz y eq)

theorem term (c : Closed K) {e : Env F} (h : ∀ d i j, K (e d i j)) (t : Term) :
    K (t.eval (ops F) e) := by
  induction t with
  | int z => exact c.int z
  | var d i j => exact h d i j
  | add _ _ a b => exact c.add _ _ a b
  | mul _ _ a b => exact c.mul _ _ a b

theorem in_read (c : Closed K) {s xs : List F} (hs : ∀ a ∈ s, K a) (hx : ∀ a ∈ xs, K a) :
    ∀ d i j, K (read s xs d i j) := by
  have z := c.int 0
  induction xs with
  | nil =>
    intro d i j
    change K (s[i]?.getD 0)
    cases e : s[i]? with
    | none => simpa [ops,Lean.Grind.Ring.intCast_zero] using z
    | some a => exact hs a (List.mem_iff_getElem?.mpr ⟨i,e⟩)
  | cons x xs ih =>
    intro d i j
    cases d with
    | succ d => exact ih (fun a ha => hx a (by simp [ha])) d i j
    | zero =>
      simp only [read,push,extend]
      split
      · split
        · exact hx x List.mem_cons_self
        · exact z
      · exact z

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F] in
theorem put_push (e : Env F) (x : F) : put (push 0 e) (0,0) x = push x e := by
  funext d i j
  cases d <;> simp [put,push,extend,Nat.lt_one_iff] <;> grind

theorem tests (iv : P.IVT F) (c : Closed K) {b : Band F} {xs : List F}
    (avoid : ∀ z, K z → b.atPoint xs z → False)
    (e : Env F) (he : ∀ d i j, K (e d i j)) (x : F) (t : Tree Bool) :
    ∃ ps : List (P F), (∀ p ∈ ps, Safe b xs p) ∧
      ∀ y, (∀ p ∈ ps, sg (p x) = sg (p y)) →
        Tree.run (P.library iv).laws.toGround (put e (0,0) x) t =
        Tree.run (P.library iv).laws.toGround (put e (0,0) y) t := by
  induction t with
  | leaf => exact ⟨[],by simp,fun _ _ => rfl⟩
  | ask a f ih =>
    let l := Poly.spec (ops F) e (Poly.collect (0,0) a)
    let p := P.H l
    have coeff : ∀ z ∈ l, K z := by
      intro z hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      exact term c he w
    have evp (z : F) : p z = a.eval (ops F) (put e (0,0) z) :=
      Poly.collect_eval e (ringOps F) z (0,0) a
    obtain ⟨ps,safe,agree⟩ := ih (sign (p x))
    refine ⟨p::ps,?_,?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hm
      · by_cases nz : P.H l = 0
        · exact .inl nz
        exact .inr fun z hz eq => avoid z (c.root l coeff nz z eq) hz
      exact safe q hm
    · intro y hy
      rw [Tree.run_ask,Tree.run_ask,← evp,← evp]
      have eq := P.sign_eq (hy p List.mem_cons_self)
      have key : (P.library iv).laws.sgn (p y) = sign (p x) := eq.symm
      rw [key]
      exact agree y (fun q hq => hy q (List.mem_cons_of_mem _ hq))

theorem gap (iv : P.IVT F) (c : Closed K)
    {x : F} {b : Band F} {xs : List F} (base : ∀ a, A n a → K a)
    (coords : ∀ a ∈ xs, K a) (inc : ∀ a, A n a → A (n+1) a)
    (definable : Available A (n+1) b) (inside : b.atPoint xs x)
    (avoid : ∀ z, K z → b.atPoint xs z → False) :
    Gap (language A) n x xs b := by
  obtain ⟨proj,dom⟩ := projections definable inc
  refine ⟨inside,?_,proj,dom⟩
  intro E hE
  obtain ⟨s,hs,defE⟩ := hE (xs.length+1)
  obtain ⟨u,hu⟩ := defE s (fun _ h => h)
  have env := in_read c (s:=s) (xs:=(0:F)::xs) (fun a ha => base a (hs a ha))
    (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl|m
      · simpa [ops,Lean.Grind.Ring.intCast_zero] using c.int 0
      exact coords a m)
  obtain ⟨ps,safe,h⟩ := tests iv c avoid (push 0 (read s xs)) env x (compile u)
  refine ⟨ps,safe,fun y hy ex => (hu _ rfl).mpr ?_⟩
  have eq := h y hy
  rw [put_push,put_push] at eq
  apply (compile_iff (P.library iv).laws (push y (read s xs)) u).mp
  rw [← eq]
  exact (compile_iff (P.library iv).laws _ u).mpr ((hu _ rfl).mp ex)

def Named (A : Nat → F → Prop) (n : Nat) (xs : List F) (z : F) :=
  ∃ f : List F → F, f xs = z ∧
    (∃ D, language A n D ∧ ∀ x ys, D (x::ys) ↔ f ys < x) ∧
    (∃ D, language A n D ∧ ∀ x ys, D (x::ys) ↔ x < f ys)

/-- Use the comparison without assuming either endpoint is extremal. -/
theorem of_ii4 (iv : P.IVT F) {M : F → Prop} {xs : List F} {y : F}
    (c : Closed K) (d : Closed M) (base : ∀ a, A n a → K a)
    (coords : ∀ a ∈ xs, K a) (inc : ∀ a, A n a → A (n+1) a)
    (names : ∀ z, M z → Named A (n+1) xs z)
    (h : (¬ M y) ∧ ∃ l u, M l ∧ M u ∧ l < y ∧ y < u ∧
      ∀ z, K z → l < z → z < u → False) :
    (∀ l : List F, (∀ a ∈ l, M a) → P.H l ≠ 0 → P.H l y ≠ 0) ∧
    ∃ b, Available A (n+1) b ∧ Gap (language A) n y xs b := by
  obtain ⟨out,l,u,hl,hu,ly,yu,empty⟩ := h
  obtain ⟨f,rfl,⟨D,hD,eD⟩,_⟩ := names l hl
  obtain ⟨g,rfl,_,⟨E,hE,eE⟩⟩ := names u hu
  have av : Available A (n+1) ⟨f,g⟩ :=
    ⟨_,conj hD hE,fun x ys => and_congr (eD x ys) (eE x ys)⟩
  exact ⟨transcendental d out,_,av,gap iv c base coords inc av ⟨ly,yu⟩
    (fun z hz h => empty z hz h.1 h.2)⟩

end EH26.Frame.Cells.Fiber
