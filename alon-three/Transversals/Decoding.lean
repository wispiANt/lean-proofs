module

public import Transversals.Lines
public import Transversals.Circuits
public import Transversals.Formulas
public import Transversals.Clauses
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

-- TestExactGate
section
/-
The quotient table is a vector at each point. We check all its
coordinates on the same line, so the exceptional sets in the ray
argument do not acquire a factor equal to the dimension.
-/

open Finset
open scoped Classical
noncomputable section
namespace ShortClauses.ExactLine
open MaximumTransversals.Scalar MaximumTransversals.Scalar.Coset

variable {F A I : Type} [Field F] [Fintype F] [AddCommGroup A] [Module F A]
    [Fintype A] [Fintype I] {D : Finset F} {d : ℕ}

def Gate (a : Axes I A F) (H : Data I D) (f : Unit → A → F)
    (G : Tr I → Triple A → F) (X : Triple A) : Prop :=
  inserted a H (f ()) X = ∑ j, Z D (a.three.coord j X) * G j X

def decoded (a : Axes I A F) (d : ℕ) (f : Unit → A → F) (c : Address I D) : F :=
  predict d f (a.point c) ()

omit [Fintype A] [Fintype F] in
theorem supply (a : Axes I A F) (hw : wireDeg I D ≤ d)
    (hg : coeffDeg I D - D.card + 2 * wireDeg I D + D.card ≤ d)
    (w : Address I D → F) :
    ∃ f : Unit → A → F, (∀ j, OnLines d (f j)) ∧ ∀ H : Data I D,
      Satisfies H w → ∃ G, (∀ j, OnLines d (G j)) ∧ ∀ X, Gate a H f G X := by
  refine ⟨fun _ => a.interpolate w,fun _ => (a.interpolate_line w).le hw,?_⟩
  intro H h
  obtain ⟨G,low,eq⟩ := quotients a h
  unfold coeffDeg wireDeg at hg
  exact ⟨G,fun j => (low j).le (by omega),eq⟩

private theorem small_miss {p : F → Prop} (hp : Cost p 24) : 2*miss p < Fintype.card F := by
  have q : 0 < Fintype.card F := Fintype.card_pos
  unfold Cost at hp
  omega

theorem verify (a : Axes I A F) (H : Data I D) (f : Unit → A → F)
    (G : Tr I → Triple A → F)
    (large : 4096 ≤ Fintype.card F)
    (room : 2*(coeffDeg I D + 4*d) ≤ Fintype.card F)
    (enough : D.card ≤ d)
    (lines : Tested d f) (more : Tested d G)
    (eq : 16*miss (Gate a H f G) ≤ Fintype.card (Triple A)) :
    Satisfies H (decoded a d f) := by
  intro c
  let X := a.three.point c
  have bound : 4*d ≤ Fintype.card F := by omega
  have ht := many_rays (Gate a H f G) eq X (F := F) (by omega)
  have h₁ := (decided X.1 large bound lines).fst (A × A)
  have h₂ := ((decided X.2.1 large bound lines).fst A).snd A
  have h₃ := ((decided X.2.2 large bound lines).snd A).snd A
  have h₄ := decided X large bound more
  obtain ⟨V,ht,h₁,h₂,h₃,h₄⟩ :=
    (ht.and (h₁.and (h₂.and (h₃.and h₄)))).witness (by decide)
  obtain ⟨l,hl,el,cl⟩ := h₁
  obtain ⟨m,hm,em,cm⟩ := h₂
  obtain ⟨n,hn,en,cn⟩ := h₃
  obtain ⟨g,hg,_,cg⟩ := h₄
  have both := (as_cost8 ht).and ((as_cost4 cl).and
    ((as_cost4 cm).and ((as_cost4 cn).and (as_cost4 cg))))
  have maj := small_miss both
  have left : Small (coeffDeg I D+4*d) (fun t =>
      extend a H (X+t • V) (l () t) (m () t) (n () t)) := by
    unfold coeffDeg
    exact sm_le (extend_restricted a H (2*d) X V _ _ _ (hl ()) (hm ()) (hn ())) (by omega)
  have right : Small (coeffDeg I D+4*d)
      (fun t => ∑ j, Z D (a.three.coord j (X+t • V)) * g j t) :=
    sm_sum univ (fun j t => Z D (a.three.coord j (X+t • V)) * g j t) fun j =>
      sm_le (sm_mul (Z_lines D (a.three.coord j) X V) (hg j)) (by omega)
  have hz := sm_zero (sm_sub left right) room _ maj (by
    rintro t ⟨pass,lt,mt,nt,gt⟩
    change extend a H (X+t • V) (f () (X.1+t • V.1)) (f () (X.2.1+t • V.2.1))
      (f () (X.2.2+t • V.2.2)) = ∑ j, Z D (a.three.coord j (X+t • V)) * G j (X+t • V)
      at pass
    rw [← lt (),← mt (),← nt ()]
    exact sub_eq_zero.mpr (pass.trans (sum_congr rfl fun j _ => by rw [gt j])))
  have zero (j) : Z D (a.three.coord j X) = 0 := by
    rw [Axes.read]
    exact Z_mem (c j).property
  simp only [zero_smul,add_zero,zero,zero_mul,sum_const_zero,sub_zero,el,em,en] at hz
  rw [extend_read] at hz
  exact hz

end ShortClauses.ExactLine
end
end

-- TestExactTrial
section
/-
Local tests with their addition traces. A transcript tests every
coordinate and every parameter on its line. Gate equations need only
one further trace, at the sampled ambient point.
-/

open Finset
open scoped Classical
noncomputable section
namespace ShortClauses.ExactLine
open MaximumTransversals.Scalar MaximumTransversals.Scalar.Coset

variable {F A B I J : Type} [Field F] [Fintype F] [AddCommGroup A] [Module F A]
    [Fintype I] {D T : Finset F} {d n k : ℕ}

abbrev Transcript (J A : Type) {F : Type} (T : Finset F) :=
  (A × A) → J → F → Steps T → F

def samples (T : Finset F) (W : J → A → F) (z : A × A) (j : J) (t : F) (i : T) : F :=
  pick T i t * W j (z.1 + i.val • z.2)

def trial (T : Finset F) (W : J → A → F) : Transcript J A T :=
  fun z j t => trace (samples T W z j t)

def Audit (T : Finset F) (W : J → A → F) (w : Transcript J A T) (z : A × A) : Prop :=
  ∀ j t, Adds (samples T W z j t) (W j (z.1 + t • z.2)) (w z j t)

theorem trial_ok (count : T.card = d+1) {W : J → A → F} (z : A × A)
    (h : Pass d W z) : Audit T W (trial T W) z := by
  intro j t
  rw [interpolate count (fun u : F => W j (z.1 + u • z.2)) (h j) t]
  exact trace_valid (samples T W z j t)

omit [Fintype F] in
theorem Audit.pass (count : T.card = d+1) {W : J → A → F} {w : Transcript J A T}
    {z : A × A} (h : Audit T W w z) : Pass d W z := by
  intro j
  have eq : (fun t : F => W j (z.1+t • z.2)) = (fun t => ∑ i, samples T W z j t i) :=
    funext fun t => (h j t).result
  rw [eq]
  exact sm_sum univ (fun i t => samples T W z j t i) fun i =>
    sm_le (sm_mul (basis count i) (sm_const _ 0)) (by omega)

theorem audit_small [Fintype J] (hn : 2 ≤ n) (hf : Fintype.card F ≤ n)
    (hj : Fintype.card J ≤ n)
    (W : (B → Bool) → J → A → F) (w : (B → Bool) → Transcript J A T)
    (a : ∀ j x l, Symbol n (l+4) (fun m => W m j x))
    (b : ∀ z j t i l, Symbol n (l+4) (fun m => w m z j t i)) (z : A × A) :
    Formula.Small n (k+17) (fun m => Audit T (W m) (w m) z) := by
  have ht : Fintype.card T ≤ n := by
    rw [Fintype.card_coe]
    exact (card_le_univ _).trans hf
  apply Formula.all hn hj
  intro j
  apply Formula.all hn hf
  intro t
  exact small_trace (d := k) hn hf ht (fun i : T => pick T i t)
    (fun i => a j (z.1 + i.val • z.2) _) (b z j t) (a j (z.1 + t • z.2) (k+7))

abbrev Receipt (I A F : Type) [Fintype I] := Triple A → Steps (Tr I) → F

def terms (a : Axes I A F) (D : Finset F) (G : Tr I → Triple A → F)
    (X : Triple A) (j : Tr I) : F := Z D (a.three.coord j X) * G j X

def bill (a : Axes I A F) (D : Finset F) (G : Tr I → Triple A → F) : Receipt I A F :=
  fun X => trace (terms a D G X)

def Confirm (a : Axes I A F) (H : Data I D) (f : Unit → A → F) (G : Tr I → Triple A → F)
    (w : Receipt I A F) (X : Triple A) : Prop :=
  Adds (terms a D G X) (inserted a H (f ()) X) (w X)

omit [Fintype F] in
theorem bill_ok {a : Axes I A F} {H : Data I D} {f : Unit → A → F}
    {G : Tr I → Triple A → F} {X : Triple A}
    (h : Gate a H f G X) : Confirm a H f G (bill a D G) X := by
  unfold Confirm
  rw [h]
  exact trace_valid (terms a D G X)

theorem confirm_small (a : Axes I A F) (H : Data I D) (hn : 2 ≤ n)
    (hf : Fintype.card F ≤ n) (hj : Fintype.card (Tr I) ≤ n)
    (f : (B → Bool) → Unit → A → F) (G : (B → Bool) → Tr I → Triple A → F)
    (w : (B → Bool) → Receipt I A F)
    (fa : ∀ j x l, Symbol n (l+4) (fun m => f m j x))
    (ga : ∀ j x l, Symbol n (l+4) (fun m => G m j x))
    (wa : ∀ X i l, Symbol n (l+4) (fun m => w m X i)) (X : Triple A) :
    Formula.Small n (k+15) (fun m => Confirm a H (f m) (G m) (w m) X) := by
  exact small_trace (d := k) hn hf hj (fun j => Z D (a.three.coord j X))
    (fun j => ga j X _) (wa X)
    (operate hn hf (extend a H X)
      (fa () X.1 (k+1)) (fa () X.2.1 (k+1)) (fa () X.2.2 (k+1)))

end ShortClauses.ExactLine
end
end

-- TestExactBoard
section
/-
The complete table is finite. Every predicate sees the same first
summand, including the shared wire-value table. Each predicate also
gets quotient and trace entries. A tape chooses two lines and a point.
-/

open Finset
open scoped Classical
noncomputable section
namespace ShortClauses.ExactLine
open MaximumTransversals.Scalar MaximumTransversals.Scalar.Coset

variable {F A C I J : Type} [Field F] [Fintype F] [AddCommGroup A] [Module F A]
    [Fintype I] {D T : Finset F} {d n : ℕ}

abbrev Sheet (J A : Type) {F : Type} (T : Finset F) :=
  (J × A) ⊕ ((A × A) × J × F × Steps T)

abbrev Vault (C I A : Type) [Fintype I] {F : Type} (T : Finset F) :=
  Sheet Unit A T ⊕ (C × (Sheet (Tr I) (Triple A) T ⊕ (Triple A × Steps (Tr I))))

abbrev Tape (A : Type) :=
  (A × A) × (Triple A × Triple A) × Triple A

def packet (T : Finset F) (W : J → A → F) : Sheet J A T → F :=
  Sum.elim (fun p => W p.1 p.2)
    (fun p => trial T W p.1 p.2.1 p.2.2.1 p.2.2.2)

def publish (a : Axes I A F) (T D : Finset F) (f : Unit → A → F)
    (G : C → Tr I → Triple A → F) : Vault C I A T → F :=
  Sum.elim (packet T f) fun p =>
    Sum.elim (packet T (G p.1)) (fun s => bill a D (G p.1) s.1 s.2) p.2

def main (v : Vault C I A T → F) (j : Unit) (x : A) := v (.inl (.inl (j,x)))

def rows (v : Vault C I A T → F) : Transcript Unit A T :=
  fun z j t i => v (.inl (.inr (z,j,t,i)))

def quot (v : Vault C I A T → F) (c : C) (j : Tr I) (x : Triple A) :=
  v (.inr (c,.inl (.inl (j,x))))

def cols (v : Vault C I A T → F) (c : C) : Transcript (Tr I) (Triple A) T :=
  fun z j t i => v (.inr (c,.inl (.inr (z,j,t,i))))

def sums (v : Vault C I A T → F) (c : C) : Receipt I A F :=
  fun X i => v (.inr (c,.inr (X,i)))

def Ticket (a : Axes I A F) (H : C → Data I D)
    (v : Vault C I A T → F) (c : C) (p : Tape A) : Prop :=
  Audit T (main v) (rows v) p.1 ∧ Audit T (quot v c) (cols v c) p.2.1 ∧
  Confirm a (H c) (main v) (quot v c) (sums v c) p.2.2

def entries {K : Type} (x : K × F → Bool) (k : K) := read (fun i => x (k,i))

theorem write_read {K : Type} (v : K → F) : ∃ x, entries x = v :=
  ⟨fun p => code (v p.1) p.2,funext fun k => read_code (v k)⟩

theorem ticket_small (a : Axes I A F) (H : C → Data I D) (T : Finset F)
    (hn : 2 ≤ n) (hf : Fintype.card F ≤ n) (hj : Fintype.card (Tr I) ≤ n)
    (c : C) (p : Tape A) :
    Formula.Small n 19 (fun x : Vault C I A T × F → Bool => Ticket a H (entries x) c p) := by
  have e (k : Vault C I A T) (l : ℕ) :
      Symbol n (l+4) (fun x => entries x k) := entry hn hf (fun i => (k,i))
  apply Formula.pair hn And
  · exact audit_small (k := 1) hn hf (show Fintype.card Unit ≤ n by simp; omega)
      (fun x => main (entries x)) (fun x => rows (entries x))
      (fun j z => e (.inl (.inl (j,z)))) (fun z j t i => e (.inl (.inr (z,j,t,i)))) p.1
  apply Formula.pair hn And
  · exact audit_small (k := 0) hn hf hj (fun x => quot (entries x) c)
      (fun x => cols (entries x) c)
      (fun j z => e (.inr (c,.inl (.inl (j,z)))))
      (fun z j t i => e (.inr (c,.inl (.inr (z,j,t,i))))) p.2.1
  · exact confirm_small (k := 2) a (H c) hn hf hj (fun x => main (entries x))
      (fun x => quot (entries x) c) (fun x => sums (entries x) c)
      (fun j z => e (.inl (.inl (j,z)))) (fun j z => e (.inr (c,.inl (.inl (j,z)))))
      (fun X i => e (.inr (c,.inr (X,i)))) p.2.2

theorem ticket_honest (a : Axes I A F) (H : C → Data I D) (count : T.card = d+1)
    (hw : wireDeg I D ≤ d) (hg : coeffDeg I D - D.card + 2 * wireDeg I D + D.card ≤ d)
    (w : Address I D → F) :
    ∃ x : Vault C I A T × F → Bool, ∀ c, Satisfies (H c) w → ∀ p,
      Ticket a H (entries x) c p := by
  obtain ⟨f,small,make⟩ := supply a hw hg w
  have aux (c) : ∃ G, Satisfies (H c) w →
      (∀ j, OnLines d (G j)) ∧ ∀ X, Gate a (H c) f G X := by
    by_cases h : Satisfies (H c) w
    · obtain ⟨G,sg,eq⟩ := make (H c) h
      exact ⟨G,fun _ => ⟨sg,eq⟩⟩
    · exact ⟨fun _ _ => 0, fun h' => (h h').elim⟩
  choose G sg using aux
  obtain ⟨x,eq⟩ := write_read (publish a T D f G)
  refine ⟨x,?_⟩
  intro c hc p
  rw [eq]
  obtain ⟨low,ok⟩ := sg c hc
  exact ⟨trial_ok count p.1 (W := f) fun j => small j _ _,
    trial_ok count p.2.1 (W := G c) fun j => low j _ _,bill_ok (ok _)⟩

end ShortClauses.ExactLine
end
end

-- TestExactAudit
section
/-
From success on random joint tapes to a single decoded assignment.
The decoder of the shared table never depends on which predicate was
tested, even though all the private witnesses can differ.
-/

open Finset
open scoped Classical
noncomputable section
namespace ShortClauses.ExactLine
open MaximumTransversals.Scalar MaximumTransversals.Scalar.Coset

variable {F A C I U V : Type} [Field F] [Fintype F] [AddCommGroup A] [Module F A]
    [Fintype A] [Fintype I] [Fintype U] [Fintype V] {D T : Finset F} {d n : ℕ}

def Almost (p : U → Prop) : Prop := 4096 * miss p ≤ Fintype.card U

private theorem covers {p q : U → Prop}
    (h : ∀ z, p z → q z) : miss q ≤ miss p :=
  card_le_card fun z hz => mem_filter.mpr ⟨mem_univ _,fun a => (mem_filter.mp hz).2 (h z a)⟩

private theorem Almost.left [Nonempty V] {p : U × V → Prop} (h : Almost p)
    (q : U → Prop) (g : ∀ z, p z → q z.1) : Almost q := by
  have e : miss (fun z : U × V => q z.1) = miss q * Fintype.card V := by
    simp only [miss_sum, Fintype.sum_prod_type, sum_mul]
    apply sum_congr rfl
    intro u _
    rw [mul_comm, ← card_univ (α := V)]
    exact sum_const_nat (fun _ _ => rfl)
  have f := (Nat.mul_le_mul_left 4096 (covers (q := fun z => q z.1) g)).trans h
  rw [e,Fintype.card_prod,← mul_assoc] at f
  exact Nat.le_of_mul_le_mul_right f Fintype.card_pos

private theorem Almost.right [Nonempty U] {p : U × V → Prop} (h : Almost p)
    (q : V → Prop) (g : ∀ z, p z → q z.2) : Almost q := by
  have e : Almost (fun z : V × U => p ((Equiv.prodComm V U) z)) := by
    unfold Almost at h ⊢
    have swap : miss (fun z : V × U => p ((Equiv.prodComm V U) z)) = miss p := by
      rw [miss_sum,miss_sum]
      exact Fintype.sum_equiv (Equiv.prodComm V U) _ _ fun _ => rfl
    rw [swap,Fintype.card_prod,mul_comm (Fintype.card V)]
    rw [Fintype.card_prod] at h
    exact h
  exact e.left q (fun z => g (z.2,z.1))

theorem audit (a : Axes I A F) (H : C → Data I D)
    (count : T.card = d+1)
    (large : 4096 ≤ Fintype.card F)
    (room : 2*(coeffDeg I D + 4*d) ≤ Fintype.card F)
    (enough : D.card ≤ d)
    (x : Vault C I A T × F → Bool) (c : C)
    (good : Almost (Ticket a H (entries x) c)) :
    Satisfies (H c) (decoded a d (main (entries x))) := by
  let v := entries x
  have left := good.left (Pass d (main v)) fun _ h => Audit.pass count h.1
  have right := good.right
    (fun z => Pass d (quot v c) z.1 ∧ Gate a (H c) (main v) (quot v c) z.2)
    fun _ h => ⟨Audit.pass count h.2.1,h.2.2.result⟩
  have low := right.left (Pass d (quot v c)) fun _ h => h.1
  have eq := right.right (Gate a (H c) (main v) (quot v c)) fun _ h => h.2
  exact verify a (H c) (main v) (quot v c) large room enough left low
    ((Nat.mul_le_mul_right _ (show 16 ≤ 4096 by decide)).trans eq)

theorem ticket (a : Axes I A F) [Fintype C] {p : C → (U → Bool) → Bool}
    (circuit : ∀ c, MaximumTransversals.Proximity.Circuit U (p c) n)
    (size : Fintype.card C*n + Fintype.card U + 1 ≤ Fintype.card (Address I D))
    (count : T.card = d+1)
    (large : 4096 ≤ Fintype.card F)
    (hj : Fintype.card (Tr I) ≤ Fintype.card F)
    (hw : wireDeg I D ≤ d) (hg : coeffDeg I D - D.card + 2 * wireDeg I D + D.card ≤ d)
    (room : 2*(coeffDeg I D + 4*d) ≤ Fintype.card F) :
    ∃ r : C → Tape A → ((Vault C I A T × F) → Bool) → Prop,
      (∀ c t, Formula.Small (Fintype.card F) 19 (r c t)) ∧
      (∀ u, ∃ x, ∀ c, p c u = true → ∀ t, r c t x) ∧
      (∀ x, ∃ u, ∀ c, Almost (fun t => r c t x) → p c u = true) := by
  obtain ⟨H,make,check⟩ := wire_grid circuit size
  refine ⟨fun c t x => Ticket a H (entries x) c t,
    ticket_small a H T (by omega) le_rfl hj,?_,?_⟩
  · intro u
    obtain ⟨w,ok⟩ := make u
    obtain ⟨x,yes⟩ := ticket_honest a H count hw hg w
    exact ⟨x, fun c h => yes c (ok c h)⟩
  · intro x
    obtain ⟨u,good⟩ := check (decoded a d (main (entries x)))
    exact ⟨u,fun c h => good c (audit a H count large room (by omega) x c h)⟩

end ShortClauses.ExactLine
end
end

-- TestExactWire
section
/-
A circuit of cost n gives a gate list of length at most n and at most
n private wire addresses. Constants are permitted as truth tables
ignoring both arguments. We prove extension and uniqueness of the
output directly by induction, including arbitrary sharing.
-/

open Finset
open scoped Classical
noncomputable section
namespace ShortClauses.Wiring
open Frequencies MaximumTransversals.Proximity

variable {A B : Type} {n : ℕ}

structure Net (B : Type) where
  used : Finset B
  gs : Finset (Gate B)
  closed : ∀ g ∈ gs, g.out ∈ used ∧ g.x ∈ used ∧ g.y ∈ used

namespace Net

def Model (P : Net B) (w : B → Bool) : Prop :=
  ∀ g ∈ P.gs, w g.out = g.op (w g.x) (w g.y)

structure Stable (P Q : Net B) : Prop where
  sub : P.used ⊆ Q.used
  valid : ∀ w, Q.Model w → P.Model w
  extend : ∀ w, P.Model w → ∃ v, Q.Model v ∧ ∀ i ∈ P.used, v i = w i
  cost : Q.gs.card + P.used.card ≤ Q.used.card + P.gs.card

lemma Stable.refl (P : Net B) : Stable P P :=
  ⟨Subset.rfl,fun _ h => h,fun w h => ⟨w,h,fun _ _ => rfl⟩,by omega⟩

lemma Stable.trans {P Q R : Net B} (h : Stable P Q) (g : Stable Q R) : Stable P R := by
  refine ⟨h.sub.trans g.sub,fun w e => h.valid w (g.valid w e),?_,?_⟩
  · intro w e
    obtain ⟨v,hv,ev⟩ := h.extend w e
    obtain ⟨u,hu,eu⟩ := g.extend v hv
    exact ⟨u,hu,fun i hi => (eu i (h.sub hi)).trans (ev i hi)⟩
  · have := h.cost
    have := g.cost
    omega

lemma Model.agree {P : Net B} {w v : B → Bool} (h : P.Model w)
    (e : ∀ i ∈ P.used, v i = w i) : P.Model v := by
  intro g hg
  obtain ⟨ho,hx,hy⟩ := P.closed g hg
  rw [e _ ho,e _ hx,e _ hy]
  exact h g hg

lemma spare [Fintype B] (P : Net B) (h : P.used.card < Fintype.card B) :
    ∃ i, i ∉ P.used := by
  rw [← card_univ] at h
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨i,hi⟩

lemma append (P : Net B) {i x y : B} (op : Bool → Bool → Bool) (hi : i ∉ P.used)
    (hx : x ∈ insert i P.used) (hy : y ∈ insert i P.used)
    (ok : ∀ w : B → Bool, ∃ t, t = op (Function.update w i t x) (Function.update w i t y)) :
    ∃ Q : Net B, Stable P Q ∧ Q.used.card = P.used.card + 1 ∧ i ∈ Q.used ∧
      ∀ w, Q.Model w → w i = op (w x) (w y) := by
  let g : Gate B := ⟨x,y,i,op⟩
  have closed : ∀ r ∈ insert g P.gs,
      r.out ∈ insert i P.used ∧ r.x ∈ insert i P.used ∧ r.y ∈ insert i P.used := by
    intro r hr
    rcases mem_insert.mp hr with rfl|a
    · exact ⟨mem_insert_self _ _,hx,hy⟩
    · obtain ⟨ho,hu,hv⟩ := P.closed r a
      exact ⟨mem_insert_of_mem ho,mem_insert_of_mem hu,mem_insert_of_mem hv⟩
  let Q : Net B := ⟨insert i P.used, insert g P.gs,closed⟩
  have spec (w) : Q.Model w ↔ w i = op (w x) (w y) ∧ P.Model w := by
    simp only [Q,g,Model,forall_mem_insert]
  refine ⟨Q,⟨subset_insert _ _,fun w hw => ((spec w).mp hw).2,?_,?_⟩,
    card_insert_of_notMem hi,mem_insert_self _ _,fun w hw => ((spec w).mp hw).1⟩
  · intro w hw
    obtain ⟨t,ht⟩ := ok w
    have e : ∀ j ∈ P.used, Function.update w i t j = w j :=
      fun j hj => Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _ _
    exact ⟨_,(spec _).mpr ⟨by rw [Function.update_self]; exact ht,hw.agree e⟩,e⟩
  · simp only [Q,card_insert_of_notMem hi]
    have := card_insert_le g P.gs
    omega

/-- Extending an already computed prefix gives the share constructor
a reusable output address. Inputs may alias, as needed by renaming. -/
theorem compile [Fintype B] {p : (A → Bool) → Bool} {n : ℕ}
    (h : Circuit A p n) (P : Net B) (e : A → B)
    (he : ∀ i, e i ∈ P.used) (room : n + P.used.card ≤ Fintype.card B) :
    ∃ (Q : Net B) (o : B), Stable P Q ∧ Q.used.card ≤ P.used.card+n ∧ o ∈ Q.used ∧
      ∀ w, Q.Model w → ∀ x : A → Bool, (∀ i, w (e i) = x i) → w o = p x := by
  induction h generalizing P with
  | input i =>
    exact ⟨P,e i,Stable.refl _,by omega,he i,fun _ _ _ h => h i⟩
  | const b =>
    obtain ⟨o,free⟩ := P.spare (by omega)
    have mem : o ∈ insert o P.used := mem_insert_self _ _
    obtain ⟨Q,hq,cq,ho,ok⟩ := P.append (fun _ _ => b) free mem mem (fun _ => ⟨b,rfl⟩)
    exact ⟨Q,o,hq,cq.le,ho,fun w hw _ _ => ok w hw⟩
  | gate op _ _ il ir =>
    obtain ⟨Q,u,hq,cq,hu,ok₁⟩ := il P e he (by omega)
    obtain ⟨R,v,hr,cr,hv,ok₂⟩ := ir Q e (fun i => hq.sub (he i)) (by omega)
    obtain ⟨o,free⟩ := R.spare (by omega)
    have eu : u ≠ o := fun e => free (e ▸ hr.sub hu)
    have ev : v ≠ o := fun e => free (e ▸ hv)
    obtain ⟨S,hs,cs,ho,ok⟩ := R.append op free
      (mem_insert_of_mem (hr.sub hu)) (mem_insert_of_mem hv) (fun w =>
        ⟨op (w u) (w v),by rw [Function.update_of_ne eu,Function.update_of_ne ev]⟩)
    refine ⟨S,o,(hq.trans hr).trans hs,by omega,ho,?_⟩
    intro w hw x hx
    have wr := hs.valid w hw
    rw [ok w hw,ok₁ w (hr.valid w wr) x hx,ok₂ w wr x hx]
  | rename f _ ih =>
    obtain ⟨Q,o,hq,cq,ho,ok⟩ := ih P (fun i => e (f i)) (fun i => he (f i)) room
    exact ⟨Q,o,hq,cq,ho,fun w hw x hx => ok w hw (fun i => x (f i)) (fun i => hx (f i))⟩
  | @share A f g m n _ _ ia ib =>
    obtain ⟨Q,u,hq,cq,hu,ok₁⟩ := ia P e he (by omega)
    let e' := fun i : Option A => Option.elim i u e
    have he' : ∀ i, e' i ∈ Q.used := by
      rintro (_|i)
      · exact hu
      · exact hq.sub (he i)
    obtain ⟨R,o,hr,cr,ho,ok₂⟩ := ib Q e' he' (by omega)
    refine ⟨R,o,hq.trans hr,by omega,ho,?_⟩
    intro w hw x hx
    apply ok₂ w hw (fun i => Option.elim i (f x) x)
    rintro (_|i)
    · exact ok₁ w (hr.valid w hw) x hx
    · exact hx i
  | weaken _ _ ih =>
    obtain ⟨Q,o,hq,cq,ho,ok⟩ := ih P e he (by omega)
    exact ⟨Q,o,hq,by omega,ho,ok⟩

end Net
end ShortClauses.Wiring
end
end

-- TestExactLocal
section
/-
One uniform set of 4n+1 clause occurrences per tape. Identity gates
pad shorter lists. A private filling exists for every accepting
input, and satisfying all occurrences forces acceptance.
-/

open Finset
open scoped Classical
noncomputable section
namespace ShortClauses.Wiring
open Frequencies MaximumTransversals.Proximity

variable {A B : Type} {n : ℕ}

abbrev Index (n : ℕ) := Option (Fin n × Bool × Bool)

theorem index_size (n : ℕ) : Fintype.card (Index n) = 4*n+1 := by
  simp only [Index,Fintype.card_option,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  omega

private theorem toList (P : Net B) (o : B) (h : P.gs.card ≤ n) :
    ∃ r : Index n → Clause B, ∀ w, (∀ i, Holds w (r i)) ↔ w o = true ∧ P.Model w := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card P.gs ≤ Fintype.card (Fin n) by simpa using h)
  let gs (j : Fin n) : Gate B :=
    if h : ∃ g, e g = j then h.choose.val else ⟨o,o,o,fun a _ => a⟩
  have eq (g : P.gs) : gs (e g) = g.val := by
    have ex : ∃ g', e g' = e g := ⟨g,rfl⟩
    unfold gs; rw [dite_eq_left ex,e.injective ex.choose_spec]
  refine ⟨encode gs o,?_⟩
  intro w
  rw [encode_iff]
  apply and_congr_right
  intro _
  constructor
  · intro valid g hg
    have := valid (e ⟨g,hg⟩)
    rw [eq] at this
    exact this
  · intro valid j
    by_cases hj : ∃ g, e g = j
    · unfold gs; rw [dite_eq_left hj]
      exact valid _ hj.choose.property
    · unfold gs; rw [dite_eq_right hj]

theorem local_circuit [Fintype A] {f : (A → Bool) → Bool} (h : Circuit A f n) :
    ∃ r : Index n → Clause (A ⊕ Fin n),
      (∀ x, f x = true → ∃ w, ∀ i, Holds (Sum.elim x w) (r i)) ∧
      (∀ m, (∀ i, Holds m (r i)) → f (fun a => m (.inl a)) = true) := by
  let e : A ↪ A ⊕ Fin n := ⟨Sum.inl,Sum.inl_injective⟩
  let P : Net (A ⊕ Fin n) := ⟨univ.map e,∅,by simp⟩
  have count : P.used.card = Fintype.card A := by simp [P]
  have ok (a : A) : e a ∈ P.used := mem_map.mpr ⟨a,mem_univ _,rfl⟩
  obtain ⟨Q,o,st,cost,_,out⟩ := Net.compile h P e ok
    (by rw [count,Fintype.card_sum,Fintype.card_fin,add_comm])
  have low : Q.gs.card ≤ n := by
    have c := st.cost
    rw [show P.gs.card = 0 by rfl] at c
    omega
  obtain ⟨r,spec⟩ := toList Q o low
  refine ⟨r,?_,?_⟩
  · intro x hx
    let u : A ⊕ Fin n → Bool := Sum.elim x fun _ => false
    obtain ⟨m,hm,agree⟩ := st.extend u (by simp [Net.Model,P])
    have read (a : A) : m (e a) = x a := agree _ (ok a)
    have yes := (spec m).mpr ⟨(out m hm x read).trans hx,hm⟩
    refine ⟨fun i => m (.inr i),?_⟩
    have eq : Sum.elim x (fun i => m (.inr i)) = m := by
      funext a
      cases a with
      | inl a => exact (read a).symm
      | inr _ => rfl
    rw [eq]
    exact yes
  · intro m all
    obtain ⟨yes,valid⟩ := (spec m).mp all
    exact (out m valid _ (fun _ => rfl)).symm.trans yes

end ShortClauses.Wiring
end
end

-- TestExactJoin
section
/-
Join the local circuits to one Boolean clause table. Auxiliary wires
are private to each (sender,tape). If a tape fails, some occurrence in
its own list fails for every private filling. Each list has 4n+1 slots.
-/

open Finset
open scoped Classical
noncomputable section
namespace ShortClauses.Wiring
open Frequencies MaximumTransversals.Proximity MaximumTransversals.Scalar.Coset

variable {B C T R : Type} {n Q L : ℕ}

abbrev Home (B C T : Type) (n : ℕ) := B ⊕ C × T × Fin n

def address (c : C) (t : T) : B ⊕ Fin n → Home B C T n :=
  Sum.elim Sum.inl fun j => .inr (c,t,j)

def labelled (c : C) (t : T) (r : Clause (B ⊕ Fin n)) : Clause (Home B C T n) :=
  fun i => (address c t (r i).1, (r i).2)

def project (m : Home B C T n → Bool) (x : B) : Bool := m (.inl x)

private theorem weight {I : Type} [Fintype I] (s : Finset I)
    (hp : 0 < Fintype.card I) (hq : 0 < Q) (h : Fintype.card I ≤ Q * s.card) :
    1 / (Q : ℝ) ≤ ∑ _ ∈ s, 1 / (Fintype.card I : ℝ) := by
  have pq : (0 : ℝ) < Q := by exact_mod_cast hq
  have pi : (0 : ℝ) < Fintype.card I := by exact_mod_cast hp
  rw [sum_const, nsmul_eq_mul, mul_one_div, div_le_div_iff₀ pq pi, one_mul, mul_comm]
  exact_mod_cast h

private theorem count_bad [Fintype T]
    (p : C → T → (B → Bool) → Prop) (r : C → T → Index n → Clause (B ⊕ Fin n))
    (ok : ∀ c t m, (∀ i, Holds m (r c t i)) → p c t (fun b => m (.inl b)))
    (m : Home B C T n → Bool) (c : C) :
    miss (fun t => p c t (project m)) ≤
      (univ.filter (fun i : T × Index n => ¬Holds m (labelled c i.1 (r c i.1 i.2)))).card := by
  let bad := univ.filter (fun i : T × Index n => ¬Holds m (labelled c i.1 (r c i.1 i.2)))
  have sub : univ.filter (fun t => ¬p c t (project m)) ⊆ bad.image Prod.fst := by
    intro t ht
    by_contra no
    apply (mem_filter.mp ht).2
    apply ok c t (fun a => m (address c t a))
    intro i
    by_contra fail
    exact no (mem_image.mpr ⟨(t,i), mem_filter.mpr ⟨mem_univ _,fail⟩, rfl⟩)
  exact (card_le_card sub).trans card_image_le

theorem combine [Fintype B] [Fintype C] [Fintype T] [Nonempty T]
    {active : R → C → Prop} (p : C → T → (B → Bool) → Prop)
    (circuit : ∀ c t, Circuit B (fun x => decide (p c t x)) n)
    (good : ∀ w, ∃ x, ∀ c, ¬active w c → ∀ t, p c t x)
    (bad : ∀ x, ∃ w, ∀ c, active w c →
      Fintype.card T ≤ 4096 * miss (fun t => p c t x))
    (bits : Fintype.card B + Fintype.card C * (Fintype.card T * n) ≤ L)
    (count : Fintype.card T * (4*n+1) ≤ L)
    (gap : 4096*(4*n+1) ≤ Q) :
    Nonempty (Check C R active Q L) := by
  choose r supply valid using fun c t => local_circuit (circuit c t)
  choose decode low using bad
  let I := T × Index n
  have size : Fintype.card I = Fintype.card T * (4*n+1) := by
    rw [Fintype.card_prod,index_size]
  have pos : 0 < Fintype.card I := Fintype.card_pos
  have pi : (0 : ℝ) < Fintype.card I := by exact_mod_cast pos
  refine ⟨{
    B := Home B C T n
    I := I
    bits := by
      rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin]
      exact bits
    count := by rw [size]; exact count
    record := fun m => decode (project m)
    μ := fun _ _ => 1 / (Fintype.card I : ℝ)
    q := fun c i => labelled c i.1 (r c i.1 i.2)
    mass := ?_
    pos := fun _ _ => (one_div_pos.mpr pi).le
    honest := ?_
    reject := ?_
  }⟩
  · intro c
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one_div,div_self pi.ne']
  · intro w
    obtain ⟨x,hx⟩ := good w
    have aux (c : C) (t : T) : ∃ y, ¬active w c → ∀ i, Holds (Sum.elim x y) (r c t i) := by
      by_cases h : active w c
      · exact ⟨fun _ => false, fun hn => (hn h).elim⟩
      · obtain ⟨y,hy⟩ := supply c t x (decide_eq_true (hx c h t))
        exact ⟨y,fun _ => hy⟩
    choose y yes using aux
    let m : Home B C T n → Bool := Sum.elim x fun i => y i.1 i.2.1 i.2.2
    refine ⟨m,?_⟩
    intro c hc i _
    have eq : (fun a => m (address c i.1 a)) = Sum.elim x (y c i.1) := by
      funext a
      cases a <;> rfl
    change Holds (fun a => m (address c i.1 a)) (r c i.1 i.2)
    rw [eq]
    exact yes c i.1 hc i.2
  · intro m c hc
    apply weight _ pos (by omega)
    have enough := (low (project m) c hc).trans (Nat.mul_le_mul_left 4096
      (count_bad p r (fun c t m h => of_decide_eq_true (valid c t m h)) m c))
    rw [size]
    exact (Nat.mul_le_mul_right (4*n+1) enough).trans (by
      rw [mul_right_comm 4096]
      exact Nat.mul_le_mul_right _ gap)

end ShortClauses.Wiring
end
end

-- TestExactVolume
section
/-
All symbols, traces, and auxiliary bits contribute to the table size.
The tape count includes zero directions and all coordinates are tested
together. The cost estimates below bound the full occurrence space,
without merging clauses of equal content.
-/

open Finset
open scoped Classical
namespace ShortClauses.ExactLine.Volume
open MaximumTransversals.Scalar.Coset

variable {N x y d g : ℕ}

def Fits (N x d : ℕ) : Prop := x ≤ N^d

private theorem unit (h : x ≤ N) : Fits N x 1 := by simpa [Fits] using h

private theorem Fits.mul (h : Fits N x d) (k : Fits N y g) :
    Fits N (x*y) (d+g) := by
  unfold Fits
  rw [pow_add]
  exact Nat.mul_le_mul h k

private theorem Fits.add (h : Fits N x d) (k : Fits N y g) (b : 2 ≤ N) :
    Fits N (x+y) (max d g + 1) := by
  unfold Fits
  rw [pow_succ]
  apply le_trans _ (Nat.mul_le_mul_left _ b)
  rw [mul_two]
  exact Nat.add_le_add (le_trans h (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    (le_trans k (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))

private theorem Fits.pad (h : Fits N x d) (b : 2 ≤ N) (a : d ≤ g) : Fits N x g :=
  le_trans h (Nat.pow_le_pow_right (by omega) a)

variable {F A C J I : Type} [Fintype F] [Fintype A] [Fintype C] [Fintype J] [Fintype I]

private theorem steps (b : 2 ≤ N) (j : Fintype.card J ≤ N) :
    Fits N (Fintype.card (Steps J)) 2 := by
  rw [Fintype.card_fin]
  exact (unit j).add (unit (by omega)) b

private theorem sheet (T : Finset F) (b : 2 ≤ N) (q : Fintype.card F ≤ N)
    (j : Fintype.card J ≤ N) (a : Fits N (Fintype.card A) 3) :
    Fits N (Fintype.card (Sheet J A T)) 11 := by
  have t : Fintype.card T ≤ N := by
    rw [Fintype.card_coe]
    exact (card_le_univ _).trans q
  let r := unit j
  simp only [Sheet,Fintype.card_sum,Fintype.card_prod]
  exact (r.mul a).add ((a.mul a).mul (r.mul ((unit q).mul (steps b t)))) b

private theorem vault (T : Finset F) (b : 2 ≤ N) (q : Fintype.card F ≤ N)
    (i : Fintype.card (Tr I) ≤ N) (a : Fintype.card A ≤ N) (c : Fintype.card C ≤ N) :
    Fits N (Fintype.card (Vault C I A T)) 14 := by
  have aw := unit a
  have big : Fits N (Fintype.card (Triple A)) 3 := by
    rw [Fintype.card_prod,Fintype.card_prod]
    exact aw.mul (aw.mul aw)
  have one : Fintype.card Unit ≤ N := by simp; omega
  rw [Fintype.card_sum,Fintype.card_prod (α := C),
    Fintype.card_sum (α := Sheet (Tr I) (Triple A) T),
    Fintype.card_prod (α := Triple A) (β := Steps (Tr I))]
  exact (sheet T b q one (aw.pad b (by decide : 1 ≤ 3))).add
    ((unit c).mul ((sheet T b q i big).add (big.mul (steps b i)) b)) b

private theorem tape (a : Fintype.card A ≤ N) : Fits N (Fintype.card (Tape A)) 11 := by
  let aw := unit a
  let big := aw.mul (aw.mul aw)
  simp only [Tape,Triple,Fintype.card_prod]
  exact (aw.mul aw).mul ((big.mul big).mul big)

theorem totals (T : Finset F) (b : 4 ≤ N) (q : Fintype.card F ≤ N)
    (i : Fintype.card (Tr I) ≤ N) (a : Fintype.card A ≤ N) (c : Fintype.card C ≤ N)
    (power : Fintype.card F ^ 39 ≤ N^4) :
    Fintype.card (Vault C I A T × F) + Fintype.card C *
      (Fintype.card (Tape A) * Fintype.card F^39) ≤ N^17 ∧
    Fintype.card (Tape A) * (4 * Fintype.card F^39 + 1) ≤ N^17 := by
  have large : 2 ≤ N := by omega
  have u := unit c
  have t := tape a
  have n : Fits N (Fintype.card F^39) 4 := power
  rw [Fintype.card_prod (α := Vault C I A T)]
  exact ⟨((vault T large q i a c).mul (unit q)).add (u.mul (t.mul n)) large,
    t.mul (((unit b).mul n).add (unit (by omega)) large)⟩

end ShortClauses.ExactLine.Volume
end

-- TestExactPrime
section
/-
Concrete, uniform size bounds. Circuits for all senders together
take at most S² gates. We use the least m ≥ 10 for this budget,
a prime between 100m² and 200m², and degree bound 5m².
-/

namespace ShortClauses.ExactLine

variable {S m q : ℕ}

def L (S : ℕ) := Nat.log 2 S + 2

structure Scale (S m q : ℕ) : Prop where
  size : 2 ≤ S
  side : 10 ≤ m
  room : 10*S^2 ≤ m^m
  first : ∀ l, 10 ≤ l → l < m → l^l < 10*S^2
  lower : 100*m^2 < q
  upper : q ≤ 200*m^2

theorem parameters (hs : 2 ≤ S) :
    ∃ (m : ℕ) (F : Type) (_ : Field F) (_ : Fintype F), Scale S m (Fintype.card F) := by
  let ok (m : ℕ) := 10 ≤ m ∧ 10*S^2 ≤ m^m
  have pick : ∃ m, ok m := by
    refine ⟨10+10*S^2,Nat.le_add_right _ _,?_⟩
    exact (Nat.le_add_left _ _).trans (Nat.le_self_pow (by omega) _)
  let m := Nat.find pick
  have side : 10 ≤ m := (Nat.find_spec pick).1
  obtain ⟨q,hq,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (100*m^2) (by positivity)
  have : Fact (Nat.Prime q) := ⟨hq⟩
  refine ⟨m,ZMod q,inferInstance,inferInstance,?_⟩
  rw [ZMod.card]
  exact ⟨hs,side,(Nat.find_spec pick).2,
    fun l hl h => lt_of_not_ge (fun e => Nat.find_min pick h ⟨hl,e⟩),lo,by omega⟩

namespace Scale

theorem large (p : Scale S m q) : 4096 ≤ q := by
  nlinarith only [p.lower,p.side]

private theorem budget (hs : 2 ≤ S) : 10*S^2 ≤ S^6 := by
  rw [show (6:ℕ) = 4+2 by decide,pow_add]
  exact Nat.mul_le_mul_right _ ((show 10 ≤ 2^4 by decide).trans (Nat.pow_le_pow_left hs _))

theorem power (p : Scale S m q) : m^m ≤ S^34 := by
  rcases p.side.eq_or_lt with h|h
  · rw [← h]
    exact (show 10^10 ≤ (2:ℕ)^34 by decide).trans (Nat.pow_le_pow_left p.size _)
  let r := m-1
  have hr : 10 ≤ r := by omega
  have prev := (p.first r hr (by omega)).le.trans (budget p.size)
  have a : m ≤ r*r := by
    have := Nat.mul_le_mul_left r (show 2 ≤ r by omega)
    omega
  have b : m ≤ r*2 := by omega
  have c : m^m ≤ (r^r)^4 := by
    apply (Nat.pow_le_pow_left a m).trans
    apply (Nat.pow_le_pow_right (show 0 < r*r by positivity) b).trans
    rw [← pow_two,← pow_mul,← pow_mul]
    ring_nf
    exact le_rfl
  refine c.trans ((Nat.pow_le_pow_left prev _).trans ?_)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by have := p.size; omega) (by decide)

theorem ambient (p : Scale S m q) : q^m ≤ S^170 := by
  have h : q ≤ m^5 := by
    rw [show (5:ℕ) = 3+2 by decide,pow_add]
    exact p.upper.trans (Nat.mul_le_mul_right _
      ((show 200 ≤ 10^3 by decide).trans (Nat.pow_le_pow_left p.side _)))
  calc
    q^m ≤ (m^5)^m := Nat.pow_le_pow_left h _
    _ = (m^m)^5 := by rw [← pow_mul,mul_comm 5, pow_mul]
    _ ≤ (S^34)^5 := Nat.pow_le_pow_left p.power _
    _ = S^170 := by rw [← pow_mul]

theorem field (p : Scale S m q) : q ≤ L S ^ 11 := by
  have l : 3 ≤ L S := by
    have := Nat.log_pos (by decide : 1 < 2) p.size
    unfold L
    omega
  have h : m ≤ L S ^ 3 := by
    have step : 9*L S ≤ L S ^ 3 := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left l 2)
    apply le_trans _ step
    rcases p.side.eq_or_lt with e|e
    · omega
    let r := m-1
    have hr : 10 ≤ r := by omega
    have prev := (p.first r hr (by omega)).le.trans (budget p.size)
    have h : 2^r ≤ (2:ℕ)^((Nat.log 2 S + 1)*6) := by
      rw [pow_mul]
      exact ((Nat.pow_le_pow_left (by omega : 2 ≤ r) _).trans prev).trans
        (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) S).le _)
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) h
    rw [Nat.log_pow (by decide : 1 < 2)] at this
    unfold L
    omega
  rw [show (11:ℕ) = 5+3*2 by decide,pow_add,pow_mul]
  exact p.upper.trans (Nat.mul_le_mul
    ((show 200 ≤ 3^5 by decide).trans (Nat.pow_le_pow_left l _)) (Nat.pow_le_pow_left h _))

theorem gap (p : Scale S m q) : 4096*(4*q^39+1) ≤ L S ^ 451 := by
  have hq := p.large
  have big : 1 ≤ q^39 := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ q*(q*q^39) := Nat.mul_le_mul hq (by
      have := Nat.mul_le_mul_right (q^39) (show 5 ≤ q by omega)
      omega)
    _ = q^41 := by rw [pow_succ' q 40,pow_succ' q 39]
    _ ≤ (L S^11)^41 := Nat.pow_le_pow_left p.field _
    _ = _ := by rw [← pow_mul]

end Scale
end ShortClauses.ExactLine
end

-- TestExactCommon
section
/-
Direct common-table test by full-line interpolation. All assumptions
are finite circuit and record hypotheses. The field, grid, shared
word, traces, and auxiliaries are constructed. No proximity tester
or low-degree-testing theorem is assumed.
-/

open Finset
open scoped Classical
noncomputable section
namespace ShortClauses
namespace ExactLine
open MaximumTransversals.Scalar MaximumTransversals.Scalar.Coset

variable {F A C R I : Type} [Field F] [Fintype F] [AddCommGroup A] [Module F A]
    [Fintype A] [Fintype C] [Fintype I] {D T : Finset F}
    {d m S N : ℕ} {active : R → C → Prop}

private theorem from_ticket (a : Axes I A F)
    (input : Testable C R active S)
    (size : Fintype.card C*S + S + 1 ≤ Fintype.card (Address I D))
    (count : T.card = d+1)
    (large : 4096 ≤ Fintype.card F)
    (hj : Fintype.card (Tr I) ≤ Fintype.card F)
    (hw : wireDeg I D ≤ d) (hg : coeffDeg I D - D.card + 2 * wireDeg I D + D.card ≤ d)
    (room : 2*(coeffDeg I D + 4*d) ≤ Fintype.card F)
    (q : Fintype.card F ≤ N)
    (sizeA : Fintype.card A ≤ N)
    (sizeC : Fintype.card C ≤ N)
    (power : Fintype.card F ^ 39 ≤ N^4)
    (gap : 4096 * (4*Fintype.card F^39+1) ≤ L S ^ 451)
    (sum : N^17 ≤ S^2890) :
    Nonempty (Check C R active (L S ^ 451) (S^2890)) := by
  obtain ⟨l,_,fits,p,circuit,good,decode⟩ := input
  obtain ⟨r,low,cert,sound⟩ := ticket a circuit
    (D := D) (by rw [Fintype.card_fin]; omega) count large hj hw hg room
  have bound := Volume.totals T (by omega : 4 ≤ N) q (hj.trans q) sizeA sizeC power
  refine Wiring.combine (n := Fintype.card F^39) r low ?_ ?_ (bound.1.trans sum)
    (bound.2.trans sum) gap
  · intro w
    obtain ⟨u,ok⟩ := good w
    obtain ⟨x,yes⟩ := cert u
    exact ⟨x,fun c h => yes c (ok c h)⟩
  · intro x
    obtain ⟨u,pass⟩ := sound x
    obtain ⟨w,no⟩ := decode u
    exact ⟨w,fun c h => le_of_not_ge (fun ok => no c h (pass c ok))⟩

private theorem scale (p : Scale S m (Fintype.card F))
    (hc : Fintype.card C ≤ S) (input : Testable C R active S) :
    Nonempty (Check C R active (L S ^ 451) (S^2890)) := by
  let I := Fin m
  let : DecidableEq I := fun i j => Classical.propDecidable (i = j)
  let q := Fintype.card F
  let N := q^m
  have side := p.side
  have lower : 100*m^2 < q := p.lower
  have positive : m ≤ m^2 := Nat.le_self_pow (by decide) m
  have squares : S ≤ S^2 := Nat.le_self_pow (by decide) S
  have coord : m ≤ q := by omega
  have ambient : q ≤ N := Nat.le_self_pow (by omega) _
  have capacity := p.room
  have sc : S ≤ N :=
    (show S ≤ m^m by omega).trans (Nat.pow_le_pow_left coord m)
  have size : Fintype.card C*S + S + 1 ≤ m^m := by
    have := Nat.mul_le_mul_right S hc
    have h := p.size
    rw [← sq] at this
    omega
  have card : (univ : Finset F).card = q := card_univ
  obtain ⟨D,_,hd⟩ := exists_subset_card_eq
    (show m ≤ (univ : Finset F).card by omega)
  obtain ⟨T,_,ht⟩ := exists_subset_card_eq
    (show 5*m^2+1 ≤ (univ : Finset F).card by omega)
  have count : Fintype.card (Address I D) = m^m := by
    rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,hd]
  have tr : Fintype.card (Tr I) = 3*m := by
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin]
    omega
  have w : wireDeg I D ≤ m^2 := by
    rw [wireDeg,Fintype.card_fin,hd,sq]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have coeff : coeffDeg I D ≤ 3*m^2 := by
    rw [coeffDeg,tr,hd,sq,← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have a : Fintype.card (I → F) ≤ N := by
    rw [Fintype.card_fun,Fintype.card_fin]
  have power : q^39 ≤ N^4 := by
    unfold N
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have sum : N^17 ≤ S^2890 := by
    apply (Nat.pow_le_pow_left p.ambient 17).trans
    rw [← pow_mul]
  have hj : Fintype.card (Tr I) ≤ q := by omega
  have room : 2*(coeffDeg I D+4*(5*m^2)) ≤ q := by omega
  exact from_ticket (Axes.standard I F) input (size.trans count.ge) ht p.large hj
    (by omega) (by omega) room ambient a (hc.trans sc) power p.gap sum

end ExactLine

/-- A direct table of polynomial size, with a uniform lower bound on
the fraction of rejected clauses for every active sender. -/
theorem common_short {C R : Type} [Fintype C] {active : R → C → Prop} {S : ℕ}
    (hs : 2 ≤ S) (hc : Fintype.card C ≤ S) (input : Testable C R active S) :
    Nonempty (Check C R active ((Nat.log 2 S + 2)^451) (S^2890)) := by
  obtain ⟨_,_,_,_,p⟩ := ExactLine.parameters hs
  simpa only [ExactLine.L] using ExactLine.scale p hc input

end ShortClauses
end
end

-- TestExactRecord
section
/-
Concrete record version. For t = 2^τ units the uses in the two layouts
have ambient index bound n = t^6. The reciprocal gap can then be
chosen to be (144τ+2)^451 and the table bound to be n^69360.
-/

namespace ShortClauses

theorem Check.raise_limits {C R : Type} {active : R → C → Prop} {g h m n : ℕ}
    (test : Nonempty (Check C R active g m)) (pos : 0 < g) (gap : g ≤ h) (size : m ≤ n) :
    Nonempty (Check C R active h n) := by
  obtain ⟨K⟩ := test
  let _ := K.fiB
  let _ := K.fiI
  refine ⟨{
    B := K.B
    I := K.I
    bits := K.bits.trans size
    count := K.count.trans size
    record := K.record
    μ := K.μ
    q := K.q
    mass := K.mass
    pos := K.pos
    honest := K.honest
    reject := ?_
  }⟩
  intro m c hc
  exact (div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr pos)
    (Nat.cast_le.mpr gap)).trans (K.reject m c hc)

/-- The same finite record predicate as in the graph layouts. -/
theorem record_short {S C H J U : Type} [Fintype S] [Fintype C] [Fintype H] [Fintype J]
    [Fintype U] [DecidableEq C] (P : RecordData S C H J U) (hne : Nonempty (Record P))
    {n : ℕ} (hn : 2 ≤ n) (s : Fintype.card S ≤ n) (c : Fintype.card C ≤ n)
    (h : Fintype.card H ≤ n) (j : Fintype.card J ≤ n) (u : Fintype.card U ≤ n) :
    Nonempty (Check C (Record P) Record.active ((Nat.log 2 (n^24)+2)^451) (n^69360)) := by
  have large : n ≤ n^24 := Nat.le_self_pow (by decide) _
  rw [show (69360:ℕ) = 24*2890 by decide,pow_mul]
  exact common_short (hn.trans large) (c.trans large) (P.testable hne hn s c h j u)

def AtSize (n gap e : ℕ) : Prop :=
  ∀ (S C H J U : Type) [Fintype S] [Fintype C] [Fintype H] [Fintype J] [Fintype U]
    [DecidableEq C] (P : RecordData S C H J U), Nonempty (Record P) → 2 ≤ n →
    Fintype.card S ≤ n → Fintype.card C ≤ n → Fintype.card H ≤ n →
    Fintype.card J ≤ n → Fintype.card U ≤ n →
    Nonempty (Check C (Record P) Record.active gap (n^e))

set_option exponentiation.threshold 70000 in
theorem record_dyadic {n gap e τ : ℕ} (limit : n ≤ (2^τ)^6)
    (big : (144*τ+2)^451 ≤ gap) (size : 69360 ≤ e) : AtSize n gap e := by
  intro S C H J U _ _ _ _ _ _ P hne hn s c h j u
  have power : n^24 ≤ (2^τ)^(6*24) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left limit _
  have bound : Nat.log 2 (n^24) ≤ 144*τ := by
    rw [← pow_mul] at power
    have := Nat.log_mono_right (b := 2) power
    rw [Nat.log_pow (by decide : 1 < 2)] at this
    omega
  exact Check.raise_limits (record_short P hne hn s c h j u)
    (Nat.pow_pos (Nat.add_pos_right _ (by decide)))
    ((Nat.pow_le_pow_left (Nat.add_le_add_right bound 2) 451).trans big)
    (Nat.pow_le_pow_right (n := n) ((by decide : 0 < 2).trans_le hn) size)

set_option exponentiation.threshold 512 in
theorem record_binary {n gap e τ z : ℕ} (limit : n ≤ (2^τ)^6)
    (depth : τ ≤ 2^z) (big : 2^((z+8)*451) ≤ gap) (size : 69360 ≤ e) :
    AtSize n gap e := by
  apply record_dyadic limit _ size
  apply le_trans _ big
  rw [pow_mul,pow_add]
  clear big
  have h : 144*τ + 2 ≤ 2^z * 2^8 := by
    have := Nat.one_le_pow z 2 (by decide)
    omega
  exact Nat.pow_le_pow_left h 451

end ShortClauses
end
