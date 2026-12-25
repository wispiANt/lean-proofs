module

public import Shen.Structure.Circulation.Patterns
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace BrualdiShen.Crossing
open Finset Staircase
open scoped Classical

/-- Sums of a bounded number of elementary exchanges. -/
structure Filtration {M : Type*} [AddCommGroup M] (J : ℕ → Set M) : Prop where
  zero : 0 ∈ J 0
  add : ∀ {m n x y}, x ∈ J m → y ∈ J n → x + y ∈ J (m+n)
  neg : ∀ {n x}, x ∈ J n → -x ∈ J n
  mono : ∀ {m n}, m ≤ n → J m ⊆ J n

namespace Filtration
variable {M : Type*} [AddCommGroup M] {J : ℕ → Set M} (F : Filtration J)
include F

theorem plus {m n k : ℕ} {x y z : M} (hx : x ∈ J m) (hy : y ∈ J n) (h : z = x + y)
    (hk : m + n ≤ k) : z ∈ J k := h ▸ F.mono hk (F.add hx hy)

theorem minus {m n k : ℕ} {x y z : M} (hx : x ∈ J m) (hy : y ∈ J n) (h : z = x - y)
    (hk : m + n ≤ k) : z ∈ J k := F.plus hx (F.neg hy) (h.trans (sub_eq_add_neg _ _)) hk

theorem zero_mem (n : ℕ) : 0 ∈ J n := F.mono (Nat.zero_le n) F.zero

theorem sum {ι : Type*} (s : Finset ι) (f : ι → M) (n : ι → ℕ) (h : ∀ i ∈ s, f i ∈ J (n i)) :
    ∑ i ∈ s, f i ∈ J (∑ i ∈ s, n i) := by
  induction s using Finset.induction_on with
  | empty => simpa using F.zero
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact F.add (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem nsmul {n : ℕ} {x : M} (h : x ∈ J n) (a : ℕ) : a • x ∈ J (a*n) := by
  induction a with
  | zero => simpa using F.zero
  | succ a ih => rw [succ_nsmul,Nat.succ_mul]; exact F.add ih h

end Filtration

variable {r c : ℕ} {A : Board r c} {M : Type*} [AddCommGroup M] {J : ℕ → Set M}

/-- The local exchange system on the rows Z and the columns S. -/
structure Local (A : Board r c) (J : ℕ → Set M) (e : Fin r → Fin r → M)
    (Z : Finset (Fin r)) (S : Fin c → Prop) : Prop where
  filt : Filtration J
  anti : ∀ i j, e j i = -e i j
  square : ∀ u, S u → ∀ i ∈ Z, ∀ i' ∈ Z, ∀ j ∈ Z, ∀ j' ∈ Z,
    A i u = A i' u → A j u = A j' u → A i u ≠ A j u →
    e i j + e j i' + e i' j' + e j' i ∈ J 1

variable {e : Fin r → Fin r → M} {Z : Finset (Fin r)} {S : Fin c → Prop}

/-- The class of a path to the root q through the root p when needed. -/
def pathTo (A : Board r c) (e : Fin r → Fin r → M) (p q : Fin c → Fin r) (u : Fin c)
    (i : Fin r) : M := if A i u = 1 then e i (q u) else e i (p u) + e (p u) (q u)

variable {p q : Fin c → Fin r}

theorem Local.pot (L : Local A J e Z S) (hs : ∀ i x, IsSign (A i x)) {u : Fin c} (hu : S u)
    (hp : p u ∈ Z ∧ A (p u) u = 1) (hq : q u ∈ Z ∧ A (q u) u = -1)
    {i j : Fin r} (hi : i ∈ Z) (hj : j ∈ Z) (h : A i u ≠ A j u) :
    e i j - (pathTo A e p q u i - pathTo A e p q u j) ∈ J 1 := by
  have ne : (-1:ℤ) ≠ 1 := by decide
  rcases hs i u with a|a <;> rcases hs j u with b|b
  · exact absurd (a.trans b.symm) h
  · have := L.square u hu i hi _ hp.1 j hj _ hq.1 (a.trans hp.2.symm) (b.trans hq.2.symm) h
    rw [L.anti i] at this
    unfold pathTo
    rw [ite_eq_left a,ite_eq_right (b.trans_ne ne)]
    convert this using 1
    abel
  · have := L.square u hu i hi _ hq.1 j hj _ hp.1 (a.trans hq.2.symm) (b.trans hp.2.symm) h
    rw [L.anti (p u) (q u),L.anti i (p u)] at this
    unfold pathTo
    rw [ite_eq_left b,ite_eq_right (a.trans_ne ne)]
    convert this using 1
    abel
  · exact absurd (a.trans b.symm) h

/-- Agreement of the parity of the columns u,v at two rows. -/
def Same (A : Board r c) (u v : Fin c) (i l : Fin r) : Prop := A i u = A l u ↔ A i v = A l v

/-- Gaps of φ u - φ v follow the parity of u,v with the single class τ. -/
def Tor (A : Board r c) (J : ℕ → Set M) (Z : Finset (Fin r)) (φ : Fin c → Fin r → M)
    (u v : Fin c) (τ : M) (N : ℕ) : Prop :=
  ∀ i ∈ Z, ∀ l ∈ Z, (Same A u v i l → (φ u i - φ v i) - (φ u l - φ v l) ∈ J N) ∧
    (¬Same A u v i l → (φ u i - φ v i) - (φ u l - φ v l) - τ ∈ J N)

variable {φ : Fin c → Fin r → M}

theorem Tor.mono (F : Filtration J) {u v : Fin c} {τ : M} {N N' : ℕ} (h : Tor A J Z φ u v τ N)
    (hn : N ≤ N') : Tor A J Z φ u v τ N' := fun i hi l hl =>
  ⟨fun a => F.mono hn ((h i hi l hl).1 a),fun a => F.mono hn ((h i hi l hl).2 a)⟩

theorem Tor.symm (F : Filtration J) {u v : Fin c} {τ : M} {N : ℕ} (h : Tor A J Z φ u v τ N)
    (ht : τ + τ ∈ J 12) : Tor A J Z φ v u τ (N+12) := by
  intro i hi l hl
  have e : Same A v u i l ↔ Same A u v i l := by unfold Same; exact iff_comm
  rw [e]
  refine ⟨fun a => F.mono (Nat.le_add_right _ _) ?_,fun a => ?_⟩
  · convert F.neg ((h i hi l hl).1 a) using 1; abel
  · refine F.plus (F.neg ((h i hi l hl).2 a)) (F.neg ht) (by abel) le_rfl

section potentials
variable (F : Filtration J) (hs : ∀ i x, IsSign (A i x))
  (hφ : ∀ u, S u → ∀ i ∈ Z, ∀ j ∈ Z, A i u ≠ A j u → e i j - (φ u i - φ u j) ∈ J 1)
include F hφ

theorem gap_cut {u v : Fin c} (hu : S u) (hv : S v) {i l : Fin r} (hi : i ∈ Z) (hl : l ∈ Z)
    (cu : A i u ≠ A l u) (cv : A i v ≠ A l v) :
    (φ u i - φ v i) - (φ u l - φ v l) ∈ J 2 :=
  F.minus (hφ v hv i hi l hl cv) (hφ u hu i hi l hl cu) (by abel) le_rfl

include hs

theorem gap_class {u v : Fin c} (hu : S u) (hv : S v) (hf : Full A u v Z)
    {i l : Fin r} (hi : i ∈ Z) (hl : l ∈ Z) (h : Same A u v i l) :
    (φ u i - φ v i) - (φ u l - φ v l) ∈ J 4 := by
  by_cases a : A i u = A l u
  · have b := h.mp a
    have neg (z : ℤ) (hz : IsSign z) : IsSign (-z) := by unfold IsSign at *; omega
    obtain ⟨m,hm,a',b'⟩ := hf _ _ (neg _ (hs i u)) (neg _ (hs i v))
    have h1 := gap_cut F hφ hu hv hi hm (by rw [a']; exact (hs i u).ne_neg)
      (by rw [b']; exact (hs i v).ne_neg)
    have h2 := gap_cut F hφ hu hv hl hm (by rw [a',← a]; exact (hs i u).ne_neg)
      (by rw [b',← b]; exact (hs i v).ne_neg)
    exact F.minus h1 h2 (by abel) le_rfl
  · exact F.mono (by norm_num) (gap_cut F hφ hu hv hi hl a fun t => a (h.mpr t))

/-- A single comparison across the two parity classes determines Tor. -/
theorem tor_of_pair {u v : Fin c} (hu : S u) (hv : S v) (hf : Full A u v Z) {τ : M} {N : ℕ}
    (ht : τ + τ ∈ J 12) {m₁ m₂ : Fin r} (h1 : m₁ ∈ Z) (h2 : m₂ ∈ Z)
    (a : A m₁ u = A m₂ u) (b : A m₁ v ≠ A m₂ v)
    (h : (φ u m₁ - φ v m₁) - (φ u m₂ - φ v m₂) - τ ∈ J N) :
    Tor A J Z φ u v τ (N + 20) := by
  intro i hi l hl
  refine ⟨fun k => F.mono (by omega) (gap_class F hs hφ hu hv hf hi hl k),fun k => ?_⟩
  have key (p q : Fin r) : Same A u v p q ↔ A p u * A p v = A q u * A q v := by
    unfold Same
    rcases hs p u with a|a <;> rcases hs p v with b|b <;> rcases hs q u with d|d <;>
      rcases hs q v with e|e <;> simp [a,b,d,e]
  have sgn (p : Fin r) : A p u * A p v = 1 ∨ A p u * A p v = -1 := by
    rcases hs p u with a|a <;> rcases hs p v with b|b <;> simp [a,b]
  have hm : ¬Same A u v m₁ m₂ := fun t => b (t.mp a)
  have cases : (Same A u v i m₁ ∧ Same A u v l m₂) ∨ (Same A u v i m₂ ∧ Same A u v l m₁) := by
    simp only [key] at hm k ⊢
    have := sgn i; have := sgn l; have := sgn m₁; have := sgn m₂
    omega
  rcases cases with ⟨k1,k2⟩|⟨k1,k2⟩
  · have g1 := gap_class F hs hφ hu hv hf hi h1 k1
    have g2 := gap_class F hs hφ hu hv hf hl h2 k2
    exact F.plus (F.add g1 h) (F.neg g2) (by abel) (by omega)
  · have g1 := gap_class F hs hφ hu hv hf hi h2 k1
    have g2 := gap_class F hs hφ hu hv hf hl h1 k2
    exact F.minus (F.minus g1 h rfl le_rfl) (F.add g2 ht) (by abel) (by omega)

/-- The four anchor rows force twice the common class to vanish. -/
theorem quad_tor {a b f : Fin c} (ha : S a) (hb : S b) (hf : S f) {e₁ e₂ e₃ e₄ : Fin r}
    (Q : Quad A a b f e₁ e₂ e₃ e₄) (h1 : e₁ ∈ Z) (h2 : e₂ ∈ Z) (h3 : e₃ ∈ Z) (h4 : e₄ ∈ Z) :
    let τ := (φ a e₁ - φ b e₁) - (φ a e₂ - φ b e₂)
    τ + τ ∈ J 12 ∧ Tor A J Z φ a b τ 20 ∧ Tor A J Z φ b f τ 36 ∧ Tor A J Z φ f a τ 40 := by
  intro τ
  have k1 := gap_cut F hφ ha hb h1 h4 Q.a14 Q.b14
  have k2 := gap_cut F hφ ha hb h2 h3 Q.a23 Q.b23
  have k3 := gap_cut F hφ hb hf h1 h2 Q.b12 Q.f12
  have k4 := gap_cut F hφ hb hf h3 h4 Q.b34 Q.f34
  have k5 := gap_cut F hφ hf ha h1 h3 Q.f13 Q.a13
  have k6 := gap_cut F hφ hf ha h2 h4 Q.f24 Q.a24
  have ht : τ + τ ∈ J 12 :=
    F.plus (F.plus (F.minus k1 k2 rfl le_rfl) (F.neg (F.plus k3 (F.neg k4) rfl le_rfl)) rfl le_rfl)
      (F.neg (F.minus k5 k6 rfl le_rfl)) (by simp only [τ]; abel) le_rfl
  refine ⟨ht,?_,?_,?_⟩
  · exact tor_of_pair F hs hφ ha hb (Q.full hs h1 h2 h3 h4) ht h1 h2 Q.a12 Q.b12 (N := 0)
      (by simpa [τ] using F.zero)
  · refine tor_of_pair F hs hφ hb hf (Q.rotate.full hs h1 h3 h4 h2) ht h1 h3 Q.b13 Q.f13 (N := 16) ?_
    exact F.minus (F.neg (F.plus k5 k2 rfl le_rfl)) ht (by simp only [τ]; abel) (by norm_num)
  · refine tor_of_pair F hs hφ hf ha (Q.rotate.rotate.full hs h1 h4 h2 h3) ht h1 h4 Q.f14 Q.a14
      (N := 20) ?_
    exact F.minus (F.plus k2 k5 rfl le_rfl) (F.plus k4 k1 rfl le_rfl) (by simp only [τ]; abel)
      (by norm_num)

/-- The class of one separated pair transfers to a further column. -/
theorem tri_tor {x u v : Fin c} (hx : S x) (hu : S u) (hv : S v) {m₁ m₂ m₃ : Fin r}
    (T : Tri A x u v m₁ m₂ m₃) (h1 : m₁ ∈ Z) (h2 : m₂ ∈ Z) (h3 : m₃ ∈ Z)
    (hf : Full A x u Z) {τ : M} (ht : τ + τ ∈ J 12) {N : ℕ} (H : Tor A J Z φ u v τ N) :
    Tor A J Z φ x u τ (N + 36) := by
  have k1 := gap_cut F hφ hx hv h1 h3 T.x13 T.v13
  have k2 := gap_cut F hφ hx hu h2 h3 T.x23 T.u23
  have hn : ¬Same A u v m₁ m₃ := by
    have a : A m₁ u = A m₃ u := by
      have h1 := T.u12
      have h2 := T.u23
      rcases hs m₁ u with p|p <;> rcases hs m₂ u with q|q <;> rcases hs m₃ u with w|w <;>
        simp_all
    exact fun h => T.v13 (h.mp a)
  have k3 := (H m₁ h1 m₃ h3).2 hn
  refine (tor_of_pair F hs hφ hx hu hf ht h1 h2 T.x12 T.u12 (N := N+16) ?_).mono F (by omega)
  exact F.minus (F.minus k1 k2 rfl le_rfl) (F.add k3 ht) (by abel) (by omega)

/-- Compose gaps through an intermediate column. -/
theorem Tor.comp {x u a : Fin c} {τ : M} (ht : τ + τ ∈ J 12) {N N' : ℕ}
    (H : Tor A J Z φ x u τ N) (H' : Tor A J Z φ u a τ N') :
    Tor A J Z φ x a τ (N + N' + 12) := by
  intro i hi l hl
  have par : Same A x a i l ↔ (Same A x u i l ↔ Same A u a i l) := by unfold Same; tauto
  obtain ⟨p1,p2⟩ := H i hi l hl
  obtain ⟨q1,q2⟩ := H' i hi l hl
  rw [par]
  by_cases h : Same A x u i l <;> by_cases h' : Same A u a i l
  · exact ⟨fun _ => F.plus (p1 h) (q1 h') (by abel) (by omega),fun k => absurd (iff_of_true h h') k⟩
  · exact ⟨fun k => absurd (k.mp h) h',
      fun _ => F.plus (p1 h) (q2 h') (by abel) (by omega)⟩
  · exact ⟨fun k => absurd (k.mpr h') h,
      fun _ => F.plus (p2 h) (q1 h') (by abel) (by omega)⟩
  · exact ⟨fun _ => F.plus (F.add (p2 h) (q2 h')) ht (by abel) (by omega),
      fun k => absurd (iff_of_false h h') k⟩

end potentials

/-- Integral local lemma. Modulo 200 squares every edge is the difference
of its endpoint classes at the reference column a, plus τ when a does not
cut it. Twice τ is a sum of 12 squares. -/
theorem Local.edges (L : Local A J e Z S) (hA : Balanced A) {γ : ℝ} (hγ : 0 ≤ γ)
    {a b f : Fin c} (ha : S a) (hb : S b) (hf : S f) (rob : robust A γ a b f)
    (roots : ∀ u, S u → (∃ i ∈ Z, A i u = 1) ∧ ∃ i ∈ Z, A i u = -1)
    (c₀ : Covers A γ Z a b f)
    (cov : ∀ x, S x → Covers A γ Z x a b ∧ Covers A γ Z x b f ∧ Covers A γ Z x f a) :
    ∃ (ψ : Fin r → M) (τ : M), τ + τ ∈ J 12 ∧ ∀ x, S x → ∀ i ∈ Z, ∀ j ∈ Z, A i x ≠ A j x →
      e i j - (ψ i - ψ j) - (if A i a = A j a then τ else 0) ∈ J 200 := by
  have F := L.filt
  have hs := hA.signs
  obtain ⟨⟨i₀,_⟩,_⟩ := roots a ha
  haveI : Nonempty (Fin r) := ⟨i₀⟩
  choose! p hp using fun u hu => (roots u hu).1
  choose! q hq using fun u hu => (roots u hu).2
  let φ := pathTo A e p q
  have hφ (u) (hu : S u) (i) (hi : i ∈ Z) (j) (hj : j ∈ Z) (h : A i u ≠ A j u) :
      e i j - (φ u i - φ u j) ∈ J 1 := L.pot hs hu (hp u hu) (hq u hu) hi hj h
  obtain ⟨e₁,h1,e₂,h2,e₃,h3,e₄,h4,Q⟩ := exists_quad hA hγ rob c₀
  obtain ⟨ht,t1,t2,t3⟩ := quad_tor F hs hφ ha hb hf Q h1 h2 h3 h4
  set τ := (φ a e₁ - φ b e₁) - (φ a e₂ - φ b e₂)
  refine ⟨φ a,τ,ht,fun x hx i hi j hj h => ?_⟩
  have key : Tor A J Z φ x a τ 199 := by
    have main (u v : Fin c) (su : S u) (sv : S v)
        (hu : Sep A γ x u) (hv : Sep A γ x v) (huv : Sep A γ u v) (hc : Covers A γ Z x u v)
        (H : Tor A J Z φ u v τ 40) : Tor A J Z φ x u τ 76 := by
      obtain ⟨m₁,g1,m₂,g2,m₃,g3,t⟩ := Sep.tri hA hγ hu hv huv hc
      exact tri_tor F hs hφ hx su sv t g1 g2 g3 (hu.full hA hc) ht H
    obtain ⟨g1,g2,g3⟩ := cov x hx
    obtain ⟨y,hy,s1,s2,s3⟩ := robust_sep hs hγ rob x
    rcases hy with rfl|rfl|rfl
    · exact (main a b ha hb s1 s2 s3 g1 (t1.mono F (by norm_num))).mono F (by norm_num)
    · exact ((main b f hb hf s1 s2 s3 g2 (t2.mono F (by norm_num))).comp F hs hφ ht
        (t1.symm F ht)).mono F (by norm_num)
    · exact ((main f a hf ha s1 s2 s3 g3 t3).comp F hs hφ ht t3).mono F (by norm_num)
  have k1 := hφ x hx i hi j hj h
  obtain ⟨g1,g2⟩ := key i hi j hj
  split
  · rename_i h'
    have : ¬Same A x a i j := fun k => h (k.mpr h')
    exact F.plus k1 (g2 this) (by abel) (by norm_num)
  · rename_i h'
    have : Same A x a i j := iff_of_false h h'
    exact F.plus k1 (g1 this) (by abel) (by norm_num)

end BrualdiShen.Crossing
