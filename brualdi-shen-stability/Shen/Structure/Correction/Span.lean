module

public import Shen.Structure.Correction.Torsion
public import Shen.Structure.Circulation.Cone
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace BrualdiShen.Crossing
open Finset Staircase
open scoped Classical
variable {r c : ℕ} {A : Board r c}

abbrev Chain (r : ℕ) := Fin r → Fin r → ℤ

/-- Directed edge i → j as an antisymmetric chain. -/
abbrev arc {r : ℕ} (i j : Fin r) : Chain r := Circulation.edge i j

theorem arc_rev {r : ℕ} (i j : Fin r) : arc j i = -arc i j := by
  funext a b
  simp [arc,Circulation.edge]

theorem arc_self {r : ℕ} (i : Fin r) : arc i i = 0 := by
  funext a b
  simp [arc,Circulation.edge]

/-- Rows i,i' of one sign and j,j' of the other. -/
abbrev Corner (r : ℕ) := Fin r × Fin r × Fin r × Fin r

def corners {r : ℕ} (q : Corner r) : Chain r :=
  arc q.1 q.2.2.1 + arc q.2.2.1 q.2.1 + arc q.2.1 q.2.2.2 + arc q.2.2.2 q.1

def Touch {r : ℕ} (v : Fin r) (q : Corner r) : Prop :=
  v = q.1 ∨ v = q.2.1 ∨ v = q.2.2.1 ∨ v = q.2.2.2

/-- F is a sum of listed admissible squares, at most m v of them at row v. -/
def Span (G : Corner r → Prop) (F : Chain r) (m : Fin r → ℕ) : Prop :=
  ∃ Λ : List (Corner r), (∀ q ∈ Λ, G q) ∧ (Λ.map corners).sum = F ∧
    ∀ v, Λ.countP (fun q => Touch v q) ≤ m v

variable {G : Corner r → Prop}

namespace Span

theorem zero (m : Fin r → ℕ) : Span G 0 m := ⟨[],by simp,by simp,by simp⟩

theorem add {F F' : Chain r} {m m' : Fin r → ℕ} (h : Span G F m) (h' : Span G F' m') :
    Span G (F+F') fun v => m v + m' v := by
  obtain ⟨Λ,a,b,d⟩ := h
  obtain ⟨Λ',a',b',d'⟩ := h'
  refine ⟨Λ ++ Λ',?_,by simp [b,b'],fun v => ?_⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact a q hq
    · exact a' q hq
  · rw [List.countP_append]
    exact Nat.add_le_add (d v) (d' v)

theorem mono {F : Chain r} {m m' : Fin r → ℕ} (h : Span G F m) (hm : ∀ v, m v ≤ m' v) :
    Span G F m' := by
  obtain ⟨Λ,a,b,d⟩ := h
  exact ⟨Λ,a,b,fun v => (d v).trans (hm v)⟩

theorem sum {ι : Type*} (s : Finset ι) (F : ι → Chain r) (m : ι → Fin r → ℕ)
    (h : ∀ i ∈ s, Span G (F i) (m i)) : Span G (∑ i ∈ s, F i) fun v => ∑ i ∈ s, m i v := by
  induction s using Finset.induction_on with
  | empty => exact zero _
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact ((h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))).mono
      fun v => le_of_eq (sum_insert (f := fun i => m i v) hi).symm

theorem nsmul {F : Chain r} {m : Fin r → ℕ} (h : Span G F m) (a : ℕ) :
    Span G (a • F) fun v => a * m v := by
  induction a with
  | zero => rw [zero_smul]; exact zero _
  | succ a ih =>
    rw [succ_nsmul]
    exact (ih.add h).mono fun v => le_of_eq (Nat.succ_mul _ _).symm

theorem list {ι : Type*} (L : List ι) (F : ι → Chain r) (m : ι → Fin r → ℕ)
    (h : ∀ i ∈ L, Span G (F i) (m i)) :
    Span G (L.map F).sum fun v => (L.map fun i => m i v).sum := by
  induction L with
  | nil => exact zero _
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

end Span

/-- Reversing the last two corners reverses the square. -/
def flip (q : Corner r) : Corner r := (q.1,q.2.1,q.2.2.2,q.2.2.1)

theorem corners_flip (q : Corner r) : corners (flip q) = -corners q := by
  unfold corners flip
  dsimp only
  rw [arc_rev q.2.2.2 q.1,arc_rev q.2.1 q.2.2.2,arc_rev q.2.2.1 q.2.1,arc_rev q.1 q.2.2.1]
  abel

theorem Span.neg (hG : ∀ q, G q → G (flip q)) {F : Chain r} {m : Fin r → ℕ}
    (h : Span G F m) : Span G (-F) m := by
  obtain ⟨Λ,a,b,d⟩ := h
  refine ⟨Λ.map flip,?_,?_,?_⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact hG p (a p hp)
  · rw [← b]
    clear a b d
    induction Λ with
    | nil => simp
    | cons q Λ ih =>
      simp only [List.map_cons,List.sum_cons,ih,corners_flip]
      abel
  · intro v
    rw [List.countP_map]
    refine le_trans (le_of_eq ?_) (d v)
    congr 1
    funext q
    refine decide_eq_decide.mpr ?_
    simp only [Touch,flip]
    tauto

/-- Chains filled by at most n admissible squares inside Z. -/
def inside (G : Corner r → Prop) (Z : Finset (Fin r)) (n : ℕ) : Set (Chain r) :=
  {F | Span G F fun v => if v ∈ Z then n else 0}

theorem inside_filtration (hG : ∀ q, G q → G (flip q)) (Z : Finset (Fin r)) :
    Filtration (inside G Z) where
  zero := Span.zero _
  add h h' := (Span.add h h').mono fun v => by
    split <;> simp
  neg h := Span.neg hG h
  mono hn _ h := Span.mono h fun v => by
    split
    · exact hn
    · exact le_rfl

theorem inside_corner {Z : Finset (Fin r)} {q : Corner r} (h : G q) (a : q.1 ∈ Z)
    (b : q.2.1 ∈ Z) (d : q.2.2.1 ∈ Z) (e : q.2.2.2 ∈ Z) : corners q ∈ inside G Z 1 := by
  refine ⟨[q],by simpa using h,by simp,fun v => ?_⟩
  by_cases hv : v ∈ Z
  · simp only [hv,↓reduceIte]
    exact List.countP_le_length
  · have : ¬Touch v q := by
      rintro (rfl|rfl|rfl|rfl) <;> contradiction
    simp [this]

/-- Every monochromatic rectangle in Y cut by the column x is admissible. -/
def GoodCol (A : Board r c) (G : Corner r → Prop) (N : Fin r → Fin r → Prop)
    (Y : Finset (Fin r)) (x : Fin c) : Prop :=
  ∀ i ∈ Y, ∀ i' ∈ Y, ∀ j ∈ Y, ∀ j' ∈ Y, i ≠ i' → j ≠ j' → N i j → N i' j → N i' j' → N i j' →
    A i x = 1 → A i' x = 1 → A j x = -1 → A j' x = -1 → G (i,i',j,j')

variable {N : Fin r → Fin r → Prop} {Y Z : Finset (Fin r)}

theorem GoodCol.corner (hs : ∀ i x, IsSign (A i x)) (hN : ∀ i j, N i j → N j i)
    (hG : ∀ q, G q → G (flip q)) {x : Fin c} (h : GoodCol A G N Y x) (hZ : Z ⊆ Y)
    {i i' j j' : Fin r} (hi : i ∈ Z) (hi' : i' ∈ Z) (hj : j ∈ Z) (hj' : j' ∈ Z)
    (n1 : N i j) (n2 : N i' j) (n3 : N i' j') (n4 : N i j')
    (a : A i x = A i' x) (b : A j x = A j' x) (d : A i x ≠ A j x) :
    arc i j + arc j i' + arc i' j' + arc j' i ∈ inside G Z 1 := by
  have F := inside_filtration hG Z
  by_cases e1 : i = i'
  · subst e1
    have : arc i j + arc j i + arc i j' + arc j' i = 0 := by
      rw [arc_rev i j,arc_rev i j']; abel
    rw [this]; exact F.zero_mem 1
  by_cases e2 : j = j'
  · subst e2
    have : arc i j + arc j i' + arc i' j + arc j i = 0 := by
      rw [arc_rev i j,arc_rev i' j]; abel
    rw [this]; exact F.zero_mem 1
  rcases hs i x with p|p
  · have q : A j x = -1 := (hs j x).resolve_left fun q => d (p.trans q.symm)
    exact inside_corner (q := (i,i',j,j')) (h i (hZ hi) i' (hZ hi') j (hZ hj) j' (hZ hj') e1 e2
      n1 n2 n3 n4 p (a ▸ p) q (b ▸ q)) hi hi' hj hj'
  · have q : A j x = 1 := (hs j x).resolve_right fun q => d (p.trans q.symm)
    have := inside_corner (q := (j,j',i',i)) (Z := Z) (h j (hZ hj) j' (hZ hj') i' (hZ hi') i (hZ hi)
      e2 (Ne.symm e1) (hN _ _ n2) (hN _ _ n3) (hN _ _ n4) (hN _ _ n1) q (b ▸ q) (a ▸ p) p)
      hj hj' hi' hi
    convert this using 1
    unfold corners
    dsimp only
    abel

/-- A closed even list of edges, each cut by an admissible column, in one
clique of rows is a bounded sum of admissible squares. -/
theorem clique_loop (hA : Balanced A) (hN : ∀ i j, N i j → N j i)
    (hG : ∀ q, G q → G (flip q)) (hZ : Z ⊆ Y) (hc : ∀ i ∈ Z, ∀ j ∈ Z, N i j)
    {γ : ℝ} (hγ : 0 ≤ γ) {a b f : Fin c} (ha : GoodCol A G N Y a) (hb : GoodCol A G N Y b)
    (hf : GoodCol A G N Y f) (rob : robust A γ a b f)
    (roots : ∀ u, (∃ i ∈ Z, A i u = 1) ∧ ∃ i ∈ Z, A i u = -1)
    (cov : ∀ x y z, Covers A γ Z x y z)
    (E : List (Fin r × Fin r)) (hE : ∀ p ∈ E, p.1 ∈ Z ∧ p.2 ∈ Z ∧
      ∃ x, GoodCol A G N Y x ∧ A p.1 x ≠ A p.2 x)
    (hz : ∀ v, (E.map fun p => (if p.1 = v then (1:ℤ) else 0) - if p.2 = v then 1 else 0).sum = 0)
    (even : Even E.length) :
    (E.map fun p => arc p.1 p.2).sum ∈ inside G Z (206 * E.length) := by
  have F := inside_filtration hG Z
  have hs := hA.signs
  have L : Local A (inside G Z) arc Z (GoodCol A G N Y) := by
    refine ⟨F,arc_rev,?_⟩
    intro u hu i hi i' hi' j hj j' hj' p q w
    exact hu.corner hs hN hG hZ hi hi' hj hj' (hc _ hi _ hj) (hc _ hi' _ hj)
      (hc _ hi' _ hj') (hc _ hi _ hj') p q w
  obtain ⟨ψ,τ,ht,H⟩ := L.edges hA hγ ha hb hf rob (fun u _ => roots u) (cov _ _ _)
    fun x _ => ⟨cov _ _ _,cov _ _ _,cov _ _ _⟩
  have close (M : Type) [AddCommGroup M] (ψ : Fin r → M) :
      (E.map fun p => ψ p.1 - ψ p.2).sum = 0 := by
    have : (E.map fun p => ψ p.1 - ψ p.2).sum =
        ∑ v, (E.map fun p => (if p.1 = v then (1:ℤ) else 0) - if p.2 = v then 1 else 0).sum • ψ v := by
      clear hE hz even
      induction E with
      | nil => simp
      | cons p E ih =>
        simp only [List.map_cons,List.sum_cons,ih,add_smul,sum_add_distrib,sub_smul,
          sum_sub_distrib,ite_smul,one_smul,zero_smul,sum_ite_eq,mem_univ,↓reduceIte]
    rw [this]
    simp [hz]
  have acc (E : List (Fin r × Fin r)) (hE : ∀ p ∈ E, p.1 ∈ Z ∧ p.2 ∈ Z ∧
      ∃ x, GoodCol A G N Y x ∧ A p.1 x ≠ A p.2 x) :
      ∃ n t : ℕ, ∃ w : ℤ, n + t = E.length ∧
        (E.map fun p => A p.1 a - A p.2 a).sum = 2 * w ∧ (w - t) % 2 = 0 ∧
        (E.map fun p => arc p.1 p.2).sum - (E.map fun p => ψ p.1 - ψ p.2).sum - n • τ ∈
          inside G Z (200 * E.length) := by
    induction E with
    | nil => exact ⟨0,0,0,rfl,by simp,by simp,by simpa using F.zero⟩
    | cons p E ih =>
      obtain ⟨n,t,w,e1,e2,e3,e4⟩ := ih fun q hq => hE q (List.mem_cons_of_mem _ hq)
      obtain ⟨h1,h2,x,hx,hc⟩ := hE p List.mem_cons_self
      have h := H x hx _ h1 _ h2 hc
      by_cases eq : A p.1 a = A p.2 a
      · rw [ite_eq_left eq] at h
        refine ⟨n+1,t,w,by simp; omega,by simp [eq,e2],e3,?_⟩
        refine F.plus h e4 ?_ (by simp; omega)
        simp only [List.map_cons,List.sum_cons,succ_nsmul]
        abel
      · rw [ite_eq_right eq,sub_zero] at h
        have sgn : ∃ z : ℤ, A p.1 a - A p.2 a = 2 * z ∧ (z = 1 ∨ z = -1) := by
          rcases hs p.1 a with k|k <;> rcases hs p.2 a with l|l
          · exact absurd (k.trans l.symm) eq
          · exact ⟨1,by rw [k,l]; norm_num,.inl rfl⟩
          · exact ⟨-1,by rw [k,l]; norm_num,.inr rfl⟩
          · exact absurd (k.trans l.symm) eq
        obtain ⟨z,hz,hz'⟩ := sgn
        refine ⟨n,t+1,w+z,by simp; omega,?_,?_,?_⟩
        · simp only [List.map_cons,List.sum_cons,e2,hz]; ring
        · push_cast; omega
        · refine F.plus h e4 ?_ (by simp; omega)
          simp only [List.map_cons,List.sum_cons]
          abel
  obtain ⟨n,t,w,e1,e2,e3,e4⟩ := acc E hE
  rw [close _ ψ,sub_zero] at e4
  have w0 : w = 0 := by
    have := close ℤ fun v => A v a
    rw [e2] at this
    omega
  have en : Even n := by
    obtain ⟨m,hm⟩ := even
    exact ⟨n/2,by omega⟩
  obtain ⟨m,hm⟩ := en
  have h2 : n • τ ∈ inside G Z (m * 12) := by
    rw [hm,add_nsmul,← nsmul_add]
    exact F.nsmul ht m
  exact F.plus e4 h2 (by abel) (by omega)

end BrualdiShen.Crossing
