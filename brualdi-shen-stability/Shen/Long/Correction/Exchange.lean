module

public import Shen.Long.Correction.Trail
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace BrualdiShen.Correction
open Finset

variable {m n : ℕ} {A : Board m n}

/-- A labelled occurrence of the arcs a → b and c → d. -/
structure Exchange (m n : ℕ) where
  x : Fin n
  a : Fin m
  b : Fin m
  c : Fin m
  d : Fin m
  deriving DecidableEq

def arc (P : Matching A) (i j : Fin m) (x : Fin n) : ℤ :=
  if A i x = 1 ∧ P.mate x i = j then 1 else 0

def count (P : Matching A) (i j : Fin m) : ℤ := ∑ x, arc P i j x

theorem skew_count (h : Balanced A) (P : Matching A) (i j : Fin m) :
    P.skew i j = count P i j - count P j i := by
  rw [count,count,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  unfold Matching.weight arc
  simp only [← P.reverse x i j]
  by_cases e : P.mate x i = j
  · subst j
    rcases h.signs i x with k | k <;> simp [P.flip, k]
  · simp [e]

namespace Exchange
variable (e : Exchange m n)

structure Valid (P : Matching A) : Prop where
  ab : P.mate e.x e.a = e.b
  cd : P.mate e.x e.c = e.d
  pa : A e.a e.x = 1
  pc : A e.c e.x = 1
  ac : e.a ≠ e.c

def Uses (x : Fin n) (i : Fin m) : Prop := e.x = x ∧ (e.a = i ∨ e.c = i)

def Apart (f : Exchange m n) : Prop := ∀ x i, e.Uses x i → ¬f.Uses x i

def delta (i j : Fin m) : ℤ :=
  Graph.hit (e.a,e.d) (i,j) + Graph.hit (e.c,e.b) (i,j) -
  (Graph.hit (e.a,e.b) (i,j) + Graph.hit (e.c,e.d) (i,j))

theorem switch (P : Matching A) (h : e.Valid P) :
    ∃ Q : Matching A,
      (∀ x i, A i x = 1 → ¬e.Uses x i → Q.mate x i = P.mate x i) ∧
      (∀ i j, count Q i j = count P i j + e.delta i j) := by
  have hb : A e.b e.x = -1 := by rw [← h.ab, P.flip, h.pa]
  have hd : A e.d e.x = -1 := by rw [← h.cd, P.flip, h.pc]
  have ha := h.pa
  have hc := h.pc
  have ac := h.ac
  have ab : e.a ≠ e.b := fun eq => by rw [eq] at ha; omega
  have ad : e.a ≠ e.d := fun eq => by rw [eq] at ha; omega
  have cb : e.c ≠ e.b := fun eq => by rw [eq] at hc; omega
  have cd : e.c ≠ e.d := fun eq => by rw [eq] at hc; omega
  have bd : e.b ≠ e.d := fun eq => ac ((P.inv e.x).injective
    (h.ab.trans (eq.trans h.cd.symm)))
  let q := fun (x : Fin n) (i : Fin m) =>
    if e.x = x then
      if e.a = i then e.d else if e.c = i then e.b else
      if e.b = i then e.c else if e.d = i then e.a else P.mate x i
    else P.mate x i
  have good (x i) : q x (q x i) = i ∧ A (q x i) x = -A i x := by
    by_cases hx : e.x = x
    · subst x
      have qa : q e.x e.a = e.d := by simp [q]
      have qc : q e.x e.c = e.b := by simp [q,ac]
      have qb : q e.x e.b = e.c := by simp [q,ab,cb]
      have qd : q e.x e.d = e.a := by simp [q,ad,cd,bd]
      by_cases a : e.a = i
      · subst i; simp [qa,qd,ha,hd]
      by_cases c : e.c = i
      · subst i; simp [qc,qb,hc,hb]
      by_cases b : e.b = i
      · subst i; simp [qc,qb,hc,hb]
      by_cases d : e.d = i
      · subst i; simp [qa,qd,ha,hd]
      have na : e.a ≠ P.mate e.x i := fun k => b (h.ab.symm.trans (by rw [k,P.inv]))
      have nc : e.c ≠ P.mate e.x i := fun k => d (h.cd.symm.trans (by rw [k,P.inv]))
      have nb : e.b ≠ P.mate e.x i := fun k => a ((P.inv e.x).injective (h.ab.trans k))
      have nd : e.d ≠ P.mate e.x i := fun k => c ((P.inv e.x).injective (h.cd.trans k))
      simp [q,a,b,c,d,na,nb,nc,nd,P.inv e.x i,P.flip]
    · simp [q,hx,P.inv x i,P.flip]
  let Q : Matching A := ⟨q, fun x i => (good x i).1, fun x i => (good x i).2⟩
  have keep (x i) (hi : A i x = 1) (hn : ¬e.Uses x i) : Q.mate x i = P.mate x i := by
    change q x i = _
    by_cases hx : e.x = x
    · subst x
      have a : e.a ≠ i := fun k => hn ⟨rfl,.inl k⟩
      have c : e.c ≠ i := fun k => hn ⟨rfl,.inr k⟩
      have b : e.b ≠ i := fun k => by rw [← k] at hi; omega
      have d : e.d ≠ i := fun k => by rw [← k] at hi; omega
      simp [q,a,b,c,d]
    · simp [q,hx]
  refine ⟨Q,keep,fun i j => ?_⟩
  rw [← sub_eq_iff_eq_add', count,count,← sum_sub_distrib, sum_eq_single e.x]
  · by_cases a : e.a = i
    · subst i; simp [arc,Q,q,delta,Graph.hit,ha,h.ab,ac.symm]
    by_cases c : e.c = i
    · subst i; simp [arc,Q,q,delta,Graph.hit,hc,h.cd,ac]
    by_cases hi : A i e.x = 1
    · simp [arc,keep e.x i hi (by simp [Uses,a,c]),delta,Graph.hit,a,c]
    · simp [arc,hi,delta,Graph.hit,a,c]
  · intro x _ hx
    by_cases hi : A i x = 1
    · simp [arc,keep x i hi (by simp [Uses,Ne.symm hx])]
    · simp [arc,hi]
  · simp

/-- The same column may be used repeatedly, provided the tails are disjoint. -/
theorem simultaneous (P : Matching A) (s : Finset (Exchange m n))
    (hv : ∀ e ∈ s, e.Valid P) (hd : ∀ e ∈ s, ∀ f ∈ s, e ≠ f → e.Apart f) :
    ∃ Q : Matching A,
      (∀ x i, A i x = 1 → (∀ e ∈ s, ¬e.Uses x i) → Q.mate x i = P.mate x i) ∧
      (∀ i j, count Q i j = count P i j + ∑ e ∈ s, e.delta i j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨P,by simp,by simp⟩
  | @insert e s h ih =>
    have sub := subset_insert e s
    have he := mem_insert_self e s
    obtain ⟨R,hr,cr⟩ := ih (fun f hf => hv f (sub hf))
      (fun f hf g hg => hd f (sub hf) g (sub hg))
    have v := hv e he
    have kept (i) (hi : A i e.x = 1) (hu : e.Uses e.x i) :
        R.mate e.x i = P.mate e.x i := hr _ _ hi (fun f hf =>
      hd e he f (sub hf) (fun eq => h (eq.symm ▸ hf)) _ _ hu)
    have v' : e.Valid R :=
      ⟨(kept _ v.pa ⟨rfl,.inl rfl⟩).trans v.ab, (kept _ v.pc ⟨rfl,.inr rfl⟩).trans v.cd,
        v.pa,v.pc,v.ac⟩
    obtain ⟨Q,hq,cq⟩ := e.switch R v'
    refine ⟨Q, fun x i hi hn => (hq x i hi (hn _ he)).trans
      (hr x i hi (fun f hf => hn _ (sub hf))), fun i j => ?_⟩
    rw [cq,cr,sum_insert h]
    omega

end Exchange
end BrualdiShen.Correction
