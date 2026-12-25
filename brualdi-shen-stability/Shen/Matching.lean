module

public import Shen.Board
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.Ring.Int

@[expose] public section

namespace BrualdiShen
open Finset

variable {m n : ℕ} {A : Board m n}

def transpose (A : Board m n) : Board n m := fun x i => A i x

theorem Balanced.transpose (h : Balanced A) : Balanced (BrualdiShen.transpose A) :=
  ⟨fun x i => h.signs i x, h.cols, h.rows⟩

theorem Tiles.transpose (h : Tiles A) : Tiles (BrualdiShen.transpose A) := by
  obtain ⟨T, ht, hu⟩ := h
  refine ⟨fun x y i j => T i j x y, ?_, ?_⟩
  · intro x y i j hij
    obtain ⟨a,b,c,d,e,f,g,k⟩ := ht i j x y hij
    exact ⟨b,a,c,e,d,f,k,g⟩
  · intro x i
    obtain ⟨⟨j,y⟩, h, uniq⟩ := hu i x
    exact ⟨(y,j), h, fun ⟨z,k⟩ hz => congrArg Prod.swap (uniq (k,z) hz)⟩

theorem IsSign.ne_neg {a : ℤ} (h : IsSign a) : a ≠ -a := by
  rcases h with h | h <;> omega

/-- Pair opposite occurrences of a signed coordinate, fixing its zeros. -/
theorem pairOpposite (f : Fin n → ℤ) (hf : ∀ x, f x = 0 ∨ IsSign (f x))
    (hz : ∑ x, f x = 0) :
    ∃ q : Fin n → Fin n, Function.Involutive q ∧ ∀ x, f (q x) = -f x := by
  let P := univ.filter fun x => f x = 1
  let N := univ.filter fun x => f x = -1
  have hp (x) : x ∈ P ↔ f x = 1 := by simp [P]
  have hn (x) : x ∈ N ↔ f x = -1 := by simp [N]
  have he : (∑ _x ∈ P, (1 : ℤ)) - (∑ _x ∈ N, (1 : ℤ)) = 0 := by
    unfold P N
    rw [sum_filter, sum_filter, ← sum_sub_distrib]
    refine Eq.trans ?_ hz
    apply sum_congr rfl
    intro x _
    rcases hf x with h | h | h <;> simp [h]
  simp only [sum_const, nsmul_eq_mul, mul_one, sub_eq_zero, Int.natCast_inj] at he
  let e : P ≃ N := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, he])
  let q := fun x => if h : x ∈ P then (e ⟨x,h⟩).val
    else if h : x ∈ N then (e.symm ⟨x,h⟩).val else x
  have qp (x : P) : q x = (e x).val := by simp [q, x.property]
  have qn (x : N) : q x = (e.symm x).val := by
    have hx := (hn x).mp x.property
    have h : x.val ∉ P := by rw [hp]; omega
    simp [q, h, x.property]
  suffices ∀ x, q (q x) = x ∧ f (q x) = -f x from
    ⟨q, fun x => (this x).1, fun x => (this x).2⟩
  intro x
  by_cases a : x ∈ P
  · rw [qp ⟨x,a⟩, qn, e.symm_apply_apply, (hn _).mp (e ⟨x,a⟩).property, (hp _).mp a]
    simp
  by_cases b : x ∈ N
  · rw [qn ⟨x,b⟩, qp, e.apply_symm_apply, (hp _).mp (e.symm ⟨x,b⟩).property, (hn _).mp b]
    simp
  have z : f x = 0 := (hf x).resolve_right fun h =>
    h.elim (fun t => a ((hp x).mpr t)) (fun t => b ((hn x).mpr t))
  simp [show q x = x by simp [q, a, b], z]

structure Matching (A : Board m n) where
  mate : Fin n → Fin m → Fin m
  inv : ∀ x, Function.Involutive (mate x)
  flip : ∀ x i, A (mate x i) x = -A i x

theorem Balanced.matching (h : Balanced A) : Nonempty (Matching A) := by
  choose p hp hflip using fun x =>
    pairOpposite (fun i => A i x) (fun i => Or.inr (h.signs i x)) (h.cols x)
  exact ⟨⟨p,hp,hflip⟩⟩

end BrualdiShen
