module
public import Shen.Long.Correction.Internal
public import Shen.Capacity
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
namespace BrualdiShen.Correction
open Finset
variable {m n : ℕ} {A : Board m n}

def sign (c : Bool) : ℤ := if c then 1 else -1

def tails (C : Fin m → Bool) (P : Matching A) (x : Fin n) (c : Bool) :=
  univ.filter fun i => A i x = 1 ∧ C i = c ∧ C (P.mate x i) = c

variable (C : Fin m → Bool) (P : Matching A)

theorem equal_tails (hA : Balanced A) (hC : ∑ i, sign (C i) = 0) (x : Fin n) :
    (tails C P x true).card = (tails C P x false).card := by
  let cost := fun i => (if A i x = 1 ∧ C i = true ∧ C (P.mate x i) = true then (1 : ℤ) else 0) -
    (if A i x = 1 ∧ C i = false ∧ C (P.mate x i) = false then 1 else 0)
  have he (i) : 2 * (cost i + cost (P.mate x i)) = sign (C i) + sign (C (P.mate x i)) := by
    rcases hA.signs i x with h|h <;> cases a : C i <;> cases b : C (P.mate x i) <;>
      simp [cost,P.inv x i,P.flip,h,a,b,sign]
  have perm (f : Fin m → ℤ) : ∑ i, f (P.mate x i) = ∑ i, f i :=
    Equiv.sum_comp ((P.inv x).toPerm _) f
  have hz := sum_congr (s₁ := univ) rfl (fun i _ => he i)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,perm cost,perm (fun i => sign (C i)),hC] at hz
  have z : ∑ i, cost i = 0 := by omega
  unfold cost at z
  rw [sum_sub_distrib, ← sum_filter, ← sum_filter] at z
  simpa [tails,sub_eq_zero] using z

abbrev Index := Σ x, ↥(tails C P x true)
abbrev Partners := ∀ x, ↥(tails C P x true) ≃ ↥(tails C P x false)

variable (p : Partners C P)

def occurrence (hA : Balanced A) (u : Index C P) : Move m n :=
  let i := u.2.val
  let j := (p u.1 u.2).val
  let neq (a : Fin m) : a ≠ P.mate u.1 a := fun e =>
    (hA.signs a u.1).ne_neg (by have h := P.flip u.1 a; rwa [← e] at h)
  ⟨⟨u.1,i,P.mate u.1 i,j,P.mate u.1 j⟩,neq i,neq j⟩

theorem occ_inj (hA : Balanced A) : Function.Injective (occurrence C P p hA) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  have eq : x = y := congrArg (fun e => e.val.x) h
  subst y
  have e : i.val = j.val := congrArg (fun e => e.val.a) h
  rw [Subtype.ext e]

theorem one_column (x : Fin n) (i j : Fin m) (he : C i = C j) (hA : Balanced A) :
    ∑ y ∈ (tails C P x true).attach, old (occurrence C P p hA ⟨x,y⟩).val i j =
      arc P i j x := by
  let f := fun a => Graph.hit (a,P.mate x a) (i,j)
  change (∑ y ∈ (tails C P x true).attach, (f y.val + f (p x y).val)) = _
  rw [sum_add_distrib, sum_attach]
  have h : ∑ y ∈ (tails C P x true).attach, f (p x y).val =
      ∑ y ∈ (tails C P x false).attach, f y.val :=
    Equiv.sum_comp (p x) (fun y => f y.val)
  rw [h,sum_attach]
  have aux (c : Bool) : ∑ y ∈ tails C P x c, f y = if C i = c then arc P i j x else 0 := by
    unfold tails
    rw [sum_filter, sum_eq_single i]
    · by_cases hj : P.mate x i = j
      · simp [f, Graph.hit, arc, hj,he]; split_ifs <;> simp_all
      · simp [f, Graph.hit, arc, hj]
    · intro y _ hy; simp [f,Graph.hit,hy]
    · simp
  rw [aux,aux]
  cases C i <;> simp

theorem pairing (hA : Balanced A) (hC : ∑ i, sign (C i) = 0) :
    ∃ s, Pairing C P s := by
  let q : Partners C P := fun x => Fintype.equivOfCardEq (by
    rw [Fintype.card_coe,Fintype.card_coe,equal_tails C P hA hC])
  let I : Finset (Index C P) := univ.sigma (fun x => (tails C P x true).attach)
  let occ := occurrence C P q hA
  refine ⟨I.image occ, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨⟨x,i⟩,_,rfl⟩ := mem_image.mp he
    have hi := (mem_filter.mp i.property).2
    have hj := (mem_filter.mp (q x i).property).2
    refine ⟨rfl,rfl,hi.1,hj.1,?_⟩
    change i.val ≠ (q x i).val
    intro eq
    have := (hi.2.1.symm.trans (congrArg C eq)).trans hj.2.1
    contradiction
  · intro e he
    obtain ⟨⟨x,i⟩,_,rfl⟩ := mem_image.mp he
    have hi := (mem_filter.mp i.property).2
    have hj := (mem_filter.mp (q x i).property).2
    exact ⟨hi.2.1.trans hi.2.2.symm,hj.2.1.trans hj.2.2.symm,
      by change C i.val ≠ C (q x i).val; rw [hi.2.1,hj.2.1]; decide⟩
  · intro e he f hf h x i hu hv
    obtain ⟨⟨y,a⟩,_,rfl⟩ := mem_image.mp he
    obtain ⟨⟨z,b⟩,_,rfl⟩ := mem_image.mp hf
    change y = x ∧ (a.val = i ∨ (q y a).val = i) at hu
    change z = x ∧ (b.val = i ∨ (q z b).val = i) at hv
    obtain ⟨rfl,ha⟩ := hu
    obtain ⟨rfl,hb⟩ := hv
    have ta (u : ↥(tails C P z true)) := (mem_filter.mp u.property).2.2.1
    have tb (u : ↥(tails C P z true)) := (mem_filter.mp (q z u).property).2.2.1
    apply h
    have eq : a = b := by
      rcases ha with rfl | rfl <;> rcases hb with k | k
      · exact Subtype.ext k.symm
      · have := ((tb b).symm.trans (congrArg C k)).trans (ta a); contradiction
      · have := ((ta b).symm.trans (congrArg C k)).trans (tb a); contradiction
      · exact (q z).injective (Subtype.ext k.symm)
    rw [eq]
  · intro i j _ he
    rw [sum_image (occ_inj C P q hA).injOn]
    unfold I
    rw [sum_sigma]
    exact sum_congr rfl (fun x _ => one_column C P q x i j he hA)

theorem correct_internal (hA : Balanced A) (hC : ∑ i, sign (C i) = 0) :
    ∃ Q : Matching A,
      (∀ x i, A i x = 1 → C i ≠ C (P.mate x i) → Q.mate x i = P.mate x i) ∧
      (∀ i j, C i = C j → Q.skew i j = 0) ∧
      (∀ i j, C i ≠ C j → Q.skew i j - P.skew i j ≤
        (partners C i).card * internalNorm C P) := by
  obtain ⟨_,hs⟩ := pairing C P hA hC
  exact hs.correct hA

theorem partners_card {k : ℕ} (C : Fin (2*k) → Bool) (hC : ∑ i, sign (C i) = 0)
    (i : Fin (2*k)) : (partners C i).card = k - 1 := by
  let S := univ.filter fun j => C i = C j
  have eq : partners C i = S.erase i := by
    ext j
    simp [partners,S,ne_comm]
  rw [eq,card_erase_of_mem (show i ∈ S by simp [S])]
  suffices S.card = k by rw [this]
  have he (j) : 2 * (if C i = C j then (1 : ℤ) else 0) = 1 + sign (C i) * sign (C j) := by
    cases C i <;> cases C j <;> simp [sign]
  have hz := sum_congr (s₁ := univ) rfl (fun j _ => he j)
  rw [← mul_sum, ← sum_filter, sum_add_distrib, ← mul_sum, hC] at hz
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin, mul_zero,
    add_zero] at hz
  unfold S
  omega

open BrualdiShen.Long in
theorem corrected_budget {k : ℕ} {B : Board (2*k) n} (C : Fin (2*k) → Bool)
    (P : Matching B) (hB : Balanced B) (hk : 2 ≤ k) (hC : ∑ i, sign (C i) = 0)
    (hz : internalNorm C P ≤ ↑(4 * internalDim k))
    (hc : ∀ i j, C i ≠ C j → P.skew i j ≤ ↑((2*k)^2 : ℕ)) :
    ∃ Q : Matching B,
      (∀ x i, C i ≠ C (P.mate x i) → Q.mate x i = P.mate x i) ∧
      (∀ i j, C i = C j → Q.skew i j = 0) ∧
      (∀ i j, C i ≠ C j → (Q.skew i j).natAbs ≤ reserve k - (2*k)^2) := by
  obtain ⟨Q,hq,hzq,hd⟩ := correct_internal C P hB hC
  refine ⟨Q,?_,hzq,?_⟩
  · intro x i he
    rcases hB.signs i x with hp|hp
    · exact hq x i hp he
    apply (Q.reverse x i _).mpr
    rw [hq x _ (by rw [P.flip,hp]; decide) (by rw [P.inv]; exact Ne.symm he),P.inv]
  have budget : 2 * (2*k)^2 + (k-1) * (4 * internalDim k) = reserve k := by
    rw [← reserve_budget hk, show 2*k-2 = (k-1)*2 by omega,
      Nat.mul_assoc (k-1), ← Nat.mul_assoc 2 2]
  have bound (i j) (hij : C i ≠ C j) : Q.skew i j ≤ ↑(reserve k) - ↑((2*k)^2 : ℕ) := by
    have le := hd i j hij
    rw [partners_card C hC i] at le
    have h := le.trans (mul_le_mul_of_nonneg_left hz (Int.natCast_nonneg _))
    rw [← Int.natCast_mul] at h
    have := hc i j hij
    omega
  intro i j hij
  have h₁ := bound i j hij
  have h₂ := bound j i (Ne.symm hij)
  rw [Q.skew_antisymm] at h₂
  omega

end BrualdiShen.Correction
