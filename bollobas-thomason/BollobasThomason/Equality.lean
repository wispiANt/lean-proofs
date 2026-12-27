module

public import BollobasThomason.Components

@[expose] public section
noncomputable section
open Finset
namespace BollobasThomason
variable {V : Type*} [DecidableEq V] [Fintype V]
open scoped Classical
variable {I : Type*} [Fintype I] {E : I → Finset V} {w : I → ℝ} {k : ℕ}
variable {G : Finset V → Prop} {e B : Finset V}

lemma incidence (hk : 2 ≤ k) (hw : ∀ i, 0 ≤ w i)
    (hu : ∀ i, 0 < w i → (E i).card = k) (hc : (active E w).card = 2*k-1) :
    ∑ x ∈ active E w, degree E w {x} = ∑ _ ∈ active E w, target k E w := by
  unfold degree target
  rw [sum_comm,sum_const,nsmul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  rcases (hw i).eq_or_lt with z|p
  · simp [← z]
  have sub : E i ⊆ active E w := fun x hx => mem_active.mpr ⟨i,p,hx⟩
  simp only [disjoint_singleton_right,ite_not,sum_ite_mem,inter_eq_right.mpr sub,
    sum_const,nsmul_eq_mul,hc,hu i p,share]
  rw [Nat.cast_sub (by omega)]
  push_cast
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (k : ℝ) + k - 1 ≠ 0 := by linarith
  rw [← mul_div_assoc, ← mul_div_assoc, eq_div_iff hp]
  ring

lemma regular (t : Tight G E w k) :
    ∀ x ∈ active E w, ∀ y ∈ active E w, degree E w {x} = degree E w {y} := by
  have a := (sum_eq_sum_iff_of_le (s := active E w) (fun x _ =>
    show degree E w {x} ≤ target k E w from not_lt.mp (mt (t.test _).mpr (t.single x)))).mp
    (incidence t.hk t.hw t.uniform t.card)
  exact fun x hx y hy => (a x hx).trans (a y hy).symm

lemma obstruction (hk : 2 ≤ k) (hw : ∀ i, 0 ≤ w i)
    (hu : ∀ i, 0 < w i → (E i).card = k) (hc : (active E w).card = 2*k-1)
    (hd : ∀ x ∈ active E w, ∀ y ∈ active E w, degree E w {x} = degree E w {y})
    (c : V → Fin k) : ∃ j, degree E w (part c j) ≤ target k E w := by
  have pos : 0 < (active E w).card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp pos
  have all (y : V) (hy : y ∈ active E w) : degree E w {y} = target k E w := by
    have a := incidence hk hw hu hc
    rw [sum_eq_card_nsmul (fun z hz => hd z hz y hy),sum_const,nsmul_eq_mul,nsmul_eq_mul] at a
    exact mul_left_cancel₀ (by positivity : ((active E w).card : ℝ) ≠ 0) a
  obtain ⟨j,hj⟩ := small_part c (active E w) (by omega)
  refine ⟨j,?_⟩
  rw [degree_active hw]
  rcases (active E w ∩ part c j).eq_empty_or_nonempty with h|⟨y,hy⟩
  · rw [h,← all x hx]
    exact degree_mono E hw (empty_subset _)
  have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr hy) (by simpa using hj)
  rw [← eq,all y (mem_inter.mp hy).1]

theorem equalityCases : EqualityCases := by
  intro V I _ _ _ k E w hk he hw pw
  constructor
  · intro opt
    let G (A : Finset V) := target k E w < degree E w A
    have np : ¬Pack G k := by
      rintro ⟨c,h⟩
      obtain ⟨j,hj⟩ := opt.2 c
      exact hj.not_gt (h j)
    have t : Tight G E w k := ⟨hk,he,hw,pw,fun _ => Iff.rfl,np⟩
    exact ⟨t.uniform,t.card,regular t⟩
  · rintro ⟨hu,hc,hd⟩
    exact ⟨weighted k E w hk he hw pw,obstruction hk hw hu hc hd⟩

end BollobasThomason
