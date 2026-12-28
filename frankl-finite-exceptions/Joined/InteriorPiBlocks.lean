module

public import Mathlib.Data.Fin.Tuple.Finset
public import Joined.InteriorBlocks

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace WindowSlices.InteriorBlock

/-- The block relations and score conditions written directly on a finite family of rows. -/
def pi {n : ℕ} {X : Fin n → Type*} [∀ i, Fintype (X i)]
    (B : ∀ i, InteriorBlock (X i)) : InteriorBlock (∀ i, X i) where
  rows := univ
  near x y := ∀ i, (B i).near (x i) (y i)
  score g := ∀ i x, (B i).score (fun a => g (Function.update x i a))

theorem pi_hasEstimate {n : ℕ} {X : Fin n → Type*} [∀ i, Fintype (X i)]
    [∀ i, Nonempty (X i)] (B : ∀ i, InteriorBlock (X i)) (hrows : ∀ i, (B i).rows = univ)
    (hB : ∀ i, (B i).HasEstimate 50 (1/4)) :
    (pi B).HasEstimate (50*(n : ℝ)+1) (tensorExponent n) := by
  classical
  induction n with
  | zero =>
    intro D g _
    let x : ∀ i : Fin 0, X i := fun i => Fin.elim0 i
    have hrow : (pi B).rows = {x} := by
      ext y
      exact ⟨fun _ => mem_singleton.mpr (funext (fun i => Fin.elim0 i)), fun _ => mem_univ _⟩
    have hi : (pi B).inside D x ↔ D x := by
      unfold inside
      rw [hrow]
      constructor
      · intro h
        exact h x (mem_singleton_self _) (fun i => Fin.elim0 i)
      · intro h y hy _
        rwa [mem_singleton.mp hy]
    simp only [mass,energy,hrow,expect_singleton,hi,tensorExponent,Nat.cast_zero,mul_zero,zero_add]
    by_cases h : D x <;> simp [h, show (1/4 : ℝ) ≠ 0 by norm_num]
  | succ n ih =>
    let B' (i : Fin n) := B i.succ
    let W := (B 0).prod (pi B')
    let e : (∀ i, X i) ≃ X 0 × (∀ i : Fin n, X i.succ) :=
      (Fin.consEquiv X).symm
    have hW : W.rows = univ := by simp [W, prod, pi, hrows]
    have hnear (u v : ∀ i, X i) : (pi B).near u v ↔ W.near (e u) (e v) := by
      exact Fin.forall_fin_succ
    intro D g hg
    let D' := D ∘ e.symm
    let g' := g ∘ e.symm
    have hg' : W.score g' := by
      constructor
      · intro y hy
        let a : X 0 := Classical.choice inferInstance
        have h := hg 0 (Fin.cons a y)
        change (B 0).score (fun z => g (Fin.cons z y))
        simpa only [Fin.update_cons_zero] using h
      · intro a ha i y
        have h := hg i.succ (Fin.cons a y)
        change (B i.succ).score (fun z => g (Fin.cons a (Function.update y i z)))
        simpa only [Fin.cons_update] using h
    have h := hasEstimate_prod (by norm_num) (by positivity) (by norm_num)
      (tensorExponent_pos n).le (hB 0) (ih B' (fun i => hrows i.succ) (fun i => hB i.succ)) D' g' hg'
    have hcoef : (50 + (50*(n : ℝ)+1) : ℝ) = 50*((n+1 : ℕ) : ℝ)+1 := by push_cast; ring
    rw [hcoef] at h
    have he (f : (∀ i, X i) → ℝ) :
        (𝔼 x ∈ (pi B).rows, f x) = 𝔼 y ∈ W.rows, f (e.symm y) :=
      expect_equiv e (by simp [pi,hW]) (by simp)
    have hi (y) : (pi B).inside D (e.symm y) ↔ W.inside D' y := by
      unfold inside
      simp only [pi, hW, mem_univ, true_implies]
      constructor
      · intro h v hv
        exact h (e.symm v) ((hnear _ _).mpr (by simpa using hv))
      · intro h u hu
        simpa [D'] using h (e u) (by simpa using (hnear (e.symm y) u).mp hu)
    have hm : (pi B).mass D = W.mass D' := he _
    have henergy : (pi B).energy D g = W.energy D' g' :=
      (he _).trans (expect_congr rfl fun y _ => by simp only [hi,g',Function.comp_apply])
    rw [henergy,hm,he]
    exact h

end WindowSlices.InteriorBlock
