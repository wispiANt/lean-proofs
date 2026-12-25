module

public import Shen.Structure.Correction.Frame

@[expose] public section
noncomputable section
namespace BrualdiShen.Crossing
open Finset Staircase Separation
open scoped Classical
variable {r c k s d : ℕ} {A : Board r c} {γ : ℝ}

/-- Sampled cells supply every local fact needed for the integral filling. -/
theorem Cells.filler (C : Cells A γ k s d) (hA : Balanced A) (hd : dense A γ) (hs : 0 < s)
    (hr : 0 < r) (hc : 0 < c) (hk : 1 ≤ k) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hsmall : 1/(d:ℝ)^25 ≤ γ/16) (hk2 : 409600 < γ^2 * (k:ℝ)^2) {D : ℕ} (hD : k ≤ D) :
    Filler C.cell (Common A C.cell D) (fun i j => eta γ ≤ rho A i j) where
  flip := Common.flip
  symm i j h := by rw [rho_symm]; exact h
  conn U i j := C.connector hA hr hc hk hγ1 hγ hsmall U i j
  quad q n0 n1 n2 n3 := by
    obtain ⟨⟨a,b,f,rob,ha,hb,hf⟩,tag⟩ := C.region_cols hd hc hk hγ hγ1 hk2 hD q
    set Q := GoodCol A (Common A C.cell D) (rowNear C.cell) (region C.cell q) with hQ
    have hz (t : Fin 4) : IsSign (if t = 0 ∨ t = 2 then (1:ℤ) else -1) := by
      split
      · exact .inl rfl
      · exact .inr rfl
    choose e e1 e2 using fun t => C.roots hA hr hk hγ1 hγ hsmall (q t) a (hz t)
    have v0 : A (e 0) a = 1 := by simpa using e2 0
    have v1 : A (e 1) a = -1 := by simpa using e2 1
    have v2 : A (e 2) a = 1 := by simpa using e2 2
    have v3 : A (e 3) a = -1 := by simpa using e2 3
    have ne : (1:ℤ) ≠ -1 := by decide
    have loops (t u : Fin 4) (hn : Near (q t) (q u)) :
        Loops C.cell (Common A C.cell D) (fun i j => ∃ x, Q x ∧ A i x ≠ A j x) (q t) (q u) := by
      intro E hE hz even
      have cl : ∀ i ∈ Crossing.two C.cell (q t) (q u), ∀ j ∈ Crossing.two C.cell (q t) (q u),
          rowNear C.cell i j := by
        intro i hi j hj
        unfold rowNear
        rcases mem_two.mp hi with h|h <;> rcases mem_two.mp hj with h'|h' <;> rw [h,h']
        · exact near_self hs _
        · exact hn
        · exact hn.symm
        · exact near_self hs _
      have sub : Crossing.two C.cell (q t) (q u) ⊆ region C.cell q := by
        intro i hi
        rcases mem_two.mp hi with h|h
        · exact mem_filter.mpr ⟨mem_univ _,t,h⟩
        · exact mem_filter.mpr ⟨mem_univ _,u,h⟩
      have mem (i) (h : C.cell i = q t) : i ∈ Crossing.two C.cell (q t) (q u) := mem_two.mpr (.inl h)
      refine clique_loop hA (fun _ _ h => Near.symm h) Common.flip sub cl hγ.le ha hb hf rob ?_
        (C.covers hr hk hγ hsmall mem) E hE hz even
      intro x
      obtain ⟨i,h1,h2⟩ := C.roots hA hr hk hγ1 hγ hsmall (q t) x (.inl rfl)
      obtain ⟨j,h3,h4⟩ := C.roots hA hr hk hγ1 hγ hsmall (q t) x (.inr rfl)
      exact ⟨⟨i,mem i h1,h2⟩,j,mem j h3,h4⟩
    refine ⟨e,fun i j => ∃ x, Q x ∧ A i x ≠ A j x,tag,
      fun i j ⟨x,h,h'⟩ => ⟨x,h,h'.symm⟩,e1,⟨⟨a,ha,?_⟩,⟨a,ha,?_⟩,⟨a,ha,?_⟩,a,ha,?_⟩,
      ⟨loops 0 1 n0,loops 1 2 n1,loops 2 3 n2,loops 3 0 n3⟩,?_⟩
    · rw [v0,v1]; exact ne
    · rw [v1,v2]; exact ne.symm
    · rw [v2,v3]; exact ne
    · rw [v3,v0]; exact ne.symm
    have m (t : Fin 4) : e t ∈ region C.cell q := mem_filter.mpr ⟨mem_univ _,t,e1 t⟩
    have near (t u : Fin 4) (h : Near (q t) (q u)) : rowNear C.cell (e t) (e u) := by
      unfold rowNear; rw [e1,e1]; exact h
    exact ha.corner hA.signs (fun _ _ h => Near.symm h) Common.flip subset_rfl (m 0) (m 2) (m 1)
      (m 3) (near 0 1 n0) (near 2 1 n1.symm) (near 2 3 n2) (near 0 3 n3.symm) (v0.trans v2.symm)
      (v1.trans v3.symm) (by rw [v0,v1]; exact ne)

end BrualdiShen.Crossing
