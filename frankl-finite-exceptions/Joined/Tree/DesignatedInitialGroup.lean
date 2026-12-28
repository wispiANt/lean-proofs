module

public import Joined.Tree.DesignatedWeightedFirstGroup

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

/-- Bisect any positive readable group down to its individual
recipients. The actual children are within the required size ratio. -/
theorem designated_clipped_shape_exists (r b : ℕ) (hb : 0 < b) (hr : 5*b ≤ 3*r) :
    ∃ t : DesignatedClippedShape b, t.fits r := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases he : b = 1
    · subst b
      exact ⟨.leaf,by change 5 ≤ 3*r; omega⟩
    · let l := b/2
      let s := b-l
      have hl : 0 < l := by dsimp [l]; omega
      have hs : 0 < s := by dsimp [s,l]; omega
      have hsum : l+s = b := by dsimp [s,l]; omega
      obtain ⟨L,hL⟩ := ih l (by omega) hl (by omega)
      obtain ⟨S,hS⟩ := ih s (by omega) hs (by omega)
      have hf : (DesignatedClippedShape.split L S).fits r := by
        refine ⟨by omega,?_,?_,hL,hS⟩ <;> dsimp [l,s] <;> omega
      have cast_fits {a b : ℕ} (e : a = b) (T : DesignatedClippedShape a) (h : T.fits r) :
          ∃ T' : DesignatedClippedShape b, T'.fits r := by
        subst b
        exact ⟨T,h⟩
      exact cast_fits hsum (.split L S) hf

set_option maxHeartbeats 800000 in
/-- The first completed cap constructs the required leaf moment
and mean charge of the weighted designated forest for any readable
size from q through q+1. -/
theorem actual_designated_initial_group {Ω : Type*} {m N n r b : ℕ}
    (S : Finset Ω) (w : Ω → ℝ) (hw : ∀ u ∈ S, 0 ≤ w u) (hn : ∑ u ∈ S, w u = 1)
    (A : CompletedOrderData m N n) (σ : Ω → Fin m ↪ Fin n) (τ : Ω → Fin N ↪ Fin n)
    (R : Ω → Fin b → Row n)
    (hd : ∀ u ∈ S, Disjoint (univ.map (σ u)) (univ.map (τ u)))
    (hsep : ∀ u ∈ S, ∀ x ∈ univ.map (σ u), ∀ y ∈ univ.map (τ u), x < y) (hD : Shifted A.family)
    (hfree : ∀ u ∈ S, Disjoint (univ.map (σ u) ∪ univ.map (τ u)) (univ.biUnion (R u)))
    (hR' : ∀ u ∈ S, Pairwise (fun i j => Disjoint (R u i) (R u j)))
    (hRt : ∀ u ∈ S, ∀ i, 4*(R u i).card ≤ A.g)
    (hq : 2 ≤ A.q) (hb : A.q ≤ b) (hb' : b ≤ A.q+1)
    (hK : 0 < A.K) (hrows : 5*b ≤ 3*r) (hL : 0 < A.L) (hM : A.M = 4*A.q*A.L)
    (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) (hrg : 8 ≤ r*A.g)
    (c h : ℝ) (hc : 0 ≤ c) (hh : 2 ≤ h) :
    let E u := A.withOrders (σ u) (τ u)
    let rep u := univ.biUnion (R u)
    ∃ cap : Ω → AdjacentRankCap,
      (∑ u ∈ S, w u*(∑ i, 𝔼 π, (designatedClippedCutoff (E u) (fun _ : Fin 1 => R u i) π : ℝ))) ≤
        (∑ u ∈ S, w u*designatedSignedMean (E u) (rep u) b (cap u))+
          (b : ℝ)^2*(230*(A.M : ℝ)^2/A.K)+
          2*b*A.M*(∑ u ∈ S, w u*designatedFailure (E u) (rep u) b) ∧
      (∑ u ∈ S, w u*designatedRisk (E u) (rep u) b (cap u) c h) ≤
        (1+c)*((A.q : ℝ)+1)*((A.M : ℝ)+A.L)^2*b := by
  have he : b/2+(b-b/2) = b := by omega
  let l := b/2
  let s := b-b/2
  have ha : 0 < l := by dsimp [l]; omega
  have hb₀ : 0 < s := by dsimp [s,l]; omega
  have hab : l ≤ 4*s := by dsimp [l,s]; omega
  have hba : s ≤ 4*l := by dsimp [l,s]; omega
  obtain ⟨t,ht⟩ := designated_clipped_shape_exists r l ha (by dsimp [l]; omega)
  obtain ⟨u,hu⟩ := designated_clipped_shape_exists r s hb₀ (by dsimp [s,l]; omega)
  let cast := finCongr (show l+s = b from he)
  let L (v : Ω) (i : Fin l) := R v (cast (Fin.castAdd s i))
  let U (v : Ω) (i : Fin s) := R v (cast (Fin.natAdd l i))
  have hLU (v : Ω) (i : Fin (l+s)) : Fin.append (L v) (U v) i = R v (cast i) := by
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [Fin.append_left,L]
    · intro j
      simp only [Fin.append_right,U]
  have hre (v : Ω) : univ.biUnion (Fin.append (L v) (U v)) = univ.biUnion (R v) := by
    ext x
    simp only [mem_biUnion,mem_univ,true_and,hLU]
    exact ⟨fun ⟨i,hi⟩ => ⟨cast i,hi⟩, fun ⟨i,hi⟩ => ⟨cast.symm i,by simpa using hi⟩⟩
  have hspl (v : Ω) : univ.biUnion (L v) ∪ univ.biUnion (U v) = univ.biUnion (R v) := by
    rw [← hre]
    ext x
    simp only [mem_union,mem_biUnion,mem_univ,true_and]
    constructor
    · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
      · exact ⟨Fin.castAdd _ i, by simpa only [Fin.append_left] using hi⟩
      · exact ⟨Fin.natAdd _ i, by simpa only [Fin.append_right] using hi⟩
    · rintro ⟨i,hi⟩
      revert hi
      refine Fin.addCases ?_ ?_ i
      · intro j hj
        exact Or.inl ⟨j, by simpa only [Fin.append_left] using hj⟩
      · intro j hj
        exact Or.inr ⟨j, by simpa only [Fin.append_right] using hj⟩
  have hdis (v : Ω) (hv : v ∈ S) : Disjoint (univ.biUnion (L v)) (univ.biUnion (U v)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hy
    have hn : cast (Fin.castAdd s i) ≠ cast (Fin.natAdd l j) := by
      intro hh
      have he := congrArg Fin.val (cast.injective hh)
      simp only [Fin.val_castAdd,Fin.val_natAdd] at he
      omega
    exact disjoint_left.mp (hR' v hv hn) hi hj
  have hM₀ : A.L < A.M := by rw [hM]; nlinarith only [hL,hq,Nat.zero_le (A.q*A.L)]
  have hM₁ : (2*((l+s : ℕ) : ℤ)-1)*A.L ≤ A.M := by
    have hsize : (l+s : ℕ) ≤ 2*A.q := by rw [show l+s = b from he]; omega
    have hsize' : ((l+s : ℕ) : ℤ) ≤ 2*A.q := by exact_mod_cast hsize
    have hmul := mul_le_mul_of_nonneg_right hsize' (Int.natCast_nonneg A.L)
    rw [hM]
    push_cast at hmul ⊢
    nlinarith only [hmul,Int.natCast_nonneg A.L]
  obtain ⟨cap,hm,hv⟩ := weighted_designated_first_group S w hw hn A σ τ L U t u ht hu
    hd hsep hD (fun v hv => (hspl v).symm ▸ hfree v hv) hdis
    (fun v hv i j hij => hR' v hv (fun h => by
      have he := congrArg (fun x : Fin (l+s) => x.val) (cast.injective h)
      exact hij (Fin.ext he)))
    (fun v hv i j hij => hR' v hv (fun h => by
      have he := congrArg Fin.val (cast.injective h)
      change l+i.val = l+j.val at he
      exact hij (Fin.ext (by omega))))
    (fun v hv i => hRt v hv _) (fun v hv i => hRt v hv _)
    ha hb₀ hab hba hK ((show l+s = b from he).symm ▸ hrows) hM₀ hM₁ hMK hMg hI hO hrg c h hc hh
  refine ⟨cap,?_,?_⟩
  · dsimp only at hm
    simp only [hre,hLU] at hm
    have hsum (v : Ω) :
        (∑ i : Fin (l+s), 𝔼 π, (designatedClippedCutoff (A.withOrders (σ v) (τ v))
          (fun _ : Fin 1 => R v (cast i)) π : ℝ)) =
          ∑ i : Fin b, 𝔼 π, (designatedClippedCutoff (A.withOrders (σ v) (τ v))
            (fun _ : Fin 1 => R v i) π : ℝ) := Fintype.sum_equiv cast _ _ fun _ => rfl
    simp only [hsum,show l+s = b from he] at hm
    rw [← Nat.cast_add,show l+s = b from he] at hm
    exact hm
  · dsimp only at hv
    simp only [hre,show l+s = b from he] at hv
    refine hv.trans ?_
    have hb₁ : (b : ℝ) ≤ (A.q : ℝ)+1 := by exact_mod_cast hb'
    have hp := mul_le_mul_of_nonneg_right hb₁ (mul_nonneg (by positivity : 0 ≤ 1+c)
      (mul_nonneg (sq_nonneg ((A.M : ℝ)+A.L)) (Nat.cast_nonneg b)))
    nlinarith only [hp]

end WindowTree
