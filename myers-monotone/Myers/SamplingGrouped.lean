module

public import Myers.SamplingSort

@[expose] public section

open Finset
namespace Myers.Sampling.Grouped

variable {V : Type*} (c : Row) (x y : Rel V)

def residual (v : Draw V) : ℤ :=
  scalarAt c (red x y) v + edgeCost c x y (blocksE x v) -
    (mat0 c.flags x y (blocks₀ x v) + mat2 c.flags x y (blocks₂ x v) +
     mat4 c.flags x y (blocks₄ x v))

theorem edgeCost_nonpos [Fintype V] (he : Allowed c (red x y)) :
    ∑ v, edgeCost c x y (blocksE x v) ≤ 0 := by
  rw [← Equiv.sum_comp (pairQuad V), Fintype.sum_prod_type]
  refine sum_nonpos fun z _ => ?_
  rw [Fintype.sum_prod_type]
  let t := sort4 x z.1 z.2.1 z.2.2.1 z.2.2.2
  exact he (Fin.ofNat 13 (lookup c.table 4 (idx4 x y t.1 t.2.1 t.2.2.1 t.2.2.2)))

theorem zero_term (h : c.flags.Valid) : RootTerm (fun v => mat0 c.flags x y (blocks₀ x v)) := by
  let st := fun t : Triple V =>
    let a := sort3 x t.1 t.2.1 t.2.2
    triple c.flags x y a.1 a.2.1 a.2.2
  exact Or.inl fun _ => Packed.square h.base st

theorem two_term (h : c.flags.Valid) : RootTerm (fun v => mat2 c.flags x y (blocks₂ x v)) := by
  refine Or.inr (Or.inl fun r => ?_)
  let t := sort2 x r.1 r.2
  let st := fun z : Pair V =>
    let a := sort2 x z.1 z.2
    mark c.flags x y t.1 t.2 a.1 a.2
  exact Packed.square (h.marked (red x y t.1 t.2)) st

theorem four_term (h : c.flags.Valid) : RootTerm (fun v => mat4 c.flags x y (blocks₄ x v)) := by
  refine Or.inr (Or.inr fun r => ?_)
  let t := sort4 x r.1 r.2.1 r.2.2.1 r.2.2.2
  let a := t.1
  let b := t.2.1
  let d := t.2.2.1
  let e := t.2.2.2
  change Square fun p q : V => if H : (root c.flags x y a b d e).val < 13 then
    (c.flags.rooted ⟨_,H⟩).val (slot x y a b d e p) (slot x y a b d e q) else 0
  split_ifs with H
  · exact Packed.square (h.rooted _) (slot x y a b d e)
  · exact Or.inl fun _ _ => rfl

theorem residual_le [Fintype V] (h : c.flags.Valid) (he : Allowed c (red x y)) :
    ∑ v, residual c x y v ≤ ∑ v, scalarAt c (red x y) v := by
  simp only [residual, sum_sub_distrib, sum_add_distrib]
  have h0 := add_nonneg (add_nonneg (zero_term c x y h).nonneg (two_term c x y h).nonneg)
    (four_term c x y h).nonneg
  exact (sub_le_self _ h0).trans (add_le_of_nonpos_right (edgeCost_nonpos _ _ _ he))

theorem pull (v : Draw V) :
    residual c (induced x v) (induced y v) id = residual c x y v := by
  have e (p : Draw (Fin 6)) : edgeCost c (induced x v) (induced y v) p =
      edgeCost c x y (v ∘ p) := rfl
  have m (p : Draw (Fin 6)) : mat0 c.flags (induced x v) (induced y v) p =
      mat0 c.flags x y (v ∘ p) := rfl
  have u (p : Draw (Fin 6)) : mat2 c.flags (induced x v) (induced y v) p =
      mat2 c.flags x y (v ∘ p) := rfl
  have q (p : Draw (Fin 6)) : mat4 c.flags (induced x v) (induced y v) p =
      mat4 c.flags x y (v ∘ p) := rfl
  unfold residual
  rw [e,m,u,q]
  unfold induced
  rw [pull₀,pull₂,pull₄,pullE]
  rfl

noncomputable def score : Score := fun a b => residual c (boolean a) (boolean b) id

theorem residual_tagged [Fintype V] (h : c.flags.Valid) {r : Rel V} (he : Allowed c r)
    {N : ℕ} (a b : Rel (V × Fin N)) (hr : red a b = liftRel r N) :
    ∑ v, residual c a b v ≤ (N : ℤ)^6 * ∑ v, scalarAt c r v := by
  have ht := allowed_lift c he N
  rw [← hr] at ht
  refine (residual_le c a b h ht).trans_eq ?_
  rw [hr]
  exact sum_untagged N (scalarAt c r)

theorem fourWays_score {α : Type*} [LinearOrder α] (f g : V → α) (v : Draw V) :
    fourWays (score c) (bits (f ∘ v)) (bits (g ∘ v)) =
      residual c (compareAt f) (compareAt g) v +
      residual c (compareAt g) (compareAt f) v +
      residual c (flip (compareAt f)) (flip (compareAt g)) v +
      residual c (flip (compareAt g)) (flip (compareAt f)) v := by
  simp only [fourWays, score, boolean_flip, boolean_bits]
  rw [pull,pull]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (pull c (flip (compareAt f)) (flip (compareAt g)) v)) (pull c (flip (compareAt g)) (flip (compareAt f)) v)

variable {n : ℕ} (π : Equiv.Perm (Fin n))

theorem tagged_total (h : c.flags.Valid) (he : Allowed c (colour π)) (N : ℕ) :
    ∑ v : Draw (Fin n × Fin N), fourWays (score c) (bits (axis 1 ∘ v)) (bits (axis π ∘ v))
      ≤ (N : ℤ)^6 * (4 * ∑ v, scalarAt c (colour π) v) := by
  let a := compareAt (@axis n N 1)
  let b := compareAt (@axis n N π)
  have ab : red a b = liftRel (colour π) N := colour_axis π N
  have ba := (red_swap a b).trans ab
  have sym (i j : Fin n × Fin N) : liftRel (colour π) N i j = liftRel (colour π) N j i :=
    colour_symm π i.1 j.1
  have hb := residual_tagged c h he (N := N)
  simp only [fourWays_score, sum_add_distrib]
  refine (add_le_add (add_le_add (add_le_add (hb _ _ ab) (hb _ _ ba))
    (hb _ _ (red_reverse _ _ ab sym))) (hb _ _ (red_reverse _ _ ba sym))).trans_eq ?_
  ring

theorem labelled_sound (h : c.flags.Valid) (he : Allowed c (colour π))
    (horb : ∀ p, 0 ≤ orbitSum (score c) p) : 0 ≤ ∑ v, scalarAt c (colour π) v :=
  nonneg_of_mul_nonneg_right (orbit_grid π _ _ horb (tagged_total c π h he))
    (show (0 : ℤ) < 4 by decide)

end Myers.Sampling.Grouped
