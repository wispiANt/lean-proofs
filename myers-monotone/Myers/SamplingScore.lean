module

public import Myers.SamplingFlags
public import Myers.ScalarMoments

@[expose] public section

/-! Soundness of the labelled score. The edge correction tests the colour of a
pair against an arbitrary function of another four draws. -/
open Finset
namespace Myers.Sampling

structure Row where
  scalar : Moments
  table : ℕ
  cost : Fin 13 → Bool → ℤ
  flags : Flags

variable {V : Type*} (c : Row) (x y : Rel V)

def pairQuad (V : Type*) : Quad V × Pair V ≃ Draw V where
  toFun := fun ((a,b,d,e), (i,j)) => ![i,j,a,b,d,e]
  invFun := fun v => ((v 2,v 3,v 4,v 5), (v 0,v 1))
  left_inv := fun _ => rfl
  right_inv := by intro v; ext i; fin_cases i <;> rfl

def edgeCost (v : Draw V) : ℤ :=
  c.cost (Fin.ofNat 13 (lookup c.table 4 (idx4 x y (v 2) (v 3) (v 4) (v 5))))
    (red x y (v 0) (v 1))

def scalarAt (r : Rel V) (v : Draw V) : ℤ :=
  c.scalar.eval (fun i j => r (v i) (v j))

def residual (v : Draw V) : ℤ :=
  scalarAt c (red x y) v + edgeCost c x y v - matrices c.flags x y v

def Allowed [Fintype V] (r : Rel V) : Prop := ∀ i, ∑ a, ∑ b, c.cost i (r a b) ≤ 0

theorem edgeCost_nonpos [Fintype V] (he : Allowed c (red x y)) :
    ∑ v, edgeCost c x y v ≤ 0 := by
  rw [← Equiv.sum_comp (pairQuad V), Fintype.sum_prod_type]
  refine sum_nonpos fun z _ => ?_
  rw [Fintype.sum_prod_type]
  exact he (Fin.ofNat 13 (lookup c.table 4 (idx4 x y z.1 z.2.1 z.2.2.1 z.2.2.2)))

theorem residual_le [Fintype V] (h : c.flags.Valid) (he : Allowed c (red x y)) :
    ∑ v, residual c x y v ≤ ∑ v, scalarAt c (red x y) v := by
  simp only [residual, sum_sub_distrib, sum_add_distrib]
  exact (sub_le_self _ (matrices_nonneg _ _ _ h)).trans
    (add_le_of_nonpos_right (edgeCost_nonpos _ _ _ he))

def induced (r : Rel V) (v : Draw V) : Rel (Fin 6) := fun i j => r (v i) (v j)

def value (a b : Rel (Fin 6)) : ℤ := residual c a b id

theorem value_induced (v : Draw V) :
    value c (induced x v) (induced y v) = residual c x y v := rfl

def liftRel (r : Rel V) (N : ℕ) : Rel (V × Fin N) := fun i j => r i.1 j.1

theorem allowed_lift [Fintype V] {r : Rel V} (h : Allowed c r) (N : ℕ) :
    Allowed c (liftRel r N) := by
  intro i
  simp only [Fintype.sum_prod_type, liftRel, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (h i))

theorem residual_tagged [Fintype V] (h : c.flags.Valid) {r : Rel V} (he : Allowed c r)
    {N : ℕ} (a b : Rel (V × Fin N)) (hr : red a b = liftRel r N) :
    ∑ v, residual c a b v ≤ (N : ℤ)^6 * ∑ v, scalarAt c r v := by
  have ht := allowed_lift c he N
  rw [← hr] at ht
  refine (residual_le c a b h ht).trans_eq ?_
  rw [hr]
  exact sum_untagged N (scalarAt c r)

theorem red_swap : red y x = red x y := by
  funext a b; unfold red; cases x a b <;> cases y a b <;> rfl

theorem red_reverse {r : Rel V} (hr : red x y = r) (hs : ∀ i j, r i j = r j i) :
    red (flip x) (flip y) = r := by
  funext a b
  change red x y b a = r a b
  rw [hr, hs]

open scoped Classical in
noncomputable def boolean (a : OrderBits) : Rel (Fin 6) := fun i j => decide (a i j)

noncomputable def score : Score := fun a b => value c (boolean a) (boolean b)

def compareAt {α : Type*} [LinearOrder α] (f : V → α) : Rel V :=
  fun a b => decide (f a < f b)

theorem boolean_bits {α : Type*} [LinearOrder α] (f : V → α) (v : Draw V) :
    boolean (bits (f ∘ v)) = induced (compareAt f) v := by
  funext i j; apply Bool.eq_iff_iff.mpr
  exact (@decide_eq_true_iff _ (Classical.propDecidable (bits (f ∘ v) i j))).trans (@decide_eq_true_iff (f (v i) < f (v j)) _).symm

theorem boolean_flip (a : OrderBits) : boolean (flip a) = flip (boolean a) := by
  funext i j; rfl

theorem fourWays_score {α : Type*} [LinearOrder α] (f g : V → α) (v : Draw V) :
    fourWays (score c) (bits (f ∘ v)) (bits (g ∘ v)) =
      residual c (compareAt f) (compareAt g) v +
      residual c (compareAt g) (compareAt f) v +
      residual c (flip (compareAt f)) (flip (compareAt g)) v +
      residual c (flip (compareAt g)) (flip (compareAt f)) v := by
  simp only [fourWays, score, boolean_flip, boolean_bits]
  rfl

variable {n : ℕ} (π : Equiv.Perm (Fin n))

theorem colour_symm (i j : Fin n) : colour π i j = colour π j i := by
  by_cases e : i = j
  · subst i; rfl
  have h := π.injective.ne e
  apply Bool.eq_iff_iff.mpr
  simp [colour]
  omega

theorem colour_axis (N : ℕ) :
    red (compareAt (axis 1)) (compareAt (axis π)) = liftRel (colour π) N := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  simp [red,compareAt,liftRel,colour,concordant]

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

theorem orbit_grid (F : Score) (T : ℤ)
    (horb : ∀ p, 0 ≤ orbitSum F p)
    (hs : ∀ N, ∑ v : Draw (Fin n × Fin N), fourWays F (bits (axis 1 ∘ v)) (bits (axis π ∘ v))
      ≤ (N : ℤ)^6 * T) : 0 ≤ T := by
  classical
  let B := fun z : OrderBits × OrderBits => (fourWays F z.1 z.2).natAbs
  refine six_point _ (univ.sup B)
    (fun N (v : Draw (Fin n × Fin N)) => fourWays F (bits (axis 1 ∘ v)) (bits (axis π ∘ v)))
    ?_ ?_ hs
  · intro N v
    have h' (x y : OrderBits) : (fourWays F x y).natAbs ≤ univ.sup B :=
      le_sup (f := B) (mem_univ (x,y))
    have := h' (bits (axis 1 ∘ v)) (bits (axis π ∘ v))
    omega
  · intro N v ht
    obtain ⟨x,hx⟩ := rank_exists _ (axis_inj 1 v ht)
    obtain ⟨y,hy⟩ := rank_exists _ (axis_inj π v ht)
    simp only [← Function.comp_assoc, hx, hy, avg_fourWays]
    exact horb _

theorem labelled_sound (h : c.flags.Valid) (he : Allowed c (colour π))
    (horb : ∀ p, 0 ≤ orbitSum (score c) p) : 0 ≤ ∑ v, scalarAt c (colour π) v :=
  nonneg_of_mul_nonneg_right (orbit_grid π _ _ horb (tagged_total c π h he))
    (show (0 : ℤ) < 4 by decide)

end Myers.Sampling
