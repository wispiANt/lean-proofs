module

public import KSRectSplit
public import KSRectRates
public import KSLocalProtect

@[expose] public section
/-!
Complete rectangle estimate for one orientation of the bipartite graph.
The event only asks for an internal box and its exposure conditions in
the given graph. The scalar choices precede all graph limits.
-/
namespace KSRect
open Finset KSAttachment KS KSLocal KSScalar
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {c δ ε : ℝ} {n K t : ℕ}

def candidatesAt (c δ : ℝ) (n K t : ℕ) (S A : Finset V) (E : V → V → Prop) :=
  (alpha c - δ)*n ≤ (good E K t).card ∧
  (beta c - δ)*n ≤ (D (rev E)).card ∧
  Internal E S A ∧
  completes S A (outside E S A) (D (rev E)).card (firstSample E S A) (sample E)

def rare (c δ ε : ℝ) (n K t : ℕ) (E : V → V → Prop) :=
  ∃ S A : Finset V, A.card + 1 = S.card ∧ (S.card : ℝ) ≤ ε*n ∧
    candidatesAt c δ n K t S A E

/-- The sender depth u used for the count gap is arbitrary, independent
of the depth t and cap K controlling the first exposure. -/
theorem obstruction_rare {E : V → V → Prop} {u : ℕ} (h : Obstruction E)
    (many : (alpha c - δ)*n ≤ (good E K t).card)
    (right : (beta c - δ)*n ≤ (D (rev E)).card)
    (gap : ((D E).card : ℝ) - (senders E u).card ≤ ε*n) :
    rare c δ ε n K t E := by
  obtain ⟨S,A,size,inside,small,completes⟩ := h
  refine ⟨S,A,size,?_,many,right,inside,completes⟩
  have b : (S.card : ℝ) + (senders E u).card ≤ (D E).card := by
    exact_mod_cast small u
  linarith

private theorem lower_target {m m' : ℕ} {S A : Finset V} {E : V → V → Prop}
    (b : m ≤ m')
    (h : completes S A (outside E S A) m' (firstSample E S A) (sample E)) :
    completes S A (outside E S A) m (firstSample E S A) (sample E) := by
  obtain ⟨F,H,k,p,g,r,a,d,y,z⟩ := h
  exact ⟨F,H,k,p,g,r,a,b.trans d,y,z⟩

theorem fixed_bound (hn : 0 < n) (hc : 0 ≤ c) (hcn : c < n) (hδ : 0 < δ)
    (se : Small c δ ε (volume K (2*t+1)))
    (hv : Fintype.card V = n) (S A : Finset V) (size : A.card + 1 = S.card)
    (hk : (S.card : ℝ) ≤ ε*n) :
    mass (c/n) (fun z => candidatesAt c δ n K t S A (edges z)) ≤
      front (c/n) S.card A.card * Real.exp (c*alpha c + S.card*totalRate c δ) := by
  let P := fun z => candidatesAt c δ n K t S A (edges z)
  let m := ⌈(beta c - δ)*n⌉₊
  let x := c*alpha c + S.card*exposureRate c δ
  have pn : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp := div_nonneg hc pn.le
  have hq := (div_lt_one pn).mpr hcn
  have small : c/n*S.card ≤ δ^2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ pn]
    refine (mul_le_mul_of_nonneg_left hk hc).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right se.internal pn.le
  refine (split_bound S A hp hq.le P m x (fun _ h => h.2.2.1)
    (fun _ h => lower_target (Nat.ceil_le.mpr h.2.1) h.2.2.2) ?_).trans ?_
  · intro z h
    have hn' : (good (edges z) K t).card ≤ n := (card_le_univ _).trans hv.le
    refine (robust_witness_bound S A (edges z) K t m hp hq
      (small_collision hc hn size hk se) le_rfl).trans ?_
    exact Real.exp_le_exp.mpr
      (exposure_bound hc hn size hk se hδ.le h.1 hn' (Nat.le_ceil _))
  · refine (mul_le_mul_of_nonneg_right (internal_mass hp hq.le size hδ.le small)
      (Real.exp_pos x).le).trans ?_
    rw [mul_assoc,← Real.exp_add]
    unfold x totalRate
    exact le_of_eq (by congr 2; ring)

theorem rare_bound (hn : 0 < n) (hc : 0 ≤ c) (hcn : c < n) (hδ : 0 < δ)
    (rate : ratio c δ < 1) (se : Small c δ ε (volume K (2*t+1)))
    (hv : Fintype.card V = n) :
    mass (c/n) (fun z : Finset (V × V) => rare c δ ε n K t (edges z)) ≤
      (2 / n * Real.exp (c*alpha c)) * moment (ratio c δ) := by
  refine label_union (M := ⌊ε*n⌋₊) hn hv hv hc hcn.le (d := totalRate c δ) rate _
    (fun S A z => candidatesAt c δ n K t S A (edges z)) ?_ ?_
  · rintro z ⟨S,A,size,hk,h⟩
    exact ⟨S,A,size,Nat.le_floor hk,h⟩
  · intro S A size hk
    exact fixed_bound hn hc hcn hδ se hv S A size ((Nat.cast_le.mpr hk).trans
      (Nat.floor_le (mul_nonneg se.pos.le (Nat.cast_nonneg _))))

#print axioms obstruction_rare
#print axioms rare_bound
end
end KSRect
