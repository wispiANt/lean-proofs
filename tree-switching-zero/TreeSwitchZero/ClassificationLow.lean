module

public import TreeSwitchZero.ClassificationForms

@[expose] public section


/-! Real-split algebraic integer polynomials with second moment below six. -/
namespace TreeSwitchZero.Classification
open Polynomial Finset
open scoped Classical

variable {f : ℚ[X]}

private def Paid (f : ℚ[X]) : Prop := ∃ i, f = small i ∧ 6 ≤ energy f + credit i

private theorem paid (i : Fin 10)
    (heq : f.map (algebraMap ℚ ℝ) = (small i).map (algebraMap ℚ ℝ))
    (hcost : 6 ≤ energy f + credit i) : Paid f :=
  ⟨i, Polynomial.map_injective _ (algebraMap ℚ ℝ).injective heq, hcost⟩

private theorem three {a : ℤ} (h : (a : ℝ)^2 < 16) : -3 ≤ a ∧ a ≤ 3 := by
  have hh : a^2 < 16 := by exact_mod_cast h
  constructor
  · by_contra! e
    nlinarith [show a ≤ -4 by omega]
  · by_contra! e
    nlinarith [show 4 ≤ a by omega]

private theorem two {a : ℤ} (h : (a : ℝ)^2 < 9) : -2 ≤ a ∧ a ≤ 2 := by
  have hh : a^2 < 9 := by exact_mod_cast h
  constructor
  · by_contra! e
    nlinarith [show a ≤ -3 by omega]
  · by_contra! e
    nlinarith [show 3 ≤ a by omega]

private theorem linear (h : RealBlock f) (he : energy f < 6) (hd : f.natDegree = 1) :
    Paid f := by
  obtain ⟨x,hx⟩ := card_eq_one.mp (h.card_eq.trans hd)
  have fac := h.factor
  rw [hx, prod_singleton] at fac
  obtain ⟨a,ha⟩ := h.int_coeff 0
  rw [fac] at ha
  simp at ha
  have hx' : x = -(a : ℝ) := by linarith
  have eq : energy f = (a : ℝ)^2 := by simp [energy, hx, hx']
  rw [eq] at he
  obtain ⟨hl,hu⟩ := two (a := a) (by linarith)
  rw [hx'] at fac
  have hs : a = 0 ∨ a = -1 ∨ a = 1 ∨ a = -2 ∨ a = 2 := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · apply paid 0 <;> norm_num [small, credit, eq, fac, C_ofNat]
  · apply paid 1 <;> norm_num [small, credit, eq, fac, C_ofNat]
  · apply paid 2 <;> norm_num [small, credit, eq, fac, C_ofNat]
  · apply paid 3 <;> norm_num [small, credit, eq, fac, C_ofNat]
  · apply paid 4 <;> norm_num [small, credit, eq, fac, C_ofNat]

private theorem quad (h : RealBlock f) (he : energy f < 6) (hd : f.natDegree = 2) :
    Paid f := by
  obtain ⟨x,y,hxy,hxy'⟩ := card_eq_two.mp (h.card_eq.trans hd)
  have fac : f.map (algebraMap ℚ ℝ) = X^2 + C (-(x+y)) * X + C (x*y) := by
    rw [h.factor, hxy', prod_pair hxy, map_neg, map_add, map_mul]
    ring
  obtain ⟨a,ha⟩ := h.int_coeff 1
  obtain ⟨b,hb⟩ := h.int_coeff 0
  rw [fac] at ha hb
  simp [coeff_X_pow, coeff_C, -neg_add_rev] at ha hb
  rw [ha, hb] at fac
  have e : energy f = x^2 + y^2 := by rw [energy, hxy', sum_pair hxy]
  have eq : energy f = (a : ℝ)^2 - 2*b := by rw [e, ← ha, ← hb]; ring
  have ba := three (a := a) (by rw [← ha]; linarith [sq_nonneg (x-y)])
  have bb : -2 ≤ b ∧ b ≤ 2 := by
    have h' : -3 < (b : ℝ) ∧ (b : ℝ) < 3 := by
      rw [← hb]
      constructor <;> linarith [sq_nonneg (x-y), sq_nonneg (x+y)]
    have : -3 < b ∧ b < 3 := by exact_mod_cast h'
    omega
  have d : (0 : ℝ) < (a : ℝ)^2 - 4*b := by
    rw [← ha, ← hb]
    linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)]
  have m := h.no_eval hd.ge (-1)
  have p := h.no_eval hd.ge 1
  have z := h.no_eval hd.ge 0
  rw [fac] at m p z
  norm_num at m p z
  rw [eq] at he
  have c := test_quad ba bb (by exact_mod_cast he) (by exact_mod_cast d)
    (by exact_mod_cast z) (by exact_mod_cast p) (by exact_mod_cast m)
  rcases c with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · apply paid 5 <;> norm_num [small, credit, eq, fac, C_ofNat]; ring
  · apply paid 6 <;> norm_num [small, credit, eq, fac, C_ofNat]; ring
  · apply paid 7 <;> norm_num [small, credit, eq, fac, C_ofNat]; ring

private theorem cubic (h : RealBlock f) (he : energy f < 6) (hd : f.natDegree = 3) :
    Paid f := by
  obtain ⟨x,y,z,hxy,hxz,hyz,hs⟩ := card_eq_three.mp (h.card_eq.trans hd)
  have h₀ : x ∉ ({y,z} : Finset ℝ) := by simp [hxy, hxz]
  have fac : f.map (algebraMap ℚ ℝ) =
      X^3 + C (-(x+y+z)) * X^2 + C (x*y + y*z + x*z) * X + C (-(x*y*z)) := by
    rw [h.factor, hs, prod_insert h₀, prod_pair hyz]
    simp only [map_add, map_neg, map_mul]
    ring
  obtain ⟨a,ha⟩ := h.int_coeff 2
  obtain ⟨b,hb⟩ := h.int_coeff 1
  obtain ⟨c,hc⟩ := h.int_coeff 0
  rw [fac] at ha hb hc
  simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at ha hb hc
  norm_num [-neg_add_rev] at ha hb hc
  rw [ha,hb,hc] at fac
  have e : energy f = x^2 + (y^2 + z^2) := by rw [energy, hs, sum_insert h₀, sum_pair hyz]
  have eq : energy f = (a : ℝ)^2 - 2*b := by rw [e, ← ha, ← hb]; ring
  have ba := three (a := a) (by
    rw [← ha]
    have lt := h.energy_int
    obtain ⟨k,hk⟩ := lt
    have bnd : k < 6 := by rw [hk] at he; exact_mod_cast he
    have bnd' : (k : ℝ) ≤ 5 := by exact_mod_cast (show k ≤ 5 by omega)
    linarith [sq_nonneg (x-y), sq_nonneg (x-z), sq_nonneg (y-z)])
  have bb : -5 ≤ b ∧ b ≤ 5 := by
    have h' : -6 < (b : ℝ) ∧ (b : ℝ) < 6 := by
      rw [← hb]
      constructor
      · linarith [sq_nonneg (x+y+z), sq_nonneg x, sq_nonneg y, sq_nonneg z]
      · linarith [sq_nonneg (x-y), sq_nonneg (x-z), sq_nonneg (y-z)]
    have : -6 < b ∧ b < 6 := by exact_mod_cast h'
    omega
  have bc := two (a := c) (by
    by_contra! lt
    have hm := mean_bound (conjugates f) ⟨x, by simp [hs]⟩ (fun t => t^2/2)
      (fun _ _ => by positivity) (by
        rw [hs, prod_insert h₀, prod_pair hyz]
        rw [← hc] at lt
        linarith)
    rw [← sum_div, h.card_eq, hd] at hm
    norm_num at hm
    unfold energy at he
    linarith)
  have d : (0 : ℝ) < (a : ℝ)^2*b^2 - 4*(b : ℝ)^3 - 4*(a : ℝ)^3*c -
      27*(c : ℝ)^2 + 18*(a : ℝ)*b*c := by
    rw [← ha, ← hb, ← hc]
    have p := mul_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hxz))) (sq_pos_of_ne_zero (sub_ne_zero.mpr hyz))
    convert p using 1
    ring
  have m := h.no_eval (by omega) (-1)
  have p := h.no_eval (by omega) 1
  have n := h.no_eval (by omega) 0
  rw [fac] at m p n
  norm_num at m p n
  rw [eq] at he
  have u := test_cubic ba bb bc (by exact_mod_cast he) (by exact_mod_cast d)
    (by exact_mod_cast n) (by exact_mod_cast p) (by exact_mod_cast m)
  rcases u with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · apply paid 8 <;> norm_num [small, credit, eq, fac, C_ofNat]; ring
  · apply paid 9 <;> norm_num [small, credit, eq, fac, C_ofNat]; ring

theorem low_energy : LowEnergy := by
  intro f h he
  have := h.degree_le_three he
  have := h.irreducible.natDegree_pos
  rcases show f.natDegree = 1 ∨ f.natDegree = 2 ∨ f.natDegree = 3 by omega with hd|hd|hd
  · exact linear h he hd
  · exact quad h he hd
  · exact cubic h he hd

variable {V : Type} [Fintype V] [DecidableEq V]
open TreePilot SimpleGraph

/-- Unconditional cutoff for the exceptional branch. -/
theorem cutoff (G : SimpleGraph V) [DecidableRel G.Adj] (ht : G.IsTree)
    (h : Fintype.card V + 1 < 2 * (blocks (G.adjMatrix ℝ)).card) :
    (blocks (G.adjMatrix ℝ)).card ≤ 12 ∧ Fintype.card V ≤ 22 :=
  tree_cutoff G low_energy ht h

end TreeSwitchZero.Classification
