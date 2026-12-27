module

public import Recht.Evaluation

@[expose] public section

open Matrix Zhang Finset
open scoped MatrixOrder ComplexOrder
namespace Recht.Four
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
variable {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {Y : Mat d K} (W : Ix → Mat d K)

omit [DecidableEq d] in
lemma quad_add (m m' : Ix → Ix → ℝ) :
    quad (fun a b => m a b + m' a b) W Y = quad m W Y + quad m' W Y := by
  simp only [quad,add_smul,sum_add_distrib]

omit [DecidableEq d] in
lemma quad_scale (c : ℝ) (m : Ix → Ix → ℝ) :
    quad (fun a b => c * m a b) W Y = c • quad m W Y := by
  simp only [quad,smul_sum,smul_smul]

lemma factors_pos (h : 0 ≤ Y) (F : Factors) :
    0 ≤ quad (fun a b =>
      (((F.map fun (p,r) => (p : Int)*atI r a*atI r b).sum : Int) : ℝ)) W Y := by
  induction F with
  | nil => simp [quad]
  | cons q F ih =>
    rcases q with ⟨p,r⟩
    simp only [List.map_cons,List.sum_cons,Int.cast_add]
    rw [quad_add]
    refine add_nonneg ?_ ih
    have e := scalePos (Nat.cast_nonneg (α := ℝ) p)
      (((cert h).sand (∑ a, (atI r a : ℝ) • W a)).pos)
    simp only [quad,conjTranspose_sum,conjTranspose_smul,star_trivial,sum_mul,mul_sum,
      smul_mul_assoc,mul_smul_comm,smul_sum,smul_smul,Int.cast_mul,Int.cast_natCast,
      mul_assoc] at e ⊢
    rw [sum_comm] at e
    simpa only [mul_comm (↑(atI r _) : ℝ) (↑(atI r _) : ℝ)] using e

def Active (skip : Bool) (a : Ix) := (!(skip && a == 0)) = true

lemma gram_cert (h : 0 ≤ Y) {D : Nat} {skip : Bool} {F : Factors} {M : Table}
    (hd : 0 < D) (g : Good D skip F M) :
    Cert (quad (fun a b => (entry M a b : ℝ)) W Y)
      (fun x => ∀ a, Active skip a → Y *ᵥ (W a *ᵥ x) = 0) := by
  let f := fun a => if skip && a == (0 : Ix) then (0 : Mat d K) else (W a)ᴴ * Y * W a
  have dg : Cert (∑ a, f a) (fun x => ∀ a, Active skip a → Y *ᵥ (W a *ᵥ x) = 0) := by
    apply certSum
    intro a
    unfold f
    split
    next ha => exact ⟨le_rfl, fun x _ hx => by simp [Active,ha] at hx⟩
    next => exact ⟨((cert h).sand (W a)).pos, fun x hx _ => ((cert h).sand (W a)).kill x hx⟩
  have hp : (0:ℝ) < D := by exact_mod_cast hd
  have diag : quad (fun a b =>
      ((if a == b && !(skip && a == 0) then (D:Int) else 0 : Int) : ℝ)) W Y =
      (D:ℝ) • ∑ a, f a := by
    unfold quad
    rw [smul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_eq_single a]
    · cases skip <;> by_cases hh : a = 0 <;> simp [hh,f]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  have eq : ((D:ℝ)*100) • quad (fun a b => (entry M a b : ℝ)) W Y =
      (D:ℝ) • (∑ a, f a) + quad (fun a b =>
        (((F.map fun (p,r) => (p : Int)*atI r a*atI r b).sum : Int) : ℝ)) W Y := by
    rw [← quad_scale,← diag,← quad_add]
    congr 1
    funext a b
    simpa only [factorEntry,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Int.cast_add]
      using congrArg (Int.cast : Int → ℝ) (g a b)
  refine ((((dg.scale hp).add (cert (factors_pos W h F))).scale
    (inv_pos.mpr (show (0:ℝ) < D*100 by positivity)))).change ?_ (fun _ hx => hx.1)
  rw [← eq,inv_smul_smul₀ (by positivity : (D:ℝ)*100 ≠ 0)]
