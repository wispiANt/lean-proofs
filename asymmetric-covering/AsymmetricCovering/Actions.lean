module
public import AsymmetricCovering.Tests
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace AsymmetricCovering.Geometry.Tower
open Finset
noncomputable section
variable {F I K U : Type} [Field F] [Field I] [Field K] [AddCommGroup U]
variable (T : Tower F I K)

abbrev State (I K U : Type) := I × Space I K × (I → U)
abbrev Action (F I K U : Type) [Field F] := Dir F I × K × U
abbrev Color (I K U : Type) := I × K × U

def jump (a : Dir F I) := a.1 * T.scale a.2
def indicated (h : I) (δ : Fˣ) : Dir F I := (h / T.scale δ,δ)

@[simp] theorem indicate_jump (a : Dir F I) : T.indicated (T.jump a) a.2 = a := by
  simp [indicated,jump,T.scale_ne]

theorem indicate_second (a : Dir F I) (κ : I) :
    T.indicated (T.jump a + κ) a.2 = T.mate κ a := by
  simp [indicated,jump,add_div,T.scale_ne,mate]

include T in
theorem double_zero (x : K) : x+x = 0 := by
  have h := congrArg T.up (T.two 1)
  rw [map_add,map_one,map_zero] at h
  simpa only [add_mul,one_mul,zero_mul] using congrArg (fun z => z*x) h

def long (i : I) (v : K) (q : F) : K × K :=
  (T.up (T.inc q) * v,
    (T.up i * T.up (T.inc q) + T.ζ * T.up (T.inc q)^2)*v)

/-- Additive increment from an outgoing first-label change. -/
theorem long_increment (i : I) (v : K) (q : F) (δ : Fˣ) :
    T.long i v (q+δ) - T.long i v q =
      (T.up (T.scale δ)*v,T.slope (i,δ) * (T.up (T.scale δ)*v)) := by
  have hs (x y : K) : (x+y)^2 = x^2+y^2 := by
    rw [add_sq, two_mul,T.double_zero,zero_mul,add_zero]
  ext <;> simp only [long,Prod.fst_sub,Prod.snd_sub,map_add,hs,scale,slope] <;> ring

variable [DecidableEq I]

def bump (i : I) (s : U) : I → U := fun j => if j = i then s else 0

def delta (e : Action F I K U) : State I K U :=
  (T.jump e.1, ray T.frame e.1 e.2.1, bump e.1.1 e.2.2)

def encode (i : I) (v : K) (q : F) (s : U) : State I K U :=
  (i*T.inc q, fun j => if j = i then T.long i v q else 0,bump i s)

theorem encode_increment (i : I) (v : K) (q : F) (δ : Fˣ) (s t : U) :
    T.encode i v (q+δ) (s+t) - T.encode i v q s =
      T.delta ((i,δ),T.up (T.scale δ)*v,t) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [encode,delta,jump,scale,mul_add]
  · funext j
    by_cases h : j = i
    · simpa [encode,delta,ray,frame,h] using T.long_increment i v q δ
    · simp [encode,delta,ray,frame,h]; rfl
  · funext j
    by_cases h : j = i <;> simp [encode,delta,bump,h]

omit [Field I] in
section
variable [Fintype I]

def total (c : I → U) := ∑ i, c i

def away (c : I → U) (i : I) := ∑ j ∈ univ.erase i, c j

theorem total_move (c : I → U) (i : I) (s : U) :
    total (c + bump i s) = total c + s := by
  simp [total,bump,sum_add_distrib]

theorem away_move (c : I → U) (i j : I) (s : U) (h : i ≠ j) :
    away (c + bump j s) i = away c i + s := by
  simp [away,bump,sum_add_distrib,h.symm]

theorem recover_short (c : I → U) (i : I) (s : U) :
    total (c + bump i s) - away c i = (c + bump i s) i := by
  rw [total_move]
  have he : away c i + c i = total c := sum_erase_add _ _ (mem_univ _)
  rw [← he]
  simp [bump,add_assoc]

end
end
end AsymmetricCovering.Geometry.Tower
