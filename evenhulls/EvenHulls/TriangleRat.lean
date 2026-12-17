module
public import EvenHulls.TriangleFinite

@[expose] public section
noncomputable section
namespace EvenHulls.Triangle.Approx
open Real

def num (x y z : ℤ) := 300*x*y^4 - 50*x^3*y^2 + z*x^5
def den (y : ℤ) := 300*y^5
def step (x y : ℤ) := 3*x*y^2 - 4*x^3
def approxNum (x y z : ℤ) :=
  let d := den y
  step (step (step (num x y z) d) (d^3)) (d^9)
def approxDen (y : ℤ) := den y ^ 27
def ax (k p : ℕ) : ℤ := (k:ℤ)*p
def ay (m : ℕ) : ℤ := 540000000*m

lemma step_eq (x y : ℤ) : (step x y:ℝ)/(y:ℝ)^3 = triple ((x:ℝ)/y) := by
  by_cases h : (y:ℝ) = 0
  · simp [h,triple]
  unfold step triple
  push_cast
  field_simp

lemma approx_eq (x y z : ℤ) :
    (approxNum x y z:ℝ)/(approxDen y:ℝ) =
    triple (triple (triple ((num x y z:ℝ)/(den y:ℝ)))) := by
  unfold approxNum approxDen
  dsimp only
  rw [Int.cast_pow,show (den y:ℝ)^27 = ((den y:ℝ)^9)^3 by ring,← Int.cast_pow,step_eq]
  rw [Int.cast_pow,show (den y:ℝ)^9 = ((den y:ℝ)^3)^3 by ring,← Int.cast_pow,step_eq]
  rw [Int.cast_pow,step_eq]

lemma num_eq {m : ℕ} (hm : 0 < m) (k p : ℕ) (z : ℤ) :
    (num (ax k p) (ay m) z:ℝ)/(den (ay m):ℝ) =
    let x := (k:ℝ)*((p/10000000:ℝ)/(2*m))/27
    x-x^3/6+z*x^5/300 := by
  unfold num ax ay den
  dsimp
  push_cast
  field_simp
  ring

lemma approx_check {m k : ℕ} {l u : ℤ} (hm : 0 < m)
    (hd : k * (3.1415927/(2*m:ℝ)) ≤ 1.5)
    (hl : l*approxDen (ay m) ≤ 1000000 * approxNum (ax k 31415926) (ay m) (-3))
    (hu : 1000000 * approxNum (ax k 31415927) (ay m) 3 ≤ u*approxDen (ay m)) :
    (l:ℝ)/1000000 ≤ wave m k ∧ wave m k ≤ (u:ℝ)/1000000 := by
  have hp : 0 < (approxDen (ay m):ℝ) := by unfold approxDen ay den; positivity
  apply sin_grid hm hd
  · have h : (l:ℝ)/1000000 ≤ (approxNum (ax k 31415926) (ay m) (-3):ℝ)/(approxDen (ay m):ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hp,mul_comm _ (1000000:ℝ)]
      exact_mod_cast hl
    rw [approx_eq,num_eq hm] at h
    apply h.trans_eq
    unfold lower lo
    congr 3
    push_cast
    ring
  have h : (approxNum (ax k 31415927) (ay m) 3:ℝ)/(approxDen (ay m):ℝ) ≤ (u:ℝ)/1000000 := by
    rw [div_le_div_iff₀ hp (by norm_num),mul_comm _ (1000000:ℝ)]
    exact_mod_cast hu
  rw [approx_eq,num_eq hm] at h
  apply le_trans _ h
  unfold upper hi
  apply le_of_eq
  congr 3
  push_cast
  ring

end EvenHulls.Triangle.Approx
