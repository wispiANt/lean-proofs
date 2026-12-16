module

public import KLM.Weighted

@[expose] public section

noncomputable section
namespace KLM
variable {G : Type} [Fintype G] [AddCommGroup G]

def U (f : G → ℚ) (s : G) := avg fun x => f x * f (s-x)
def R (f : G → ℚ) (t : G) := avg fun z => f z * f (t+z)
def mix (w u : G → ℚ) (s : G) := avg fun t => w t * u (s-t)
def mass (f : G → ℚ) := avg fun t => R f t ^ 5
def groupAvg (f : G → ℚ) := mix (fun t => R f t ^ 5) (U f)

lemma mean_mix (w u : G → ℚ) : avg (mix w u) = avg w * avg u := by
  unfold mix
  rw [avg_comm]
  have aux (t : G) : avg (fun s => u (s-t)) = avg u := avg_equiv (Equiv.subRight t) u
  simp_rw [avg_left,aux,avg_right]

lemma mean_R (f : G → ℚ) : avg (R f) = avg f * avg f := by
  unfold R
  rw [avg_comm]
  have aux (z : G) : avg (fun t => f (t+z)) = avg f := avg_equiv (Equiv.addRight z) f
  simp_rw [avg_left,aux,avg_right]

lemma square_avg {I : Type} [Fintype I] (f : I → ℚ) :
    avg f ^ 2 = avg (fun x => avg (fun y => f x * f y)) := by
  simp_rw [avg_left,avg_right,sq]

lemma energy_eq (f : G → ℚ) : energy (U f) = energy (R f) := by
  have aux (x y : G) : avg (fun s => f x * f (s-x) * (f y * f (s-y))) =
      f x * f y * R f (x-y) := by
    rw [← shift _ x]
    unfold R
    rw [← avg_left]
    apply avg_congr; intro z
    rw [add_sub_cancel_left,show x+z-y = x-y+z by abel]
    ring
  have second (y : G) : avg (fun x => f x * f y * R f (x-y)) =
      avg (fun t => f y * f (t+y) * R f t) := by
    rw [← shift _ y]
    apply avg_congr; intro t
    rw [add_sub_cancel_left,add_comm y t]; ring
  unfold energy U
  simp_rw [square_avg]
  rw [avg_comm]
  conv => lhs; arg 1; ext x; rw [avg_comm]
  simp_rw [aux]
  rw [avg_comm (fun x y => f x * f y * R f (x-y))]
  simp_rw [second]
  rw [avg_comm]
  apply avg_congr; intro t
  rw [avg_right]
  exact (sq _).symm

omit [AddCommGroup G] in
lemma jensen (w u : G → ℚ) (hw : ∀ i, 0 ≤ w i) (hm : avg w = 1) :
    avg (fun i => w i * u i) ^ 2 ≤ avg (fun i => w i * u i ^ 2) := by
  let b := avg (fun i => w i * u i)
  have h := avg_nn (f := fun i => w i * u i^2 - 2*b*(w i*u i) + b^2*w i)
    (fun i => by nlinarith only [mul_nonneg (hw i) (sq_nonneg (u i-b))])
  rw [avg_add,avg_sub,avg_left (2*b),avg_left (b^2),hm] at h
  unfold b at h
  linarith

lemma mix_bound (w u : G → ℚ) (hw : ∀ i, 0 ≤ w i) (hm : avg w = 1) :
    energy (mix w u) ≤ energy u := by
  refine (avg_mono fun s => jensen w (fun t => u (s-t)) hw hm).trans_eq ?_
  change avg (mix w (fun i => u i ^ 2)) = energy u
  rw [mean_mix,hm,one_mul]; rfl

variable [Module F G]

theorem group_bound (f : G → ℚ) (hf : ∀ i, 0 ≤ f i) (hm : avg f = 1) :
    1 ≤ triples (groupAvg f) := by
  have rn (i) : 0 ≤ R f i := avg_nn fun _ => mul_nonneg (hf _) (hf _)
  have rm : avg (R f) = 1 := by rw [mean_R,hm,one_mul]
  have em := unit_energy rm
  have big : energy (R f)^4 ≤ mass f := by
    have h := jensen (R f) (R f) rn rm
    simp only [← sq] at h
    have h' := jensen (R f) (fun i => R f i ^ 2) rn rm
    simp_rw [show ∀ i, R f i * (R f i ^ 2)^2 = R f i ^ 5 from fun i => by ring] at h'
    rw [show 4 = 2*2 by rfl,pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) h 2).trans h'
  have pos : 0 < mass f := zero_lt_one.trans_le ((one_le_pow₀ em).trans big)
  let w t := (mass f)⁻¹ * R f t ^ 5
  have wn (i) : 0 ≤ w i := mul_nonneg (by positivity) (pow_nonneg (rn i) _)
  have wm : avg w = 1 := by
    unfold w; rw [avg_left]; exact inv_mul_cancel₀ pos.ne'
  let h := mix w (U f)
  have hn (s) : 0 ≤ h s := avg_nn fun t =>
    mul_nonneg (wn _) (avg_nn fun x => mul_nonneg (hf _) (hf _))
  have mean : avg h = 1 := by
    change avg (mix w (mix f f)) = 1
    rw [mean_mix,mean_mix,wm,hm,one_mul,one_mul]
  have eb : energy h ≤ energy (R f) := (mix_bound w _ wn wm).trans_eq (energy_eq f)
  have le : energy h ^ 11 ≤ mass f ^ 3 := by
    calc
      _ ≤ energy (R f)^11 := pow_le_pow_left₀ (zero_le_one.trans (unit_energy mean)) eb _
      _ ≤ energy (R f)^(4*3) := pow_le_pow_right₀ em (by decide)
      _ = _ := pow_mul _ _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) big _
  have eq : groupAvg f = fun i => mass f * h i := by
    funext i
    unfold h groupAvg mix w
    rw [← avg_left]
    apply avg_congr; intro t
    field_simp
  rw [eq,triples_scale,mul_comm]
  exact (weighted h hn mean).trans (mul_le_mul_of_nonneg_left le (triples_nn hn))

end KLM
