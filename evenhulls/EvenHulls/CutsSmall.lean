module

public import EvenHulls.CloneGrid
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
namespace EvenHulls.Small
open Real

def tri (x : ℝ) : ℝ := 3*x-4*x^3

lemma tri_lip {x y : ℝ} (hx : |x| ≤ 0.55) (hy : |y| ≤ 0.55) :
    |tri x - tri y| ≤ 3*|x-y| := by
  rw [show tri x - tri y = (3-4*(x^2+x*y+y^2))*(x-y) by unfold tri; ring,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hx' := pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hy' := pow_le_pow_left₀ (abs_nonneg y) hy 2
  rw [sq_abs] at hx' hy'
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x-y),sq_nonneg (x+y)]

lemma tri_id (x : ℝ) : sin (3*x) = tri (sin x) := by
  rw [sin_three_mul]
  unfold tri
  ring

def sp (x : ℝ) := tri (tri (x-x^3/6))

lemma small_sin {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 0.175) :
    |sin (9*x) - sp x| ≤ 0.000016 := by
  have hx' : |x| ≤ 0.175 := by rw [abs_of_nonneg hx]; exact hu
  have h := sin_bound (show |x| ≤ 1 by linarith)
  have h5 := pow_le_pow_left₀ (abs_nonneg x) hx' 5
  have h3 := pow_le_pow_left₀ (abs_nonneg x) hx' 3
  rw [abs_of_nonneg hx] at h3
  have ht : |x-x^3/6| ≤ 0.175 := by rw [abs_le]; constructor <;> linarith [pow_nonneg hx 3]
  have hv : |sin x| ≤ 0.176 := by linarith [abs_sub_abs_le_abs_sub (sin x) (x-x^3/6)]
  have hm (z : ℝ) (hz : |z| ≤ 0.176) : |tri z| ≤ 0.55 := by
    unfold tri
    apply le_trans (abs_sub _ _)
    rw [abs_mul,abs_mul,abs_pow]
    norm_num
    linarith [pow_le_pow_left₀ (abs_nonneg z) hz 3]
  rw [show 9*x = 3*(3*x) by ring,tri_id,tri_id,sp]
  exact (tri_lip (hm _ hv) (hm _ (by linarith : |x-x^3/6| ≤ 0.176))).trans
    (by linarith [tri_lip (show |sin x| ≤ 0.55 by linarith) (show |x-x^3/6| ≤ 0.55 by linarith)])

lemma near_sin {x y : ℝ} (h : |x-y| ≤ 0.000002) : |sin x - sin y| ≤ 0.000003 := by
  let z := (x-y)/2
  have hz : |z| ≤ 0.000001 := by
    simp only [z,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    linarith
  have h' := sin_bound (show |z| ≤ 1 by linarith)
  have h₃ := pow_le_pow_left₀ (abs_nonneg z) hz 3
  have h₅ := pow_le_pow_left₀ (abs_nonneg z) hz 5
  rw [← abs_pow] at h₃
  rw [abs_le] at h₃ hz h'
  have hsin : |sin z| ≤ 0.0000015 := by rw [abs_le]; constructor <;> linarith
  rw [sin_sub_sin,abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hsin (by norm_num : (0:ℝ) ≤ 2))
    (abs_cos_le_one _) (abs_nonneg _) (by norm_num)).trans (by norm_num)

def arg (m i : ℕ) : ℝ := (2 * (i:ℝ) + 1) * alpha m

lemma enclose {m i : ℕ} {a : ℤ} (hi : 2*i+1 ≤ m)
    (hc : |10000 * sp ((2*(i:ℝ)+1)*3.141592/(18*m)) - a| ≤ 1) :
    |10000 * sin (arg m i) - a| ≤ 2 := by
  have hm : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hi' : 2*(i:ℝ)+1 ≤ m := by exact_mod_cast hi
  let y := (2*(i:ℝ)+1)*3.141592/(18*m)
  have hy : y ≤ 0.175 := by
    unfold y
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 18*m)]
    linarith
  have hnear : |arg m i - 9*y| ≤ 0.000002 := by
    have he : arg m i - 9*y = (2*(i:ℝ)+1)/(2*m)*(π-3.141592) := by
      unfold arg alpha y
      field_simp
      ring
    rw [he,abs_mul,abs_of_pos (by positivity : 0 < (2*(i:ℝ)+1)/(2*m)),
      abs_of_pos (sub_pos.mpr pi_gt_d6)]
    have hh : (2*(i:ℝ)+1)/(2*m) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    exact (mul_le_of_le_one_left (sub_pos.mpr pi_gt_d6).le hh).trans (by linarith [pi_lt_d6])
  have ht := small_sin (by unfold y; positivity : 0 ≤ y) hy
  have hu := near_sin hnear
  change |10000 * sp y - a| ≤ 1 at hc
  rw [abs_le] at ht hu hc ⊢
  constructor <;> linarith

variable {m : ℕ}

def wave (m i : ℕ) := 10000 * sin (arg m i)

def Table (m : ℕ) (T : ℕ → ℤ) : Prop :=
  ∀ i < 2*m, |wave m i - T i| ≤ 2

theorem table {T : ℕ → ℤ}
    (h₁ : ∀ i, 2*i+1 ≤ m → |10000 * sp ((2*(i:ℝ)+1)*3.141592/(18*m)) - T i| ≤ 1)
    (h₂ : ∀ i : Fin m, T (m-1-i.val) = T i.val)
    (h₃ : ∀ i : Fin m, T (i.val+m) = -T i.val) : Table m T := by
  intro i hi
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have h : ∀ j < m, |wave m j - T j| ≤ 2 := by
    intro j hj
    by_cases hle : 2*j+1 ≤ m
    · exact enclose hle (h₁ _ hle)
    have he : arg m (m-1-j) = π - arg m j := by
      unfold arg alpha
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      field_simp
      ring
    have hh := enclose (m := m) (i := m-1-j) (by omega) (h₁ _ (by omega))
    rw [he, sin_pi_sub, h₂ ⟨j,hj⟩] at hh
    exact hh
  by_cases hl : i < m
  · exact h i hl
  obtain ⟨j,rfl⟩ : ∃ j, i = j+m := ⟨i-m,by omega⟩
  have he : arg m (j+m) = arg m j + π := by
    unfold arg alpha
    rw [Nat.cast_add]
    field_simp
    ring
  have hj : j < m := by omega
  rw [wave,he,sin_add_pi,h₃ ⟨j,hj⟩,Int.cast_neg,mul_neg,neg_sub_neg,abs_sub_comm]
  exact h j hj

def scale (m : ℕ) := 40000 * cos (alpha m)

theorem scale_pos (hm : 4 ≤ m) : 0 < scale m :=
  mul_pos (by norm_num) (alpha_trig hm).2

def ds (m d : ℕ) := wave m d + wave m ((d+2*m-1) % (2*m))

lemma mod_sin (hm : 4 ≤ m) (i : ℕ) (a : ℝ) :
    sin (a + (↑(i % (2*m)):ℝ)*(π/m)) = sin (a + i*(π/m)) := by
  have h : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have he : a + (i:ℝ)*(π/m) = a + (↑(i % (2*m)):ℝ)*(π/m) + ↑(i/(2*m))*(2*π) := by
    have he' := congrArg (fun n : ℕ => (n:ℝ)) (Nat.mod_add_div i (2*m))
    push_cast at he'
    conv_lhs => rw [← he']
    field_simp
    ring
  rw [he,sin_add_nat_mul_two_pi]

lemma ds_eq (hm : 4 ≤ m) (d : ℕ) :
    ds m d = scale m * sin (d*(π/m))/2 := by
  have h : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have he (i : ℕ) : arg m i = alpha m + i*(π/m) := by unfold arg alpha; ring
  have hp : alpha m + ((d+2*m-1:ℕ):ℝ)*(π/m) = d*(π/m)-alpha m + 2*π := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    unfold alpha
    field_simp
    ring
  unfold ds scale wave
  rw [he,he,mod_sin hm,hp,sin_add_two_pi,sin_add,sin_sub]
  ring

end EvenHulls.Small

