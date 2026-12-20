module
public import Multipartite.Slack
@[expose] public section
namespace Gap.Construction

structure Integers (d D Q T : ℕ) where
  m : ℕ
  P : ℕ
  a : ℕ
  B : ℕ
  c : ℕ
  s : ℕ
  n : ℕ
  g : ℕ
  hm : 0 < m
  hmP : m ≤ P
  hP : P ≤ 2*m
  hB : 0 < B
  hBm : B ≤ m
  hn : 0 < n
  hc : 0 < c
  hg : 0 < g
  floor : (P:ℝ) = (2-(d:ℝ)⁻¹)*m
  cut : (c:ℝ) = (d:ℝ)⁻¹*m/2
  mark : (s:ℝ) = 3*(d:ℝ)⁻¹*m/4
  size : (g:ℝ) = (2-4*(d:ℝ)⁻¹)*m*Q
  buckets : a*D = B
  load : (m:ℝ)*Q/D ≤ (a:ℝ)*T
  mean : (m:ℝ)*Q/B = (T:ℝ)/(1+8*(d:ℝ)⁻¹)
  ratio : ((n:ℝ)/((1-(d:ℝ)⁻¹)*T))/g < 1
  budget : (2-30*(d:ℝ)⁻¹)*((B*T^2+P*Q*3:ℕ):ℝ) ≤ n

private theorem budget_aux {d T : ℝ} (hd : 100 ≤ d) (ht : 10*d ≤ T) :
    (2-30*d⁻¹)*(4*(d+8)*T+(8*d-4)*3) ≤ (8*d-40)*T := by
  have hd' : 0 < d := by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left ht hd'.le]

theorem integers {d D Q T : ℕ} (hd : 100 ≤ d) (hD : 0 < D) (hQ : 0 < Q)
    (ht : 2*Q ≤ T) (ht' : 10*d ≤ T) : Nonempty (Integers d D Q T) := by
  have hd0 : 0 < d := by omega
  have hT : 0 < T := by omega
  have hd' : (100:ℝ) ≤ d := by exact_mod_cast hd
  have hn : 0 < 8*d-40 := by omega
  have hg : 0 < 8*d-16 := by omega
  refine ⟨⟨4*d*T*D,(8*d-4)*T*D,4*(d+8)*Q,4*(d+8)*Q*D,2*T*D,3*T*D,
    (8*d-40)*T*D*Q*T,(8*d-16)*T*D*Q,by positivity,?_,?_,by positivity,?_,
    by positivity,by positivity,by positivity,?_,?_,?_,?_,rfl,?_,?_,?_,?_⟩⟩
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  · rw [← mul_assoc 2, ← mul_assoc 2]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  · apply Nat.mul_le_mul_right
    calc
      _ ≤ 4*d*2*Q := Nat.mul_le_mul_right _ (by omega)
      _ = 4*d*(2*Q) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ht
  · push_cast [Nat.cast_sub (show 4 ≤ 8*d by omega)]
    field_simp
    ring
  · push_cast
    field_simp
    ring
  · push_cast
    field_simp
  · push_cast [Nat.cast_sub (show 16 ≤ 8*d by omega)]
    field_simp
    ring
  · push_cast
    field_simp
    linarith
  · push_cast
    field_simp
  · have htau : 0 < (1-(d:ℝ)⁻¹)*T := by
      apply mul_pos _ (by positivity)
      exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
    rw [div_lt_iff₀ (by positivity), one_mul, div_lt_iff₀ htau]
    push_cast [Nat.cast_sub (show 16 ≤ 8*d by omega),Nat.cast_sub (show 40 ≤ 8*d by omega)]
    field_simp
    linarith
  · push_cast [Nat.cast_sub (show 4 ≤ 8*d by omega)]
    have hh := mul_le_mul_of_nonneg_right
      (budget_aux (T := (T:ℝ)) hd' (by exact_mod_cast ht'))
      (show (0:ℝ) ≤ T*(D:ℝ)*Q by positivity)
    rw [Nat.cast_sub (show 40 ≤ 8*d by omega)]
    push_cast
    linarith
end Gap.Construction
