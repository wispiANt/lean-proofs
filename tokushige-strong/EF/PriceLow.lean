module

public import EF.Prices

@[expose] public section
open Finset
namespace ThreeWise.Weighted
variable {n m k : ℕ} {G : Fin 3 → Family n} {K : Fin 3 → ℕ} {q α R : ℝ}

theorem first_two (hq : 0 < q) (hn : 5*k ≤ n) (hk : 2 ≤ k) :
    (1+8/9*(odds n k/q))*(bin n k*q^k) ≤ EF.S q n k := by
  have eq : EF.S q n k = EF.S q n (k-1)+bin n k*q^k := by
    simpa only [bin, Nat.sub_add_cancel (by omega : 1 ≤ k)] using
      (EF.Weighted.S_succ (q := q) n (k-1))
  have e : bin n k * (k:ℝ) = bin n (k-1) * (n-(k-1:ℕ) : ℕ) := by
    unfold bin
    exact_mod_cast (by simpa [Nat.sub_add_cancel (show 1 ≤ k by omega)] using
      Nat.choose_succ_right_eq n (k-1) :
      n.choose k*k = n.choose (k-1)*(n-(k-1)))
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one] at e
  have ht : 8 ≤ (n:ℝ)-k := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 8+k ≤ n by omega)
  have h : bin n k * odds n k * (8/9) ≤ bin n (k-1) := by
    unfold odds
    rw [← mul_div_assoc (bin n k) (k:ℝ),div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
    linarith only [e,mul_le_mul_of_nonneg_left ht (bin_pos (show k-1 ≤ n by omega)).le]
  rw [eq,add_mul,one_mul,add_comm]
  apply add_le_add_left _ _
  apply le_trans _ (top_le hq _ _)
  rw [show q^k = q^(k-1)*q by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
  apply le_trans _ (mul_le_mul_of_nonneg_right h (pow_nonneg hq.le (k-1)))
  exact le_of_eq (by field_simp)

private theorem low_scalar {x X : ℝ} (hx : 0 ≤ x) (le : x ≤ X) (ht : X ≤ 1/4)
    (hw : 1 ≤ q) (hm : 2 ≤ (m:ℝ)) (hb : q*((m:ℝ)+2.84*(m-1/3:ℝ))*X ≤ m) :
    1.301*(1-1/(3*m:ℝ))*(q*x) ≤
      0.4999*(1-X/q)*(1-q*x)*(1+8/9*(x/q)) := by
  have hp : (0:ℝ) < m := by linarith
  have hq : 0 < q := by linarith
  have he : X/q ≤ 1/4 := (div_le_iff₀ hq).mpr (by linarith)
  have hy := div_nonneg (hx.trans le) hq.le
  have he' : 11/12 ≤ (1-X/q)*(1+8/9*(X/q)) := by nlinarith
  have pos : 0 ≤ 1-1/(3*m:ℝ) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have u : 2.84*(1-1/(3*m:ℝ))*(q*X) ≤ 1-q*X := by
    apply le_of_mul_le_mul_right _ hp
    have e : (1-1/(3*m:ℝ))*(m:ℝ) = m-1/3 := by field_simp
    linarith only [hb,congrArg (fun z : ℝ => z*(q*X)) e]
  have u' : 0 ≤ 1-q*X := (by have := hx.trans le; positivity :
    0 ≤ 2.84*(1-1/(3*m:ℝ))*(q*X)).trans u
  have mono : (1-q*X)*(1+8/9*(X/q)) ≤ (1-q*x)*(1+8/9*(x/q)) := by
    have h1 : 8/9*(X/q-x/q) ≤ q*(X-x) := by
      rw [← sub_div,← mul_div_assoc,div_le_iff₀ hq]
      linarith only [mul_le_mul_of_nonneg_right (show 8/9 ≤ q^2 by nlinarith) (sub_nonneg.mpr le)]
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left le hq.le)
      (div_le_div_of_nonneg_right le hq.le) (div_nonneg hx hq.le) (mul_nonneg hq.le (hx.trans le))
    linarith only [h1,h2]
  linarith only [mul_le_mul_of_nonneg_left mono (show 0 ≤ 0.4999*(1-X/q) by linarith),
    mul_le_mul_of_nonneg_right he' u',u,u',
    mul_le_mul_of_nonneg_left le (mul_nonneg pos hq.le)]

theorem price_low (H : EF.Weighted.RankData 3 n m q α R) (hw : q ≤ 1.5)
    (hu : EF.UnionBound (∑ j, K j) G)
    (hm : ∀ i, K i ≤ m) (ref : ∀ i, Reflection (G i) (K i)) : Prices q G K := by
  have hq : 0 < q := by linarith [H.hw]
  obtain ⟨h1,h2,h3⟩ := H.sharp_low hw
  have hn : m < n := by have := H.hk;omega
  have h5 (i) : 5*K i ≤ n := (Nat.mul_le_mul_left _ (hm i)).trans h1
  have hp : (2:ℝ) ≤ m := by exact_mod_cast H.hk
  have mp : (0:ℝ) < m := by linarith
  have mp' : 0 < m := by have := H.hk;omega
  let X := odds n m
  have hx := odds_pos hn mp'
  have ht : X ≤ 1/4 := odds_le h1 mp'
  have np : 0 < (n:ℝ)-m := sub_pos.mpr (by exact_mod_cast hn)
  have eq : X*((n:ℝ)-m) = m := div_mul_cancel₀ _ np.ne'
  have hb : q*((m:ℝ)+2.84*(m-1/3:ℝ))*X ≤ m := by
    unfold X odds
    rw [← mul_div_assoc,div_le_iff₀ np]
    linarith only [mul_le_mul_of_nonneg_right h3.le mp.le]
  let c := 0.4999*(1-X/q)
  have he : X/q ≤ 1/4 := (div_le_iff₀ hq).mpr (by linarith [H.hw])
  have cp : 0 ≤ c := by unfold c;linarith
  apply prices hq hn hm ref hx.le eq.ge cp (by unfold c;norm_num;linarith)
  intro i hk hd
  let k := K i
  have kn : k < n := (hm i).trans_lt hn
  have kp : (1:ℝ) < k := by exact_mod_cast (show 1 < k from hk)
  have le : odds n k ≤ X := odds_mono (hm i) hn
  have xp := odds_pos kn (by omega)
  have lt : q*odds n k < 1 := by linarith [mul_le_mul hw (le.trans ht) xp.le (by norm_num)]
  have h4 : (q+odds n k)^3*odds n k ≤ 1 := by
    have a : (q+1/4)^3*X ≤ 1 := by
      unfold X odds
      rw [← mul_div_assoc,div_le_one np];linarith
    exact le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity)
      (add_le_add_right (le.trans ht) q) _) le xp.le (by positivity)) a
  have st := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq.le
    (le_add_of_nonneg_right xp.le) 3) xp.le).trans h4
  let C := 1.301*(1-1/(3*m:ℝ))
  have cc : 0 < correction k := div_pos (sub_pos.mpr kp) (by linarith)
  have pos : 0 ≤ 1-1/(3*m:ℝ) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have hC : 0 ≤ C := by unfold C;positivity
  have first : correction k*(11/5) ≤ C^3 := by
    have hle : correction k ≤ 1-1/(m:ℝ) := by
      unfold correction
      rw [div_le_iff₀ (by linarith),sub_mul,div_mul_eq_mul_div,one_mul]
      have := (div_le_one mp).mpr (show (k:ℝ) ≤ m by exact_mod_cast hm i)
      linarith
    have h := one_add_mul_sub_le_pow (a := 1-1/(3*m:ℝ)) (by linarith) 3
    push_cast at h
    have e : 1/(m:ℝ) = 3*(1/(3*m:ℝ)) := by field_simp
    unfold C
    rw [mul_pow]
    linarith only [h,hle,e,cc]
  have next := (mul_le_mul_of_nonneg_right h4 (show 0 ≤ correction k*(11/5) by positivity))
  rw [one_mul] at next
  exact pay hq hd cp lt (cubic H.hw kn hk (ref i) (three_control hu h5 i).1 hd
    (by norm_num) hC lt st first (next.trans first)) (first_two hq (h5 i) hk)
    (low_scalar xp.le le ht H.hw hp hb)
end ThreeWise.Weighted
