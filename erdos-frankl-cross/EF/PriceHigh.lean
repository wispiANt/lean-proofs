module

public import EF.Prices

@[expose] public section
open Finset
namespace ThreeWise.Weighted
variable {n m : ℕ} {G : Fin 3 → Family n} {K : Fin 3 → ℕ} {q α R : ℝ}

theorem price_high (H : EF.Weighted.RankData 3 n m q α R) (hw : 1.5 ≤ q)
    (hu : EF.UnionBound (∑ j, K j) G)
    (hm : ∀ i, K i ≤ m) (ref : ∀ i, Reflection (G i) (K i)) : Prices q G K := by
  have hq : 0 < q := by linarith
  obtain ⟨h1,h2,h3⟩ := H.high hw
  have h4 : 34*m ≤ 5*n := by exact_mod_cast (show 34*(m:ℝ) ≤ 5*n by linarith)
  have hn : m < n := by have := H.hk;omega
  have h5 (i) : 34*K i ≤ 5*n := (Nat.mul_le_mul_left 34 (hm i)).trans h4
  have h6 (i) : 5*K i ≤ n := by have := hm i;omega
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by have := H.hk;omega)
  have he : (m:ℝ) ≤ 0.18*((n:ℝ)-m) := by linarith
  have hy : 0.18/q ≤ 0.12 := (div_le_iff₀ hq).mpr (by linarith)
  apply prices hq hn hm ref (x := 0.18) (by norm_num) he (c := 0.4) (by norm_num)
    (by norm_num;linarith)
  intro i hk hd
  have kn := (hm i).trans_lt hn
  have np : 0 < (n:ℝ)-m := sub_pos.mpr (by exact_mod_cast hn)
  have le := odds_mono (hm i) hn
  have hx := le.trans ((div_le_iff₀ np).mpr he)
  have ht : q*odds n (K i) ≤ 0.27 := by
    apply (mul_le_mul_of_nonneg_left le hq.le).trans
    rw [odds,← mul_div_assoc,div_le_iff₀ np]
    exact h2.le
  have st : q^2*odds n (K i) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left le (sq_nonneg q)).trans
    rw [odds,← mul_div_assoc,div_le_one np]
    linarith
  have ctl := (three_control hu h6 i).2 h5
  exact pay_one hq hd (by norm_num) (by linarith) (quartic H.hw kn hk (ref i) ctl hd ht st hx
    ((div_le_div_of_nonneg_right hx hq.le).trans hy)) (by linarith)
end ThreeWise.Weighted
