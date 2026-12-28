module

public import Joined.TripleDrawEstimate

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

private theorem regression (x d a b y E : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (he : y*b = a) (hx : |x-a| ≤ E) (hd : |d-b| ≤ 3*E) :
    |x-y*d| ≤ 4*E := by
  rw [show x-y*d = (x-a)-y*(d-b) by rw [← he]; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hy]
  linarith [mul_le_of_le_one_left (abs_nonneg (d-b)) hy']

def TripleGroupSize (n k l : ℕ) (r t P C m : ℝ) : Prop :=
  (n:ℝ) = r*t ∧ (↑(4:ℕ) : ℝ) ≤ r ∧ 1 ≤ C ∧ (↑(8:ℕ) : ℝ)*C ≤ P ∧ P ≤ t ∧ P^2 ≤ C*t ∧
  |(k:ℝ)-m*t| ≤ C/P*t ∧ |(l:ℝ)-t| ≤ C/P*t

theorem triple_group_sizes (n k l : ℕ) (r t P C m : ℝ) (hm : 1 ≤ m) (hm' : m ≤ 2)
    (hg : TripleGroupSize n k l r t P C m) (i : ℤ) (hi : |(i:ℝ)| ≤ t/4) :
    let e := P/P^2 + (1/P+(1+i.natAbs)/P^2)*P/P
    TripleDrawSize n ((k:ℤ)+l+i).toNat k t P m (m/(m+1)) (C*e) ∧
    TripleDrawSize n (n-k) l t P 1 (1/(r-m)) (C/P) ∧
    TripleDrawSize n (n-l) k t P m (m/(r-1)) (C/P) := by
  intro e
  simp only [TripleGroupSize,Nat.cast_ofNat] at hg
  obtain ⟨hn,hr,hC,hp,hpt,hpt',hx,hy⟩ := hg
  have hP : 0 < P := by linarith
  have ht : 0 < t := by linarith
  have hc : 0 < C := by linarith
  have hN : 4*t ≤ (n:ℝ) := by rw [hn]; gcongr
  have hmt : t ≤ m*t := le_mul_of_one_le_left ht.le hm
  have hmt' := mul_le_mul_of_nonneg_right hm' ht.le
  have hδ : C/P*t ≤ t/8 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hP]
    nlinarith
  have hk := abs_le.mp hx
  have hl := abs_le.mp hy
  have hi' := abs_le.mp hi
  have hd : k ≤ ((k:ℤ)+l+i).toNat := by
    have hh : (0:ℝ) ≤ l+i := by linarith
    have : (0:ℤ) ≤ l+i := by exact_mod_cast hh
    omega
  have h₀ : 0 ≤ (k:ℤ)+l+i := by
    have : (0:ℝ) ≤ k+l+i := by linarith
    exact_mod_cast this
  have hD : (((k:ℤ)+l+i).toNat:ℝ) = k+l+(i:ℝ) := by exact_mod_cast Int.toNat_of_nonneg h₀
  have hk₀ : k+l ≤ n := by exact_mod_cast (show (k:ℝ)+l ≤ n by linarith)
  have he : e = 2/P+(1+|(i:ℝ)|)/P^2 := by
    unfold e
    rw [Nat.cast_natAbs,Int.cast_abs]
    field_simp
    <;> ring
  have hδ' : C/P*t ≤ C*e*t := by
    rw [he,div_eq_mul_inv C]
    have h : P⁻¹ ≤ 2/P+(1+|(i:ℝ)|)/P^2 := by
      rw [div_eq_mul_inv (2:ℝ)]
      linarith [inv_pos.mpr hP,show 0 ≤ (1+|(i:ℝ)|)/P^2 by positivity]
    gcongr
  have hδ'' : |(i:ℝ)| ≤ C*e*t := by
    rw [he,mul_add,add_mul]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hpt' (abs_nonneg (i:ℝ)),mul_pos hc ht]
  have h₁ : 0 < r-m := by linarith
  have h₂ : 0 < r-1 := by linarith
  have h₃ : 0 < m+1 := by linarith
  simp only [TripleDrawSize,Nat.cast_ofNat]
  refine ⟨⟨hd,?_,by linarith,hpt,?_,by linarith,Or.inl ?_,hx.trans hδ',?_⟩,?_,?_⟩
  · exact_mod_cast (show (((k:ℤ)+l+i).toNat:ℝ) ≤ n by rw [hD]; linarith)
  · rw [hD]; linarith
  · rw [hD]; linarith
  · rw [hD,mul_assoc]
    apply regression _ _ (m*t) ((m+1)*t) _ _ (by positivity) ((div_le_one h₃).mpr (by linarith))
      (by field_simp) (hx.trans hδ')
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hδ'']
  · have hnk : k ≤ n := by omega
    have hnk' : ((n-k:ℕ):ℝ) = n-(k:ℝ) := Nat.cast_sub hnk
    refine ⟨by omega,by omega,by linarith,hpt,by linarith,by linarith,Or.inr (by linarith),
      by simpa using hy,?_⟩
    rw [hnk',hn,mul_assoc]
    apply regression _ _ t ((r-m)*t) _ _ (by positivity) ((div_le_one h₁).mpr (by linarith))
      (by field_simp) hy
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ C/P*t by positivity]
  · have hnl : l ≤ n := by omega
    have hnl' : ((n-l:ℕ):ℝ) = n-(l:ℝ) := Nat.cast_sub hnl
    refine ⟨by omega,by omega,by linarith,hpt,by linarith,by linarith,Or.inr (by linarith),hx,?_⟩
    rw [hnl',hn,mul_assoc]
    apply regression _ _ (m*t) ((r-1)*t) _ _ (by positivity) ((div_le_one h₂).mpr (by linarith))
      (by field_simp) hx
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ C/P*t by positivity]

end Window.Pairs
