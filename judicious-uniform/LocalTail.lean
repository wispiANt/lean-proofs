module

public import MiddleCertificate

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Reduced.Fr Finset
namespace AllColours.Bounded

noncomputable def decay (j : ℕ) : ℝ := (1/2 : ℝ)^j
lemma decay_nn (j : ℕ) : 0 ≤ decay j := by unfold decay; positivity

lemma decay_sum (n : ℕ) : ∑ j ∈ range n, decay j ≤ 2 := by
  have h (m : ℕ) : (∑ j ∈ range m, decay j) + 2*decay m = 2 := by
    induction m with
    | zero => norm_num [decay]
    | succ m ih =>
      rw [sum_range_succ,show decay (m+1) = decay m*(1/2) from pow_succ _ _]
      linarith
  linarith [decay_nn n,h n]

def mass12 (z : Fr) := (z.pow 12).div (nat (Nat.factorial 12))

lemma decay_prob {n : ℕ} {x : ℝ} {z : Fr} (hx : x ∈ Icc (0:ℝ) 1)
    (hz : n*x ≤ z.val) (hu : z.val ≤ 5) (j : ℕ) :
    Large.prob n (12+j) x ≤ (mass12 z).val * decay j := by
  have h0 := hx.1
  have hm := pow_le_one₀ (sub_nonneg.mpr hx.2) (sub_le_self 1 h0) (n := n-(12+j))
  rw [Large.prob]
  apply (mul_le_mul (mul_le_of_le_one_right (pow_nonneg h0 (12+j)) hm)
    (Nat.choose_le_pow_div (12+j) n) (by positivity) (by positivity)).trans
  rw [← mul_div_assoc,← mul_pow,mul_comm x]
  apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hz _) (by positivity)).trans
  clear hm
  induction j with
  | zero => simp [mass12,decay]
  | succ j ih =>
    have h := Nat.factorial_pos (12+j)
    have h1 := z.nn
    have hj : z.val/(↑(12+j+1:ℕ):ℝ) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]
      push_cast
      linarith
    rw [← Nat.add_assoc,Nat.factorial_succ,pow_succ,Nat.cast_mul,mul_comm (↑(12+j+1:ℕ):ℝ),
      ← div_mul_div_comm,show decay (j+1) = decay j*(1/2) from pow_succ _ _,← mul_assoc]
    exact mul_le_mul ih hj (by positivity) (mul_nonneg (Fr.nn _) (decay_nn _))

namespace Costs
def tailScale (c : Costs) (h : ℕ) := ((nat h).mul c.hi).lo (nat 5)

def small (c : Costs) (h k : ℕ) (E L : Fr) :=
  let m := mass12 (c.tailScale h)
  ((c.B.mul (nat k)).mul m).le E && (c.late.mul m).le L

variable {r h : ℕ} {a b d w v : ℝ} {P : Data r a b d w} {c : Costs} {R : ℝ → ℝ}

lemma local_prob (e : c.Covers P R v) (hu : r-1 ≤ h) (hs : (r:ℝ)*eta P.clock v ≤ 5)
    (j : ℕ) (x : ℝ) (hx : x ∈ Icc 0 (eta P.clock v)) :
    Large.prob (r-1-1) (12+j) x ≤ (mass12 (c.tailScale h)).val * decay j := by
  apply decay_prob ⟨hx.1,hx.2.trans (e.hi.trans e.one)⟩
  · rw [tailScale,vlo,vmul,vnat,vnat,Nat.cast_ofNat]
    exact le_min (mul_le_mul (Nat.cast_le.mpr (by omega)) (hx.2.trans e.hi) hx.1 (by positivity))
      ((mul_le_mul (Nat.cast_le.mpr (by omega)) hx.2 hx.1 (by positivity)).trans hs)
  rw [tailScale,vlo,vnat,Nat.cast_ofNat]
  exact min_le_right _ _

end Costs
end AllColours.Bounded
