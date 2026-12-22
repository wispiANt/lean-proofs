module
public import FirstFailure.Limit
public import FirstFailure.Count

@[expose] public section

/-! From pattern probabilities to counts on every admissible layer. -/
open Real Filter Finset
open scoped Topology
noncomputable section
namespace FirstFailure

lemma patternNat {n k d i : ℕ} (hk : k ≤ n) (hd : d ≤ k) (hi : i ≤ d) (hm : i ≤ n-k) :
    (n-d).choose (n-k-i) * n.descFactorial d =
    n.choose k * k.descFactorial (d-i) * (n-k).descFactorial i := by
  have q : n-k-i ≤ n-d := by omega
  have e : n-d-(n-k-i) = k-(d-i) := by omega
  have a := Nat.choose_mul_factorial_mul_factorial q
  rw [e] at a
  apply Nat.eq_of_mul_eq_mul_left (show 0 < (n-k-i).factorial * (k-(d-i)).factorial by positivity)
  calc
    _ = ((n-d).choose (n-k-i)*(n-k-i).factorial*(k-(d-i)).factorial) *
        n.descFactorial d := by ac_rfl
    _ = n.factorial := by rw [a, Nat.factorial_mul_descFactorial (hd.trans hk)]
    _ = n.choose k * ((k-(d-i)).factorial*k.descFactorial (d-i)) *
        ((n-k-i).factorial*(n-k).descFactorial i) := by
      rw [Nat.factorial_mul_descFactorial (show d-i ≤ k by omega),
        Nat.factorial_mul_descFactorial hm, Nat.choose_mul_factorial_mul_factorial hk]
    _ = _ := by ac_rfl

def model (r t s : ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  let d := t+r*s
  ∑ i ∈ range (s+1), (d.choose i : ℝ) *
    (falling (fun m => ⌊p*m⌋₊) (d-i) n * falling (fun m => ⌊(1-p)*m⌋₊) i n /
      falling id d n)

lemma modelLimit (r t s : ℕ) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    Tendsto (model r t s p) atTop (𝓝 (W r t s p)) := by
  have e : Scaled id 1 := by
    unfold Scaled
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_self (by positivity : (n : ℝ) ≠ 0)).symm
  unfold model W
  apply tendsto_finsetSum
  intro i _
  have hq := sub_pos.mpr hp'
  have h := ((fallingLimit (floorScaled hp.le) hp (t+r*s-i)).mul
    (fallingLimit (floorScaled hq.le) hq i)).div (fallingLimit e one_pos (t+r*s)) (by simp)
  rw [one_pow,div_one,mul_comm (p^_)] at h
  rw [mul_assoc]
  exact h.const_mul _

lemma modelEq {n k r t s : ℕ} {p : ℝ} (hn : 0 < n) (hk : k ≤ n) (hd : t+r*s ≤ k)
    (hs : s ≤ t+r*s) (hm : s ≤ n-k) (he : (k : ℝ) = p*n) :
    model r t s p n = ((B n k r t s).card : ℝ) / n.choose k := by
  have hq : (1-p)*n = ((n-k : ℕ) : ℝ) := by rw [Nat.cast_sub hk,he]; ring
  rw [count_B hk (hd.trans hk) hm, Nat.cast_sum, sum_div]
  unfold model
  apply sum_congr rfl
  intro i hi
  have h : i ≤ s := Nat.le_of_lt_succ (mem_range.mp hi)
  let d := t+r*s
  have hid : i ≤ d := h.trans hs
  have hdn : d ≤ n := hd.trans hk
  have hc : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have hf : (0 : ℝ) < n.descFactorial d := by exact_mod_cast Nat.descFactorial_pos.mpr hdn
  have eq := congrArg (fun j : ℕ => (j : ℝ)) (patternNat hk hd hid (h.trans hm))
  push_cast at eq
  simp only [falling, ← he, hq, Nat.floor_natCast, id_eq, Nat.cast_mul]
  change (d.choose i : ℝ) * _ = _
  rw [div_mul_div_comm, ← pow_add, Nat.sub_add_cancel hid]
  dsimp [d] at *
  field_simp
  linear_combination -((t+r*s).choose i : ℝ)*eq

lemma starCount {n k t : ℕ} (r : ℕ) (hk : k ≤ n) (ht : t ≤ k) :
    (B n k r t 0).card = (n-t).choose (k-t) := by
  rw [count_B hk (by simpa using ht.trans hk) (Nat.zero_le _)]
  simp
  rw [← Nat.choose_symm (show n-k ≤ n-t by omega), show n-t-(n-k) = k-t by omega]

lemma unbounded {p : ℚ} (hp : 0 < p) (hp' : p < 1) (M : ℕ) :
    ∃ n k : ℕ, M ≤ n ∧ p.den ∣ n ∧ k ≤ n ∧ (k : ℚ) = p*n := by
  have h : (0 : ℚ) < p.num := by
    rw [← Rat.den_mul_eq_num]
    exact mul_pos (by exact_mod_cast p.den_pos) hp
  have hn : 0 ≤ p.num := by exact_mod_cast h.le
  have he : (p.num.toNat : ℚ) = p*p.den := by
    rw [mul_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, Int.toNat_of_nonneg hn]
  refine ⟨p.den*M,p.num.toNat*M,Nat.le_mul_of_pos_left M p.den_pos,dvd_mul_right _ _,?_,?_⟩
  · apply Nat.mul_le_mul_right
    have h' : (p.num.toNat : ℚ) ≤ p.den := by
      rw [he]
      exact mul_le_of_le_one_left (by positivity) hp'.le
    exact_mod_cast h'
  push_cast
  rw [he,mul_assoc]

lemma slack {n k r t : ℕ} {p : ℝ} (hr : 3 ≤ r) (ht : t ≤ k) (hk : k ≤ n)
    (he : (k : ℝ) = p*n) (hc : 0 < (r : ℝ)*(1-p)-1) (hn : 0 < n) :
    (r-1)*(n-k) > k-t ∧
    ((r : ℝ)-1)*(n-k : ℝ) - (k-t : ℝ) = (r*(1-p)-1)*n+t := by
  have eq : ((r : ℝ)-1)*(n-k : ℝ) - (k-t : ℝ) = (r*(1-p)-1)*n+t := by rw [he]; ring
  refine ⟨?_,eq⟩
  have h : ((k-t : ℕ) : ℝ) < (((r-1)*(n-k) : ℕ) : ℝ) := by
    rw [Nat.cast_sub ht, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_sub (by omega : 1 ≤ r),
      Nat.cast_one, ← sub_pos, eq]
    positivity
  exact_mod_cast h

theorem eventualLayer {r t h : ℕ} {p : ℚ} (hr : 3 ≤ r) (hp : 0 < (p : ℝ))
    (hp' : (p : ℝ) < 1) (hc : 0 < (r : ℝ)*(1-(p : ℝ))-1)
    (hw : Wins h (fun s => W r t s p)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, k ≤ n → (k : ℚ) = p*n → Layer h r t p n k := by
  have e := winsEventually (fun s => model r t s p) (fun s => modelLimit r t s hp hp') hw
  have hf := (grows (floorScaled hp.le) hp).eventually (eventually_ge_atTop (t+r*h))
  have hq := sub_pos.mpr hp'
  have hg := (grows (floorScaled hq.le) hq).eventually (eventually_ge_atTop h)
  apply eventually_atTop.1
  filter_upwards [e,hf,hg,eventually_gt_atTop 0] with n w f g hn
  intro k hk he
  have he' : (k : ℝ) = (p : ℝ)*n := by exact_mod_cast congrArg (fun z : ℚ => (z : ℝ)) he
  have he'' : (1-(p : ℝ))*n = ((n-k : ℕ) : ℝ) := by rw [Nat.cast_sub hk,he']; ring
  change t+r*h ≤ ⌊(p : ℝ)*n⌋₊ at f
  change h ≤ ⌊(1-(p : ℝ))*n⌋₊ at g
  rw [← he', Nat.floor_natCast] at f
  rw [he'', Nat.floor_natCast] at g
  have hd := f.trans hk
  have ht : t ≤ k := by omega
  have eq (s : ℕ) (hs : s ≤ h) : model r t s p n = ((B n k r t s).card : ℝ)/n.choose k :=
    modelEq hn hk ((Nat.add_le_add_left (Nat.mul_le_mul_left r hs) t).trans f)
      (le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < r)) (Nat.le_add_left _ _)) (hs.trans g) he'
  have comp (i j : ℕ) (hi : i ≤ h) (hj : j ≤ h) (hij : model r t i p n < model r t j p n) :
      (B n k r t i).card < (B n k r t j).card := by
    rw [eq i hi,eq j hj,div_lt_div_iff_of_pos_right (by exact_mod_cast Nat.choose_pos hk)] at hij
    exact_mod_cast hij
  exact ⟨hd,ht,starCount r hk ht,fun s hs sh => comp s 0 sh.le (Nat.zero_le _) (w.1 s hs sh),
    comp 0 h (Nat.zero_le _) le_rfl w.2,uniform_B,wise_B hd,slack hr ht hk he' hc hn⟩

end FirstFailure
