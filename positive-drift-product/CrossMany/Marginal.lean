module
public import CrossMany.Contraction
public import Unequal.Main
@[expose] public section
noncomputable section
open EF EF.Weighted Unequal Finset
namespace CrossMany
variable {r m n t : ℕ} {p : Fin r → ℝ} {θ : ℝ}

def freq (p : Fin r → ℝ) (m : ℕ) (a : Fin r → ℕ) (i : Fin r) :=
  z (odds (p i)) m (a i)
def rates (p : Fin r → ℝ) (θ : ℝ) (i : Fin r) := rate (p i) θ

theorem W_pos {b : ℝ} (h : 0 < b ∧ b < 1) (m k : ℕ) : 0 < W b m k :=
  mul_pos (pow_pos h.1 _) (S_pos (odds_pos h) _ _)

theorem value_pos (hp : Valid p) (m : ℕ) (a : Fin r → ℕ) : 0 < value p (m,a) :=
  prod_pos fun i _ => W_pos (hp i) _ _

theorem single_rates (hp : Valid p) (hx : Root p θ) (i : Fin r) :
    singleMass (rates p θ) i = (1-p i)*∏ j ∈ univ.erase i, p j := by
  let b := fun j => p j+(1-p j)*θ
  have b0 (j) : 0 < b j := add_pos (hp j).1 (mul_pos (sub_pos.mpr (hp j).2) hx.1)
  have e (j) : 1-rates p θ j = p j/b j := by
    change 1-(1-p j)*θ/b j = _
    have := b0 j
    field_simp
    unfold b; ring
  unfold singleMass
  simp_rw [e]
  rw [prod_div_distrib]
  change (1-p i)*θ/b i * _ = _
  rw [div_mul_div_comm,mul_prod_erase _ _ (mem_univ i),show ∏ j, b j = θ from hx.2.2]
  have := hx.1
  field_simp

theorem single_step (hp : Valid p) (hx : Root p θ) (a b : Fin r → ℕ)
    (i : Fin r) (hi : b i = a i+1) (hj : ∀ j, j ≠ i → b j = a j) :
    singleMass (freq p (m+1) b) i * value p (m+1,b) =
      singleMass (rates p θ) i * value p (m,a) := by
  have u : freq p (m+1) b i * W (p i) (m+1) (b i) = (1-p i) * W (p i) m (a i) := by
    unfold freq W
    rw [hi,mul_left_comm,z_count (odds_pos (hp i)),pow_succ]
    unfold odds
    have := (hp i).1
    field_simp
  have v (j) (h : j ∈ univ.erase i) :
      (1-freq p (m+1) b j) * W (p j) (m+1) (b j) = p j * W (p j) m (a j) := by
    unfold freq W
    rw [hj j (mem_erase.mp h).1,mul_left_comm,z_avoid (odds_pos (hp j)),pow_succ]
    ring
  rw [single_rates hp hx]
  unfold singleMass value
  dsimp only
  rw [← mul_prod_erase univ (fun j => W (p j) (m+1) (b j)) (mem_univ i),
    ← mul_prod_erase univ (fun j => W (p j) m (a j)) (mem_univ i),
    mul_mul_mul_comm, u,← prod_mul_distrib,prod_congr rfl v,prod_mul_distrib,mul_mul_mul_comm]

theorem cap_lt {a : Fin r → ℕ} (ht : 1 ≤ t) (hm : t ≤ m) (h : ∑ i, a i = m-t)
    (i : Fin r) : a i < m := by
  have := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

theorem sum_freq (hp : Valid p) (hm : 0 < m) (a : Fin r → ℕ) :
    (∑ i, freq p m a i) * m ≤ ∑ i, (a i:ℝ) := by
  rw [sum_mul]
  exact sum_le_sum fun i _ => z_bound (odds_pos (hp i)) hm (a i)


def Wins (p : Fin r → ℝ) (n t m : ℕ) (a : Fin r → ℕ) :=
  ∀ d ∈ data r n t, value p d ≤ value p (m,a)

theorem block_posterior (hp : Valid p) (hx : Root p θ) (ht : 1 ≤ t)
    (hm : t ≤ m) (hn : m ≤ n) {a : Fin r → ℕ} (ha : ∑ i, a i = m-t)
    (hw : Wins p n t m a) (i : Fin r) : freq p m a i ≤ rates p θ i := by
  have h (j : Fin r) : singleMass (freq p m a) j ≤ singleMass (rates p θ) j := by
    by_cases hj : a j = 0
    · rw [single_rates hp hx,singleMass,show freq p m a j = 0 by simp [freq,hj],zero_mul]
      exact mul_nonneg (sub_nonneg.mpr (hp j).2.le) (prod_nonneg fun l _ => (hp l).1.le)
    let b := Function.update a j (a j-1)
    have he : a j = b j+1 := by simp [b]; omega
    have ho (l) (h : l ≠ j) : a l = b l := by simp [b,h]
    have hb : ∑ l, b l + 1 = ∑ l, a l := by
      rw [← add_sum_erase _ b (mem_univ j),← add_sum_erase _ a (mem_univ j),
        sum_congr (s₁ := univ.erase j) rfl (show ∀ l ∈ univ.erase j, b l = a l from
          fun l hl => (ho l (mem_erase.mp hl).1).symm)]
      rw [he]; ac_rfl
    have hd : (m-1,b) ∈ data r n t := mem_data.mpr (by dsimp; omega)
    have step := single_step (m := m-1) hp hx b a j he ho
    rw [Nat.sub_add_cancel (ht.trans hm)] at step
    apply le_of_mul_le_mul_right _ (value_pos hp m a)
    rw [step]
    apply mul_le_mul_of_nonneg_left (hw _ hd)
    rw [single_rates hp hx]
    exact mul_nonneg (sub_nonneg.mpr (hp j).2.le) (prod_nonneg fun l _ => (hp l).1.le)
  have s : ∑ j, freq p m a j < 1 := by
    have sm := sum_freq hp (ht.trans hm) a
    rw [← Nat.cast_sum,ha,Nat.cast_sub hm] at sm
    have tp : (0:ℝ) < t := by exact_mod_cast ht
    exact lt_of_mul_lt_mul_right (by linarith : (∑ j, freq p m a j)*m < 1*(m:ℝ)) (by positivity)
  have c := contraction (freq p m a) (rates p θ)
    (fun j => z_nonneg (odds_pos (hp j)) _ _)
    (fun j => z_lt (odds_pos (hp j)) (cap_lt ht hm ha j))
    (fun j => (rate_range (hp j) ⟨hx.1,hx.2.1⟩).2.trans (sub_lt_self _ (hp j).1))
    s.le (e := 0) le_rfl (fun j => by simpa [singleMass] using h j)
  rw [mul_zero] at c
  have d := nonpos_of_mul_nonpos_right c (sub_pos.mpr s)
  exact sub_nonpos.mp ((le_max_left _ _).trans ((single_le_sum (f := fun j => max (freq p m a j - rates p θ j) 0) (fun _ _ =>
    le_max_right _ _) (mem_univ i)).trans d))

theorem block_lower_step (hp : Valid p) (hd : 0 < drift p) (hx : Root p θ) (ht : 1 ≤ t)
    (hm : t ≤ m) (hn : m < n) {a : Fin r → ℕ} (ha : ∑ i, a i = m-t)
    (hw : Wins p n t m a) :
    (1-B p θ)*((m+1:ℝ)*B p θ - ((m:ℝ)-t)) ≤ r := by
  let v := freq p (m+1) a
  let e := 1/((m:ℝ)+1)
  have h (i : Fin r) : singleMass (rates p θ) i ≤
      (v i+e) * ∏ j ∈ univ.erase i, (1-v j) := by
    let b := Function.update a i (a i+1)
    have he : b i = a i+1 := by simp [b]
    have ho (l) (h : l ≠ i) : b l = a l := by simp [b,h]
    have hb : ∑ l, b l = (∑ l, a l)+1 := by
      rw [← add_sum_erase _ b (mem_univ i),← add_sum_erase _ a (mem_univ i),
        sum_congr (s₁ := univ.erase i) rfl (show ∀ l ∈ univ.erase i, b l = a l from
          fun l hl => ho l (mem_erase.mp hl).1)]
      rw [he]; ac_rfl
    have hd : (m+1,b) ∈ data r n t := mem_data.mpr (by dsimp; omega)
    have hpos (j) : v j < 1 := z_lt (odds_pos (hp j)) (Nat.lt_succ_of_lt (cap_lt ht hm ha j))
    have f : freq p (m+1) b i ≤ v i+e := by
      have u := z_upper (odds_pos (hp i)) (Nat.succ_pos m)
        (Nat.lt_succ_of_lt (cap_lt ht hm ha i))
      rw [Nat.cast_succ] at u
      unfold freq
      rw [he]
      exact sub_le_iff_le_add'.mp ((le_div_iff₀ (by positivity : 0 < (m:ℝ)+1)).mpr u)
    have l : singleMass (rates p θ) i ≤ singleMass (freq p (m+1) b) i := by
      apply le_of_mul_le_mul_right _ (value_pos hp m a)
      rw [← single_step hp hx a b i he ho]
      apply mul_le_mul_of_nonneg_left (hw _ hd)
      exact mul_nonneg (z_nonneg (odds_pos (hp i)) _ _)
        (prod_nonneg fun j hj => by
          rw [show freq p (m+1) b j = v j by simp [v,freq,ho j (mem_erase.mp hj).1]]
          exact sub_nonneg.mpr (hpos j).le)
    apply l.trans
    unfold singleMass
    rw [prod_congr (s₁ := univ.erase i) rfl (show ∀ j ∈ univ.erase i,
      1-freq p (m+1) b j = 1-v j from fun j hj => by simp [v,freq,ho j (mem_erase.mp hj).1])]
    exact mul_le_mul_of_nonneg_right f (prod_nonneg fun j _ => sub_nonneg.mpr (hpos j).le)
  have hb : B p θ < 1 := by
    have u := B_bound hp hx
    by_contra! l
    nlinarith
  have c := contraction (rates p θ) v
    (fun j => (rate_range (hp j) ⟨hx.1,hx.2.1⟩).1.le)
    (fun j => (rate_range (hp j) ⟨hx.1,hx.2.1⟩).2.trans (sub_lt_self _ (hp j).1))
    (fun j => z_lt (odds_pos (hp j)) (Nat.lt_succ_of_lt (cap_lt ht hm ha j))) hb.le
    (by unfold e; positivity) h
  have q := (sum_le_sum (s := univ) (fun j => fun _ =>
    le_max_left (rates p θ j-v j) 0))
  rw [sum_sub_distrib] at q
  have l := (mul_le_mul_of_nonneg_left q (sub_nonneg.mpr hb.le)).trans c
  change (1-B p θ)*(B p θ-∑ i, v i) ≤ r*(1/((m:ℝ)+1)) at l
  rw [mul_one_div,le_div_iff₀ (by positivity : 0 < (m:ℝ)+1)] at l
  have sm := sum_freq hp (Nat.succ_pos m) a
  rw [← Nat.cast_sum,ha,Nat.cast_sub hm,Nat.cast_succ] at sm
  change (∑ i, v i)*_ ≤ _ at sm
  linarith only [l,mul_le_mul_of_nonneg_left sm (sub_nonneg.mpr hb.le)]
end CrossMany
