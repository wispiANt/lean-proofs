module

public import KSRandom
public import KSStar
public import KSCore

@[expose] public section
open Finset KSAttachment
namespace KSRandom
noncomputable section
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

/-- Forcing a block empty is equivalent to biasing by its vacancy indicator. -/
theorem erase_bias (p : ℝ) (T : Finset V) (f : Finset V → ℝ) :
    avg p (fun s => ind (Disjoint T s) * f s) =
    (1-p)^T.card * avg p (fun s => f (s \ T)) := by
  rw [← resample p T, ← avg_mul]
  apply avg_congr
  intro s
  rw [← avg_zero, ← avg_mul_right]
  apply avg_congr
  intro t
  have eq : Disjoint T (mix T s t) ↔ Disjoint T t := by
    rw [disjoint_left,disjoint_left]
    exact ⟨fun h i hi he => h hi (mem_mix.mpr (by simp [hi,he])),
      fun h i hi he => h hi (by simpa [hi] using he)⟩
  rw [eq]
  by_cases h : Disjoint T t
  · rw [mix,disjoint_iff_inter_eq_empty.mp h.symm,union_empty]
  · rw [ind_no h,zero_mul,zero_mul]

def vacant (B : I → Finset V) (s : Finset V) := ∑ i, ind (Disjoint (B i) s)

theorem bias (p q : ℝ) (B : I → Finset V)
    (hq : ∀ i, (1-p)^(B i).card = q) (f : Finset V → ℝ) :
    avg p (fun s => vacant B s * f s) = q * ∑ i, avg p (fun s => f (s \ B i)) := by
  simp only [vacant,sum_mul]
  rw [avg_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [erase_bias,hq]

theorem vacant_mean (p q : ℝ) (B : I → Finset V)
    (hq : ∀ i, (1-p)^(B i).card = q) :
    avg p (vacant B) = q * Fintype.card I := by
  simpa using bias p q B hq (fun _ => 1)

omit [Fintype V] in
theorem vacant_change (B : I → Finset V)
    (dis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (s : Finset V) (i : I) :
    vacant B (s \ B i) - vacant B s = 1 - ind (Disjoint (B i) s) := by
  classical
  unfold vacant
  rw [← sum_sub_distrib, sum_eq_single_of_mem i (mem_univ _)]
  · rw [ind_yes (show Disjoint (B i) (s \ B i) by
      exact disjoint_left.mpr fun a h hs => (mem_sdiff.mp hs).2 h)]
  intro j _ ne
  have h : Disjoint (B j) (s \ B i) ↔ Disjoint (B j) s := by
    rw [disjoint_left,disjoint_left]
    exact ⟨fun H a h hs => H h (mem_sdiff.mpr ⟨hs,disjoint_left.mp (dis j i ne) h⟩),
      fun H a h hs => H h (mem_sdiff.mp hs).1⟩
  rw [h,sub_self]

theorem vacant_var (p q : ℝ) (B : I → Finset V)
    (hq : ∀ i, (1-p)^(B i).card = q)
    (dis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    avg p (fun s => (vacant B s - q * Fintype.card I)^2) =
      Fintype.card I * q * (1-q) := by
  have mean := vacant_mean p q B hq
  have step (i : I) : avg p (fun s => vacant B (s \ B i)) = 1-q + q * Fintype.card I := by
    have eq (s : Finset V) := sub_eq_iff_eq_add.mp (vacant_change B dis s i)
    simp_rw [eq]
    rw [avg_add,avg_sub,avg_const,avg_zero,hq,mean]
  let m := q * Fintype.card I
  have sq (s : Finset V) : (vacant B s - q * Fintype.card I)^2 =
      vacant B s * vacant B s - (2*m) * vacant B s + m^2 := by unfold m; ring
  simp_rw [sq]
  rw [avg_add,avg_sub,avg_const,avg_mul,bias p q B hq,mean]
  simp_rw [step]
  rw [sum_const,nsmul_eq_mul,card_univ]
  unfold m
  ring

theorem bias_bound {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (B : I → Finset V) (hq : ∀ i, (1-p)^(B i).card = q)
    (dis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (f : Finset V → ℝ) (hf : ∀ s, |f s| ≤ 1) :
    |q * ∑ i, (avg p (fun s => f (s \ B i)) - avg p f)| ≤ Real.sqrt (Fintype.card I) := by
  let m := q * Fintype.card I
  have eq : q * ∑ i, (avg p (fun s => f (s \ B i)) - avg p f) =
      avg p (fun s => (vacant B s - m)*f s) := by
    simp only [sum_sub_distrib, sum_const, card_univ,nsmul_eq_mul,sub_mul]
    rw [avg_sub,bias p q B hq,avg_mul]
    unfold m
    ring
  rw [eq]
  refine (abs_avg hp hp' _).trans ?_
  apply Real.le_sqrt_of_sq_le
  refine (avg_sq hp hp' _).trans ?_
  have bound (s : Finset V) : |(vacant B s - m) * f s|^2 ≤ (vacant B s - m)^2 := by
    rw [abs_mul,mul_pow,sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) (hf _))
  refine (avg_mono hp hp' bound).trans ?_
  unfold m
  rw [vacant_var p q B hq dis, mul_assoc]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by nlinarith [sq_nonneg (q-1/2)])

theorem shift_bound {p q δ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq0 : 0 ≤ q)
    (B : I → Finset V) (hq : ∀ i, (1-p)^(B i).card = q)
    (dis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (f : Finset V → ℝ) (hf : ∀ s, |f s| ≤ 1)
    (mono : ∀ i s, f s ≤ f (s \ B i) + δ) :
    q * ∑ i, avg p (fun s => |f (s \ B i) - f s|) ≤
      Real.sqrt (Fintype.card I) + q * Fintype.card I * (2*δ) := by
  have step (i : I) : avg p (fun s => |f (s \ B i) - f s|) ≤
      avg p (fun s => f (s \ B i)) - avg p f + 2*δ := by
    have h (s : Finset V) : |f (s \ B i) - f s| ≤ f (s \ B i) - f s + 2*δ := by
      have nn : 0 ≤ δ := by
        have a := mono i (∅ : Finset V)
        simp only [empty_sdiff] at a
        linarith
      exact abs_le.mpr ⟨by linarith [mono i s], by linarith⟩
    simpa only [avg_add,avg_sub,avg_const] using avg_mono hp hp' h
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun i _ => step i)) hq0).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_add,← mul_assoc]
  exact add_le_add (le_trans (le_abs_self _) (bias_bound hp hp' B hq dis f hf)) le_rfl

open KS
variable {U : Type} [Fintype U] [DecidableEq U]

abbrev net (s : Finset (U × U)) (i j : U) := (i,j) ∈ s
def col (v : U) : Finset (U × U) := univ ×ˢ {v}
omit [DecidableEq U] in
@[simp] theorem mem_col {v : U} {e : U × U} : e ∈ col v ↔ e.2 = v := by rw [col,mem_product]; simp
omit [DecidableEq U] in
@[simp] theorem card_col (v : U) : (col v).card = Fintype.card U := by simp [col]
omit [DecidableEq U] in
theorem dis_col (i j : U) (h : i ≠ j) : Disjoint (col i) (col j) := by
  exact disjoint_left.mpr fun _ a b => h ((mem_col.mp a).symm.trans (mem_col.mp b))
theorem erase_col (s : Finset (U × U)) (v : U) :
    net (s \ col v) = dropCol (net s) v := by
  funext i j
  simp [net,dropCol]

def rows (s : Finset (U × U)) := (D (net s)).card
def cols (s : Finset (U × U)) := (D (rev (net s))).card
def touched (s : Finset (U × U)) := (nbr (net s) (D (net s))).card

theorem rows_up (v : U) (s : Finset (U × U)) : rows s ≤ rows (s \ col v) := by
  unfold rows
  rw [erase_col]
  exact card_le_card (D_delete_cols _ (· ≠ v))

theorem cols_down (v : U) (s : Finset (U × U)) : cols (s \ col v) ≤ cols s + 1 := by
  unfold cols
  rw [erase_col]
  have sub : D (rev (dropCol (net s) v)) ⊆ insert v (D (rev (net s))) := by
    intro i hi
    by_cases h : i = v
    · exact mem_insert.mpr (.inl h)
    exact mem_insert.mpr (.inr (D_delete_rows (rev (net s)) (· ≠ v) i hi h))
  exact (card_le_card sub).trans (card_insert_le _ _)

theorem touched_up (v : U) (s : Finset (U × U)) :
    touched s ≤ touched (s \ col v) + 1 := by
  have hr := rows_up v s
  unfold rows at hr
  unfold touched
  rw [erase_col] at hr ⊢
  have h := (nu_dropCol (net s) v).2
  have a := deficit (net s)
  have b := deficit (dropCol (net s) v)
  omega

def changeSum (p : ℝ) (f : Finset (U × U) → ℕ) :=
  ∑ i : U, avg p (fun s => |(f (s \ col i) : ℝ) - f s|)

theorem count_shift (hp : 0 ≤ p) (hp' : p ≤ 1)
    (n : ℝ) (hn : 0 < n) (eq : (Fintype.card U : ℝ) = n)
    (f : Finset (U × U) → ℕ) (upper : ∀ s, f s ≤ Fintype.card U)
    (dir : (∀ i s, f s ≤ f (s \ col i) + 1) ∨ (∀ i s, f (s \ col i) ≤ f s + 1)) :
    (1-p)^Fintype.card U * changeSum p f ≤ n * Real.sqrt n + 2*n := by
  let q := (1-p)^Fintype.card U
  have q0 : 0 ≤ q := pow_nonneg (sub_nonneg.mpr hp') _
  have q1 : q ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp') (sub_le_self _ hp)
  have b (s) : |(f s : ℝ)/n| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hn, one_mul,← eq]
    exact_mod_cast upper s
  have main : q * ∑ i : U, avg p (fun s => |(f (s \ col i) : ℝ) / n - f s / n|) ≤
      Real.sqrt n + q*n*(2*(1/n)) := by
    rw [← eq] at hn ⊢
    rw [← eq] at b
    rcases dir with d | d
    · refine shift_bound hp hp' q0 col (by simp [q]) dis_col
        (fun s => (f s : ℝ) / Fintype.card U) b ?_
      intro i s
      rw [← add_div,div_le_div_iff_of_pos_right hn]
      exact_mod_cast d i s
    · have h := shift_bound hp hp' q0 col (by simp [q]) dis_col
        (fun s => -((f s : ℝ) / Fintype.card U)) (by simpa using b)
        (δ := 1 / Fintype.card U) (by
          intro i s
          rw [← neg_div,← neg_div,← add_div,div_le_div_iff_of_pos_right hn]
          have hh : (f (s \ col i) : ℝ) ≤ f s + 1 := by exact_mod_cast d i s
          linarith)
      simpa only [neg_sub_neg,abs_sub_comm] using h
  simp_rw [← sub_div, abs_div,abs_of_pos hn,div_eq_mul_inv,avg_mul_right,← sum_mul] at main
  change q * changeSum p f ≤ _
  have a : q * changeSum p f / n ≤ Real.sqrt n + q*n*(2*(1/n)) := by
    simpa only [changeSum,div_eq_mul_inv,mul_assoc] using main
  have b' := (div_le_iff₀ hn).mp a
  have heq : (Real.sqrt n + q*n*(2*(1/n)))*n = n * Real.sqrt n + 2*n*q := by
    field_simp
  rw [heq] at b'
  nlinarith

#print axioms count_shift
end
end KSRandom
