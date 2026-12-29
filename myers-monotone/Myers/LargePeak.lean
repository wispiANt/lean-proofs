module

public import Myers.LargeMu

@[expose] public section

namespace Myers.K7
open Finset

theorem omega₀_step (s m : ℕ) :
    omega₀ s (m+1) = omega₀ s m * ((2*(m:ℚ)+1)*(s+m+1)) / ((m+1)*(2*(s+m)+1)) := by
  unfold omega₀
  rw [← add_assoc s m 1, wallis_step m,wallis_step (s+m)]
  have := wallis_pos (s+m)
  push_cast
  field_simp

theorem omega₀_anti (s : ℕ) : Antitone (omega₀ s) := by
  apply antitone_nat_of_succ_le
  intro m
  rw [omega₀_step,div_le_iff₀ (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (omega₀_pos _ _).le
  linarith [Nat.cast_nonneg (α := ℚ) s]

theorem omega₀_eq (s m : ℕ) :
    B s m * B s m = omega₀ s m * B (2*s) (2*m) := by
  induction m with
  | zero =>
    have he : ∀ s, B s 0 = 1 := by intro s; simp [B,R,w_choose]
    have h0 : wallis 0 = 1 := by rw [wallis,he]; norm_num
    simp [omega₀,h0,he,(wallis_pos s).ne']
  | succ m ih =>
    calc
      _ = B s m * B s m * (((m:ℚ)+s+1)/(m+1))^2 := by rw [B_succ]; ring
      _ = _ := by
        rw [ih,omega₀_step,show 2*(m+1)=2*m+1+1 by omega,
            B_succ _ (2*m+1),B_succ _ (2*m)]
        push_cast
        field_simp
        ring

theorem center_odd_eq (s m : ℕ) :
    B s m * B s (m+1) = omega₀ s (m+1) * B (2*s) (2*m+1) := by
  have e := omega₀_eq s (m+1)
  rw [show 2*(m+1)=2*m+1+1 by omega,B_succ (2*s) (2*m+1)] at e
  have et : B (2*s) (2*m+1) * (((2*m+1 : ℕ):ℚ) + ↑(2*s : ℕ)+1) / (↑(2*m+1 : ℕ)+1) =
      B (2*s) (2*m+1) * ((m:ℚ)+s+1) / (m+1) := by
    push_cast
    field_simp
    ring
  rw [et] at e
  apply mul_right_cancel₀ (show (((m:ℚ)+s+1)/(m+1)) ≠ 0 by positivity)
  calc
    _ = B s (m+1) * B s (m+1) := by rw [B_succ s]; ring
    _ = _ := by rw [e]; ring

theorem peak_pair (s t h : ℕ) :
    ∃ i j, i+j=h ∧ ∀ p q, p+q=h → B s p * B t q ≤ B s i * B t j := by
  obtain ⟨i,hi,he⟩ := exists_max_image (range (h+1)) (fun i => B s i * B t (h-i))
    ⟨0,mem_range.mpr (by omega)⟩
  have := mem_range.mp hi
  refine ⟨i,h-i,by omega,fun p q hpq => ?_⟩
  have e := he p (mem_range.mpr (by omega))
  rwa [show h-p=q by omega] at e

theorem peak_dir (s t i j : ℕ)
    (h : ∀ p q, p+q=i+j → B s p * B t q ≤ B s i * B t j) : s*j ≤ t*(i+1) := by
  cases j with
  | zero => simp
  | succ j =>
    have e := h (i+1) j (by omega)
    rw [B_succ s i,B_succ t j] at e
    have h1 := Bpos s i
    have h2 := Bpos t j
    field_simp at e
    have he : (s:ℚ)*(j+1) ≤ t*(i+1) := by linarith
    exact_mod_cast he

theorem even_peak (s h m p q : ℕ) (hs : 1 ≤ s) (hm : 2*m ≤ h) (hm' : h ≤ 2*m+1)
    (hpq : p+q=h) :
    B s p * B s q ≤ omega₀ s m * B (2*s) h := by
  obtain ⟨i,j,hij,he⟩ := peak_pair s s h
  refine (he _ _ hpq).trans ?_
  rw [← hij] at hm hm' he ⊢
  have h1 := Nat.le_of_mul_le_mul_left (peak_dir s s i j he) hs
  have h2 := Nat.le_of_mul_le_mul_left (peak_dir s s j i (by
    intro p q hp
    rw [mul_comm (B s j)]
    exact he p q (by omega))) hs
  have h3 : i+j=2*m ∨ i+j=2*m+1 := by omega
  rcases h3 with h3|h3
  · rw [show i=m by omega,show j=m by omega,show m+m=2*m by omega,omega₀_eq]
  · rw [h3]
    have e : B s i * B s j = B s m * B s (m+1) := by
      rcases show (i=m ∧ j=m+1) ∨ (j=m ∧ i=m+1) by omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · rw [mul_comm]
    rw [e,center_odd_eq]
    exact mul_le_mul_of_nonneg_right (omega₀_anti s (Nat.le_succ m)) (Bpos _ _).le

theorem peak_le_mu (o : Bool) (s h m p q : ℕ) (hs : 1 ≤ s)
    (hm : 2*m ≤ h) (hm' : h ≤ 2*m+1) (hpq : p+q=h) :
    B s p * B (s+o.toNat) q ≤ mu s m * B (2*s+o.toNat) h := by
  cases o
  · refine (even_peak s h m p q hs hm hm' hpq).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Bpos _ _).le
    rw [mu,mul_add,mul_one]
    have := omega₀_pos s m
    exact le_add_of_nonneg_right (by positivity)
  change B s p * B (s+1) q ≤ mu s m * B (2*s+1) h
  obtain ⟨i,j,hij,he⟩ := peak_pair s (s+1) h
  refine (he _ _ hpq).trans ?_
  have hj := peak_dir s (s+1) i j (by rw [hij]; exact he)
  have hx : (s:ℚ)*j ≤ (s+1)*(i+1) := by exact_mod_cast hj
  have hy : (i:ℚ)+j=h := by exact_mod_cast hij
  have hh : 2*(m:ℚ) ≤ h := by exact_mod_cast hm
  have hra : (((j:ℚ)+s+1)/(s+1)) ≤
      (1+1/(2*(s:ℚ)+2*m+1))*((h+2*s+1)/(2*s+1)) := by
    calc
      _ ≤ (2*(s:ℚ)+h+2)/(2*s+1) := by
        field_simp
        linarith [congrArg (fun x : ℚ => (s:ℚ)*x) hy]
      _ = (1+1/(2*(s:ℚ)+h+1))*((h+2*s+1)/(2*s+1)) := by
        field_simp
        ring
      _ ≤ _ := by gcongr
  rw [B_succ_s s j,B_succ_s (2*s) h,mu]
  push_cast
  calc
    _ = (B s i * B s j) * (((j:ℚ)+s+1)/(s+1)) := by ring
    _ ≤ (omega₀ s m * B (2*s) h) *
        ((1+1/(2*(s:ℚ)+2*m+1))*((h+2*s+1)/(2*s+1))) := by
      exact mul_le_mul (even_peak s h m i j hs hm hm' hij) hra
        (by positivity) (mul_nonneg (omega₀_pos _ _).le (Bpos _ _).le)
    _ = _ := by ring

end Myers.K7
