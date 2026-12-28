module

public import BoundProof.First45.Core
public import BoundProof.First45.Near

@[expose] public section

open Finset
namespace First45
variable {γ a B Y δ ρ : ℝ} {I r t n N d J j s Q H M : ℕ} {X : Finset ℕ}

/-- the neighbouring ranks -/
theorem nbr (R : Rt0 a B Y δ I r t N d J) (hB : 1 ≤ B) (hr : 2*B+1 ≤ r) (hI : 2*ρ ≤ I) (h : |(j:ℝ) - J| ≤ ρ) :
    r*j < N ∧ j ≤ d ∧ d - j ≤ N - r*j ∧ (r:ℝ)*((d:ℝ)-j) ≤ (2*B+1)*(N-r*j) := by
  obtain ⟨r0, J0, -, -, -, p0, -, g0⟩ := R.facts
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans h
  have hE := R.EB
  have hP : (0:ℝ) < N - r*J := lt_of_lt_of_le (by have : (0:ℝ) ≤ I := Nat.cast_nonneg _
                                                  positivity) p0
  unfold rE at hE
  rw [div_le_iff₀ hP] at hE
  have k1 : (r:ℝ)*(j-J) ≤ r*ρ := mul_le_mul_of_nonneg_left h2 r0.le
  have k2 : (r:ℝ)*(J-j) ≤ r*ρ := mul_le_mul_of_nonneg_left (by linarith) r0.le
  have k3 : (r:ℝ)*(2*ρ) ≤ r*(I+1) := mul_le_mul_of_nonneg_left (by linarith) r0.le
  have k4 : (N:ℝ) - r*J ≤ 2*(N - r*j) := by linarith
  have k5 : (r:ℝ)*((d:ℝ)-j) ≤ (2*B+1)*(N-r*j) := by nlinarith
  have a1 : (r:ℝ)*j < N := by linarith
  have a1' : r*j < N := by exact_mod_cast a1
  have a2 : j ≤ d := by
    have : (j:ℝ) ≤ d := by linarith
    exact_mod_cast this
  refine ⟨a1', a2, ?_, k5⟩
  have k6 : (r:ℝ)*((d:ℝ)-j) ≤ r*(N-r*j) := k5.trans (mul_le_mul_of_nonneg_right hr (by linarith))
  have k7 := le_of_mul_le_mul_left k6 r0
  have : ((d-j:ℕ):ℝ) ≤ ((N-r*j:ℕ):ℝ) := by
    rw [Nat.cast_sub a2, Nat.cast_sub a1'.le]; push_cast; exact k7
  exact_mod_cast this

/-- outside the window all errors are positive -/
theorem U_out (hγ : 0 < γ) (hr : 0 < r) (hJN : r*J ≤ N) (hs : Q*s ≤ N - r*J) (c : Cl γ r n N d H j X) (h : |(j:ℝ) - J| ≤ 3*H/γ)
    (hw : 2*(3*(H:ℝ)/γ+1)*r ≤ Q*s) {h' : ℕ} (hn : h' ≤ n)
    (ho : h' < gp (N-r*J) s Q 0 ∨ gp (N-r*J) s Q (2*Q) < h') : 0 < U r N X h' := by
  have r0 : (0:ℝ) < r := by exact_mod_cast hr
  have hPR : ((N-r*J:ℕ):ℝ) = N - r*J := by rw [Nat.cast_sub hJN]; push_cast; ring
  have hPj : ((N-r*j:ℕ):ℝ) = N - r*j := by rw [Nat.cast_sub c.le.le]; push_cast; ring
  have g := c.good h' hn
  obtain ⟨h1, h2⟩ := abs_le.mp h
  set ρ := 3*(H:ℝ)/γ with hρ
  have e : γ*ρ = 3*H := by rw [hρ]; field_simp
  have k1 : (r:ℝ)*(j-J) ≤ r*ρ := mul_le_mul_of_nonneg_left h2 r0.le
  have k2 : (r:ℝ)*(J-j) ≤ r*ρ := mul_le_mul_of_nonneg_left (by linarith) r0.le
  have hfar : (ρ+2)*r ≤ |(h':ℝ) - (N-r*j:ℕ)| := by
    rw [hPj]
    rcases ho with ho | ho
    · have ho : (h':ℝ) < gp (N-r*J) s Q 0 := by exact_mod_cast ho
      rw [gp_real hs, hPR] at ho; push_cast at ho
      refine le_trans ?_ (neg_le_abs _); linarith
    · have ho : (gp (N-r*J) s Q (2*Q) : ℝ) < h' := by exact_mod_cast ho
      rw [gp_real hs, hPR] at ho; push_cast at ho
      refine le_trans ?_ (le_abs_self _); linarith
  have k3 : γ*(ρ+2) ≤ γ*|(h':ℝ) - (N-r*j:ℕ)|/r := by
    rw [le_div_iff₀ r0]
    calc _ = γ*((ρ+2)*r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfar hγ.le
  have hH : (0:ℝ) ≤ H := Nat.cast_nonneg _
  unfold U
  linarith

theorem window_card {P : ℕ} (X : Finset ℕ) {a : ℕ} (ha : a ≤ 2*Q) : ((X \ range (gp P s Q a)).card : ℕ) ≤
    (X \ range (gp P s Q (2*Q))).card + ∑ c : Fin (2*Q), (X ∩ cell P s Q c).card := by
  rw [cut_sum X ha]
  exact Nat.add_le_add_left (sum_le_sum fun c _ => by split_ifs <;> omega) _

/-- bounds for the errors on the grid -/
theorem U_grid (hγ : 0 < γ) (hr : 0 < r) (hJN : r*J ≤ N) (hs : Q*s ≤ N - r*J) (hn : N - r*J + Q*s ≤ n) (c : Cl γ r n N d H j X) (h : |(j:ℝ) - J| ≤ 3*H/γ)
    (hw : 2*(3*(H:ℝ)/γ+1)*r ≤ Q*s) (hY : (Q:ℝ)*s ≤ Y*r) (hM : ∑ c : Fin (2*Q), (X ∩ cell (N-r*J) s Q c).card ≤ M) {a : ℕ} (ha : a ≤ 2*Q) :
    |U r N X (gp (N-r*J) s Q a)| ≤ 3*H/γ + M + Y + H := by
  have r0 : (0:ℝ) < r := by exact_mod_cast hr
  have hPR : ((N-r*J:ℕ):ℝ) = N - r*J := by rw [Nat.cast_sub hJN]; push_cast; ring
  have hPj : ((N-r*j:ℕ):ℝ) = N - r*j := by rw [Nat.cast_sub c.le.le]; push_cast; ring
  obtain ⟨h1, h2⟩ := abs_le.mp h
  set ρ := 3*(H:ℝ)/γ with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hM0 : (0:ℝ) ≤ M := Nat.cast_nonneg _
  have hH : (0:ℝ) ≤ H := Nat.cast_nonneg _
  have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg _
  have a0 : (0:ℝ) ≤ a := Nat.cast_nonneg _
  have aQ : (a:ℝ) ≤ 2*Q := by exact_mod_cast ha
  have hoff : |((Q:ℝ) - a)*s/r| ≤ Y := by
    rw [abs_div, abs_of_pos r0, div_le_iff₀ r0, abs_mul, abs_of_nonneg s0]
    exact le_trans (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) s0) hY
  obtain ⟨o1, o2⟩ := abs_le.mp hoff
  have hNp : ((N:ℝ) - gp (N-r*J) s Q a)/r = J + ((Q:ℝ) - a)*s/r := by
    rw [gp_real hs, hPR]; field_simp; ring
  have hle : gp (N-r*J) s Q a ≤ n := (gp_mono ha).trans (by rw [gp_last hs]; exact hn)
  have g := c.good _ hle
  have k1 : (r:ℝ)*(J-j) ≤ r*ρ := mul_le_mul_of_nonneg_left (by linarith) r0.le
  -- the top grid position lies in the block of `X`
  have htop : N - r*j ≤ gp (N-r*J) s Q (2*Q) := by
    have : ((N-r*j:ℕ):ℝ) ≤ gp (N-r*J) s Q (2*Q) := by
      rw [hPj, gp_real hs, hPR]; push_cast; nlinarith
    exact_mod_cast this
  have h3 : (X \ range (gp (N-r*J) s Q a)).card ≤ j + M := by
    refine (window_card X ha).trans (Nat.add_le_add ?_ hM)
    rw [← (mem_rk.mp c.mem).2.2]
    exact card_le_card (sdiff_subset_sdiff subset_rfl (range_subset_range.mpr htop))
  have h3 : ((X \ range (gp (N-r*J) s Q a)).card:ℝ) ≤ j + M := by exact_mod_cast h3
  have h4 : 0 ≤ γ*|(gp (N-r*J) s Q a:ℝ) - (N-r*j:ℕ)|/r := by positivity
  have hY0 : 0 ≤ Y := (abs_nonneg _).trans hoff
  refine abs_le.mpr ⟨?_, ?_⟩
  · unfold U; linarith
  · unfold U; rw [hNp]; linarith

/-- few members have many labels in the window -/
theorem many_window {P : ℕ} (Kf : Finset (Finset ℕ)) (hr : 0 < r) {q : ℝ} (hq : 0 ≤ q) (hM : 1 ≤ M) (hY : (Q:ℝ)*s ≤ Y*r)
    (hcnt : ∀ i, ((Kf.filter fun X => i ∈ X).card : ℝ) ≤ q/r) :
    ((Kf \ Kf.filter fun X => ∑ c : Fin (2*Q), (X ∩ cell P s Q c).card ≤ M).card : ℝ) ≤ 2*Y*q/M := by
  classical
  have r0 : (0:ℝ) < r := by exact_mod_cast hr
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  have h1 : ∑ X ∈ Kf, (∑ c : Fin (2*Q), ((X ∩ cell P s Q c).card:ℝ)) ≤ 2*Y*q := by
    rw [sum_comm]
    refine (sum_le_sum fun (c : Fin (2*Q)) _ => weighted_count Kf (cell P s Q c.val) hcnt).trans ?_
    simp only [cell_card]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    calc 2*(Q:ℝ)*(s*(q/r)) = 2*(Q*s)*(q/r) := by ring
      _ ≤ 2*(Y*r)*(q/r) := by gcongr
      _ = _ := by field_simp
  have h2 := markov Kf _ (fun X _ => sum_nonneg fun c _ => Nat.cast_nonneg _) hM0 h1
  refine le_trans ?_ h2
  exact_mod_cast card_le_card fun X hX => by
    obtain ⟨h3, h4⟩ := mem_sdiff.mp hX
    refine mem_filter.mpr ⟨h3, ?_⟩
    have : M ≤ ∑ c : Fin (2*Q), (X ∩ cell P s Q c).card := by
      by_contra h; exact h4 (mem_filter.mpr ⟨h3, by omega⟩)
    exact_mod_cast this

end First45
