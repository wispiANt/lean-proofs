module

public import OrdinaryDiversity.ShadowStep
public import OrdinaryDiversity.Majorant

@[expose] public section

open Finset
namespace FranklWang.ShadowStep

variable {m k : ℕ} {w L : ℕ → ℝ} {b δ R H : ℝ}

private theorem sum_majorant {D A C U : ℝ}
    (hk : 1 ≤ k) (hw : ∀ j ≤ k, 0 ≤ w j) (hw₀ : w 0 = b^2)
    (hL₀ : L 0 = 1)
    (hvol : ∑ j ∈ range (k+1), w j = b)
    (hdis : ∑ j ∈ range (k+1), L j * w j = 0)
    (major : ∀ j, 1 ≤ j → j ≤ k →
      -L j * D ≤ A*((j:ℝ)*(m-j+1:ℝ)-C) + (if j = 1 then U else 0)) :
    b^2 * D ≤ A*((∑ j ∈ range (k+1), (j:ℝ)*(m-j+1:ℝ)*w j)-C*(b-b^2)) + U*w 1 := by
  let s := (range (k+1)).erase 0
  have z : 0 ∈ range (k+1) := by simp
  have hi : 1 ∈ s := by simp [s]; omega
  have hv : ∑ j ∈ s, w j = b-b^2 := by
    rw [eq_sub_iff_add_eq,← hw₀,show s = _ from rfl,sum_erase_add _ _ z,hvol]
  have hdis' : ∑ j ∈ s, L j*w j = -(b^2) := by
    have e := sum_erase_add _ (fun j => L j*w j) z
    rw [hL₀,hw₀,hdis] at e
    unfold s
    linarith
  have hs : ∑ j ∈ s, (j:ℝ)*(m-j+1:ℝ)*w j =
      ∑ j ∈ range (k+1), (j:ℝ)*(m-j+1:ℝ)*w j := by
    simp [s]
  calc
    _ = ∑ j ∈ s, (-D)*(L j*w j) := by rw [← mul_sum,hdis']; ring
    _ ≤ ∑ j ∈ s, (A*((j:ℝ)*(m-j+1:ℝ)*w j-C*w j) +
        (if j = 1 then U*w j else 0)) := by
      apply sum_le_sum
      intro j hj
      obtain ⟨h1,h2⟩ := mem_erase.mp hj
      have hj' := mem_range.mp h2
      have g := mul_le_mul_of_nonneg_right (major j (by omega) (by omega)) (hw j (by omega))
      rw [add_mul,ite_mul,zero_mul] at g
      linarith only [g]
    _ = _ := by
      rw [sum_add_distrib,← mul_sum,sum_sub_distrib,hs,← mul_sum,hv]
      simp [hi]

private theorem normalize {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (hn : k < m)
    (h : b^2*((m-k)*(m-k-1)*(m-k-2)) ≤
      k*(k-1)*((k+1)*(m-k)*(δ-R)-(3*m-k-4)*(b-b^2)) +
      k*(m-2)*(m-3)*((1-1/m)*(k/m)*(1-k/m)*H)) :
    energy ((m-k-1)*(m-k-2)/k^2) ((k-1)*(3*m-k-4)/(k*(m-k))) b ≤
    (k^2-1)/k*(δ-R)+(m-1)*(m-2)*(m-3)/m^3*H := by
  have hmk := sub_pos.mpr hn
  have e : k*(m-2)*(m-3)*((1-1/m)*(k/m)*(1-k/m)*H) =
      (m-1)*(m-2)*(m-3)/m^3*H*((m-k)*k^2) := by field_simp
  rw [e] at h
  apply le_of_mul_le_mul_right _ (show 0 < (m-k)*k^2 by positivity)
  unfold energy
  rw [add_mul,add_mul]
  have a : (m-k-1)*(m-k-2)/k^2*b^2*((m-k)*k^2) =
      b^2*((m-k)*(m-k-1)*(m-k-2)) := by field_simp
  have c : (k-1)*(3*m-k-4)/(k*(m-k))*b*(1-b)*((m-k)*k^2) =
      k*(k-1)*((3*m-k-4)*(b-b^2)) := by field_simp
  have d : (k^2-1)/k*(δ-R)*((m-k)*k^2) =
      k*(k-1)*((k+1)*(m-k)*(δ-R)) := by field_simp; ring
  rw [a,c,d]
  linarith only [h]

/-- Assemble the three-level disjointness majorant with the Johnson and
Kneser quadratic forms. The result is (1) in the shadow calculation. -/
theorem from_majorant (hk : 4 ≤ k) (hm : 2*k ≤ m)
    (hw : ∀ j ≤ k, 0 ≤ w j) (hw₀ : w 0 = b^2)
    (hw₁ : w 1 = (1-1/(m:ℝ))*((k:ℝ)/m)*(1-(k:ℝ)/m)*H)
    (hvol : ∑ j ∈ range (k+1), w j = b)
    (hL₀ : L 0 = 1)
    (hdis : ∑ j ∈ range (k+1), L j * w j = 0)
    (hlap : ∑ j ∈ range (k+1), (j:ℝ)*(m-j+1:ℝ)*w j = ((k:ℝ)+1)*(m-k:ℝ)*(δ-R))
    (major : ∀ j, 1 ≤ j → j ≤ k →
      -L j * ((m:ℝ)-k)*((m:ℝ)-k-1)*((m:ℝ)-k-2) ≤
      (k:ℝ)*(k-1:ℝ)*((j:ℝ)*(m-j+1:ℝ)-(3*m-k-4:ℝ)) +
        (if j = 1 then (k:ℝ)*(m-2:ℝ)*(m-3:ℝ) else 0)) :
    energy (((m:ℝ)-k-1)*(m-k-2)/(k:ℝ)^2) (((k:ℝ)-1)*(3*m-k-4)/(k*((m:ℝ)-k))) b ≤
    ((k:ℝ)^2-1)/k*(δ-R)+((m:ℝ)-1)*(m-2)*(m-3)/(m:ℝ)^3*H := by
  have h := sum_majorant (m := m) (D := ((m:ℝ)-k)*(m-k-1)*(m-k-2))
    (A := (k:ℝ)*(k-1)) (C := (3*m-k-4:ℝ)) (U := (k:ℝ)*(m-2)*(m-3))
    (by omega : 1 ≤ k) hw hw₀ hL₀ hvol hdis (fun j hj hjk => by
      simpa only [mul_assoc] using major j hj hjk)
  rw [hlap,hw₁] at h
  exact normalize (by exact_mod_cast (show 0 < m by omega))
    (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast (show k < m by omega)) h


open FranklWang.Slice

theorem spectral_estimate (hk : 4 ≤ k) (hm : 2*k ≤ m)
    (hw : ∀ j ≤ k, 0 ≤ w j) (hw₀ : w 0 = b^2)
    (hw₁ : w 1 = (1-1/(m:ℝ))*((k:ℝ)/m)*(1-(k:ℝ)/m)*H)
    (hvol : ∑ j ∈ range (k+1), w j = b)
    (hdis : ∑ j ∈ range (k+1), ((-1 : ℝ)^j * ratio m k j) * w j = 0)
    (hlap : ∑ j ∈ range (k+1), (j:ℝ)*(m-j+1:ℝ)*w j = ((k:ℝ)+1)*(m-k:ℝ)*(δ-R)) :
    energy (((m:ℝ)-k-1)*(m-k-2)/(k:ℝ)^2) (((k:ℝ)-1)*(3*m-k-4)/(k*((m:ℝ)-k))) b ≤
    ((k:ℝ)^2-1)/k*(δ-R)+((m:ℝ)-1)*(m-2)*(m-3)/(m:ℝ)^3*H :=
  from_majorant (L := fun j => (-1:ℝ)^j * ratio m k j) hk hm hw hw₀ hw₁ hvol
    (by simp [ratio_zero hm]) hdis hlap (fun _ => majorant hk hm)
end FranklWang.ShadowStep
