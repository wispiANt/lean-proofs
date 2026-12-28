module

public import StarProof.LargeK.Main

@[expose] public section

/-! From the power form of the scalar inequality to the theorem, with `σ_t ≥ (1+w)^{-t}`. -/
open Finset
namespace StarProofLargeK
open UniformCross
variable {n r t s k : ℕ} {F : Fin r → Family n}

/-- The scalar condition, for `n = k + d`. -/
def Scal (t r s k d : ℕ) : Prop := ∃ x w g : ℝ, 0 < x ∧ x < 1 ∧ w = d/((k:ℝ)-t+1) ∧
  g = 1 - (1-x)*(d/((k:ℝ)+d)) ∧ g^(r-s)/x < 1 ∧
  (1+x*w)^(t*(r-s)) * g^((r-s)*s) * (1+w)^(t*s) < 1 - g^(r-s)/x

theorem star_of_scal (ht : 1 ≤ t) (htk : t ≤ k) (hkn : k < n) (hsr : t + s + 1 ≤ r)
    (hx : t + s ≤ k → Scal t r s k (n-k)) (hU : Uniform k F) (hF : CrossIntersecting t F) :
    ∏ i, (F i).card ≤ (n-t).choose (k-t) ^ r ∧
      (∏ i, (F i).card = (n-t).choose (k-t) ^ r ↔
        ∃ T : Finset (Fin n), T.card = t ∧ ∀ i, F i = fullStar k T) := by
  refine bound_eq ht htk hsr hkn (fun hk E hE hc => ?_) hU hF
  obtain ⟨x, w, g, hx0, hx1, hw, hg, hth, hlt⟩ := hx hk
  have hg' : g = 1 - (1-x)*(((n-k : ℕ) : ℝ)/n) := by
    rw [hg, Nat.cast_sub hkn.le, add_sub_cancel]
  refine heavy (by omega) hk hkn.le hx0 hx1 hw hg' hth ?_ hE hc
  clear hg' hg
  obtain ⟨d, rfl⟩ : ∃ d, n = k+d := ⟨n-k, by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a, k = a+t := ⟨k-t, by omega⟩
  rw [Nat.add_sub_cancel_left] at hw
  have hw' : w = d/((a:ℝ)+1) := by rw [hw]; push_cast; congr 1; ring
  have hw0 : 0 ≤ w := by rw [hw']; positivity
  have h1 := choose_le_pow a d t w hw'
  rw [show a+t+d-t = a+d by omega, Nat.add_sub_cancel]
  have hS : (0:ℝ) < ((a+d).choose a : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hC : (0:ℝ) < ((a+t+d).choose (a+t) : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  have h2 : 1/(1+w)^t ≤ ((a+d).choose a : ℝ) / (a+t+d).choose (a+t) := by
    rw [div_le_div_iff₀ (by positivity) hC]; linarith
  calc _ < 1/(1+w)^(t*s) := by
        rw [div_lt_div_iff₀ (by linarith) (by positivity)]; linarith
    _ = (1/(1+w)^t)^s := by rw [div_pow, one_pow, ← pow_mul]
    _ ≤ _ := by gcongr

end StarProofLargeK
