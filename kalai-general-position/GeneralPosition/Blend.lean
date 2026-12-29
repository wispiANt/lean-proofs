module

public import GeneralPosition.Slopes

@[expose] public section

namespace Cascade.Scalar

def grid : ℕ := 10^90

def discounts (c k an ad a P : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], i, Q => decide (i = k ∧ k ≤ c+1 ∧ grid ≤ P*(c+2-k) ∧ grid ≤ Q*(c+2-k))
  | u::us, i, Q =>
    decide (i ≤ c ∧ u ≤ grid ∧ u*u*an ≤ i*(i-1)*a*grid*ad) &&
      discounts c k an ad a P us (i+1) (Q+u/((c+2-i)*(c+1-i)))

noncomputable section

def blend (D : ℕ) (x : ℝ) (P Q : ℕ) := (((D:ℝ)-x)*P+x*Q)/grid
def amount (a : ℕ) (x : ℝ) := (a:ℝ)*x/grid

variable {D c k i an ad a b P Q : ℕ} {x t : ℝ}

theorem grid_pos : (0:ℝ) < grid := Nat.cast_pos.mpr (by unfold grid; positivity)

theorem blend_nn (hx : 0 ≤ x) (hd : x ≤ D) : 0 ≤ blend D x P Q :=
  div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hd) (by positivity))
    (by positivity)) grid_pos.le

theorem amount_nn (a : ℕ) (hx : 0 ≤ x) : 0 ≤ amount a x :=
  div_nonneg (by positivity) grid_pos.le

theorem amount_sq (he : ad*x = an*t) (ht : 0 ≤ t) (hx : 0 ≤ x) (hd : 0 < ad)
    (hb : b*b*an ≤ i*(i-1)*a*grid*ad) :
    (amount b x)^2 ≤ (i:ℝ)*↑(i-1)*(amount a x*t) := by
  have hg := grid_pos
  have hh : (b:ℝ)*b*an ≤ (i:ℝ)*↑(i-1)*a*grid*ad := by exact_mod_cast hb
  unfold amount
  field_simp
  -- x = A t, so x² = A x t.
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < ad by positivity)
  have h := mul_le_mul_of_nonneg_right hh (mul_nonneg hx ht)
  linarith only [h,congrArg (fun y => (b:ℝ)*b*x*y) he]

theorem blend_base (hx : 0 ≤ x) (hd : x ≤ D) (hk : k ≤ c+1)
    (hp : grid ≤ P*(c+2-k)) (hq : grid ≤ Q*(c+2-k)) :
    (D:ℝ)*slope c k ≤ blend D x P Q := by
  have hg := grid_pos
  have hn : 0 < c+2-k := by omega
  have hp' : (grid:ℝ) ≤ (P:ℝ)*↑(c+2-k) := by exact_mod_cast hp
  have hq' : (grid:ℝ) ≤ (Q:ℝ)*↑(c+2-k) := by exact_mod_cast hq
  unfold slope blend
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hp' (sub_nonneg.mpr hd),
    mul_le_mul_of_nonneg_left hq' hx]

theorem blend_step (hx : 0 ≤ x) (hi : i ≤ c) (u : ℕ) :
    blend D x P (Q+u/((c+2-i)*(c+1-i))) -
      amount u x*(slope c (i+1)-slope c i) ≤ blend D x P Q := by
  let m := c+1-i
  have he : c+2-i = m+1 := by unfold m; omega
  have he' : c+2-(i+1) = m := by unfold m; omega
  have hm : 0 < m := by unfold m; omega
  have hg := grid_pos
  let w := u/((m+1)*m)
  have hw : (w:ℝ)*((m:ℝ)+1)*m ≤ u := by
    rw [mul_assoc]
    exact_mod_cast Nat.div_mul_le_self u ((m+1)*m)
  unfold blend amount slope
  rw [he,he',Nat.cast_add,Nat.cast_add,Nat.cast_one]
  change (((D:ℝ)-x)*P+x*(Q+(w:ℝ)))/grid - _ ≤ _
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hw hx]

theorem Table.weaken {L p q : ℝ} (h : Table D c k i L p) (hle : p ≤ q) :
    Table D c k i L q := by
  obtain ⟨H,hp,h⟩ := h
  exact ⟨H,hp.trans hle,h⟩

theorem discounts_sound (he : ad*x = an*t) (ht : 0 ≤ t) (hx : 0 ≤ x) (hd : x ≤ D) (ha : 0 < ad)
    {us : List ℕ} (hi : 2 ≤ i) (h : discounts c k an ad a P us i Q = true) :
    Table D c k i (amount a x*t) (blend D x P Q) := by
  induction us generalizing i Q with
  | nil =>
    simp only [discounts,decide_eq_true_eq] at h
    obtain ⟨rfl,hk,hp,hq⟩ := h
    exact (table_base ..).weaken (blend_base hx hd hk hp hq)
  | cons u us ih =>
    simp only [discounts,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hic,hu,hb⟩,hs⟩ := h
    have hh : amount u x ≤ D := by
      apply le_trans _ hd
      rw [amount,div_le_iff₀ grid_pos,mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) hx
    exact ((ih (by omega) hs).prepend hi hic (amount_nn u hx) hh
      (amount_sq he ht hx ha hb)).weaken (blend_step hx hic u)

end
end Cascade.Scalar
