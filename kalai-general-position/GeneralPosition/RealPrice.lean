module

public import GeneralPosition.Budget
public import GeneralPosition.BasicBounds

@[expose] public section

namespace Cascade.Scalar
noncomputable section

-- A real budget on the initial value of the remaining cost function.
def Price (D c k : ℕ) (L p : ℝ) :=
  2 ≤ k ∧ k ≤ c+1 ∧ ∃ H : ℕ → ℝ,
    (∀ z, c ≤ z → z ≤ D-c → H z ≤ p) ∧ Schedule H (D-c) c ⌈L⌉₊ 2 k c

theorem flat {D c k : ℕ} (hk : 2 ≤ k) (hc : k ≤ c+1) (L : ℝ) :
    Price D c k L ((D:ℝ)/(↑(c+2-k):ℝ)) := by
  let H := fun z : ℕ => ((D:ℝ)-z)/(↑(c+2-k):ℝ)
  refine ⟨hk,hc,H,?_,?_⟩
  · intro z _ _
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
  intro z _ hz
  refine ⟨div_nonneg (sub_nonneg.mpr (by exact_mod_cast (hz.trans (Nat.sub_le D c))))
    (by positivity),k,hk,le_rfl,?_,Or.inl rfl⟩
  intro t _ _
  unfold H
  rw [← add_div,sub_add_sub_cancel]

end
end Cascade.Scalar

namespace Cascade.Failure.Receiver
open Scalar Finset
variable {d r k : ℕ} {f : Failure d r k} {J : Finset (Fin r)}
  {Y S P : Finset (Point d)} {i : Fin r} {c j : ℕ}
  {W : f.Receiver J Y S i c}

theorem priced {L p z : ℝ} (hc : 1 ≤ c)
    (hcost : Price (transverse f.X f.x) c j L p)
    (hs : W.Supply ⌊p⌋₊ ⌈L⌉₊) {q : Point d → ℝ} (h : W.State P q)
    (hp : P.card = rowRank (S : Set (Point d))+1)
    (hz : z^2 ≤ (j:ℝ)*↑(j-1)*L) :
    z ≤ (S ∩ f.strict J Y).card ∧ z < transverse f.X f.x := by
  obtain ⟨_,hj,H,hH,hh⟩ := hcost
  have he : Request (f := f) (J := J) (S := S) (Y := Y) (c := c)
      (transverse f.X f.x) (j*(j-1)*⌈L⌉₊) := by
    apply iterate le_rfl hj H hh hs h
    obtain ⟨hl,hu⟩ := h.bounds
    have := hH _ hl (by omega)
    rw [hp]
    linarith [Nat.lt_floor_add_one p]
  have hw := (hz.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil L) (by positivity)))
  rw [← Nat.cast_mul,← Nat.cast_mul] at hw
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    apply hw.trans
    rw [sq]
    exact_mod_cast ((he.trans (min_le_left _ _)).trans
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  let m := transverse f.X f.x
  have hm : 0 < m := by
    have := f.transverse_ge_five
    unfold m
    omega
  have hlt : cap m c < m*m :=
    Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) hm
  apply lt_of_not_ge
  intro hge
  have hh' : (↑(j*(j-1)*⌈L⌉₊) : ℝ) < (m:ℝ)*m := by
    exact_mod_cast lt_of_le_of_lt (he.trans (min_le_right _ _)) hlt
  exact (not_lt_of_ge (mul_self_le_mul_self (Nat.cast_nonneg _) hge))
    (by rw [← sq];exact hw.trans_lt hh')

end Cascade.Failure.Receiver
