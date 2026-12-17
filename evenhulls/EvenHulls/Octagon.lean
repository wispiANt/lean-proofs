module

public import EvenHulls.CloneGrid
public import EvenHulls.CellArea
public import EvenHulls.Star

@[expose] public section
noncomputable section
namespace EvenHulls.Octagon
open Real

def corner (k : ℕ) := vertex 4 (radius 4) 0 (-alpha 4) k

def high (i k : ℕ) : Prop := (i+8-k)%4 = 1 ∨ (i+8-k)%4 = 2

instance (i k : ℕ) : Decidable (high i k) := by unfold high; infer_instance

set_option maxHeartbeats 2000000 in
theorem majority : ∀ a b c : Fin 4, ∃ k : Fin 4, ∀ i : Fin 4,
    (high i a ∧ high i b ∨ high i b ∧ high i c ∨ high i c ∧ high i a) → high i k := by
  decide

def low := radius 4 * sin (alpha 4)

theorem low_le : low ≤ base 4 := by
  have h : alpha 4 ≤ π/2-alpha 4 := by norm_num [alpha]; linarith [pi_pos]
  have hs := sin_le_sin_of_le_of_le_pi_div_two (by linarith [(alpha_bounds (m:=4) le_rfl).1])
    (by linarith [(alpha_bounds (m:=4) le_rfl).1]) h
  rw [sin_pi_div_two_sub] at hs
  have hc := (alpha_trig (m:=4) le_rfl).2
  change radius 4 * sin (alpha 4) ≤ 1/2
  unfold radius
  field_simp
  linarith

theorem corner_proj {i k : ℕ} (hk : k < 8) :
    |det (unit (i * (π/4))) (corner k)| = if high i k then base 4 else low := by
  let d := i+8-k
  have hd : (d:ℝ) = i+8-(k:ℝ) := by
    unfold d
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hm : (d:ℝ) = ((d%4:ℕ):ℝ) + 4 * ((d/4:ℕ):ℝ) := by exact_mod_cast (Nat.mod_add_div d 4).symm
  let y := (2*((d%4:ℕ):ℝ)+1)*alpha 4
  have he : det (unit (i*(π/4))) (corner k) =
      -(radius 4 * sin (i*(π/4) - (-alpha 4+k*(π/4)))) := by
    simp [corner,vertex,det,unit,sin_sub]
    ring
  rw [he,abs_neg,abs_mul,abs_of_pos (radius_pos le_rfl)]
  have hz : i*(π/4) - (-alpha 4+k*(π/4)) + 2*π = y + (d/4:ℕ)*π := by
    unfold y alpha
    push_cast
    linarith only [congrArg (fun z : ℝ => z*π) (hd.symm.trans hm)]
  rw [← sin_add_two_pi, hz, sin_add_nat_mul_pi,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  have hc : radius 4 * cos (alpha 4) = base 4 := by
    have := (alpha_trig (m:=4) le_rfl).2
    change 1 / (2*cos (alpha 4)) * cos (alpha 4) = 1/2
    field_simp
  have ha := (alpha_trig (m:=4) le_rfl).1
  have hb := (alpha_trig (m:=4) le_rfl).2
  change _ = if d%4 = 1 ∨ d%4 = 2 then base 4 else low
  have h : d%4 = 0 ∨ d%4 = 1 ∨ d%4 = 2 ∨ d%4 = 3 := by omega
  rcases h with h|h|h|h
  · norm_num [y,h,low,abs_of_pos ha]
  · have hy : y = π/2-alpha 4 := by norm_num [y,h,alpha]; ring
    rw [hy,sin_pi_div_two_sub,abs_of_pos hb,hc,ite_eq_left (Or.inl h)]
  · have hy : y = π/2+alpha 4 := by norm_num [y,h,alpha]; ring
    rw [hy,show sin (π/2 + alpha 4) = cos (alpha 4) by simp [sin_add],abs_of_pos hb,hc,ite_eq_left (Or.inr h)]
  · have hy : y = π-alpha 4 := by norm_num [y,h,alpha]; ring
    rw [hy,sin_pi_sub,abs_of_pos ha]
    norm_num [h,low]

theorem majority_corners {a b c : ℕ} (ha : a < 8) (hb : b < 8) (hc : c < 8) :
    ∃ k < 4, ∀ v ∈ grid 4 0 0,
      |det v (corner a)| + |det v (corner b)| ≤ base 4 + |det v (corner k)| ∧
      |det v (corner b)| + |det v (corner c)| ≤ base 4 + |det v (corner k)| ∧
      |det v (corner c)| + |det v (corner a)| ≤ base 4 + |det v (corner k)| := by
  obtain ⟨k,hk⟩ := majority ⟨a%4,by omega⟩ ⟨b%4,by omega⟩ ⟨c%4,by omega⟩
  refine ⟨k,k.isLt,?_⟩
  rintro _ ⟨i,hi,rfl⟩
  simp only [zero_add,add_zero, Nat.cast_ofNat]
  rw [corner_proj ha,corner_proj hb,corner_proj hc,corner_proj (show k.val < 8 by omega)]
  have hmaj : (high i a ∧ high i b ∨ high i b ∧ high i c ∨ high i c ∧ high i a) → high i k := by
    have h := hk ⟨i%4,by omega⟩
    simp only [high] at h ⊢
    omega
  have aux {p q : Prop} [Decidable p] [Decidable q] (h : p ∧ q → high i k) :
      (if p then base 4 else low) + (if q then base 4 else low) ≤
      base 4 + (if high i k then base 4 else low) := by
    split_ifs <;> first | linarith only [low_le] | exact False.elim (by tauto)
  exact ⟨aux (fun h => hmaj (.inl h)),aux (fun h => hmaj (.inr (.inl h))),
    aux (fun h => hmaj (.inr (.inr h)))⟩

end EvenHulls.Octagon
