module

public import GeneralPosition.RealPrice

@[expose] public section

namespace Cascade.Scalar
noncomputable section
variable {D c k i : ℕ} {L p u : ℝ}

def slope (c i : ℕ) : ℝ := 1 / (↑(c+2-i):ℝ)

def Table (D c k i : ℕ) (L p : ℝ) :=
  ∃ H : ℕ → ℝ, H 0 ≤ p ∧ H D = 0 ∧
    (∀ z t : ℕ, z ≤ t → t ≤ D → H t + ((t:ℝ)-z)*slope c i ≤ H z) ∧
    (∀ z, z ≤ D → 0 ≤ H z ∧ ∃ j, i ≤ j ∧ j ≤ k ∧ Slope H D c j z ∧
      (j = k ∨ z*(z-1) < j*(j-1)*⌈L⌉₊))

theorem table_base (D c k : ℕ) (L : ℝ) : Table D c k k L (D*slope c k) := by
  let H := fun z : ℕ => ((D:ℝ)-z)*slope c k
  refine ⟨H,by simp [H],by simp [H],?_,?_⟩
  · intro z t _ _
    unfold H
    linarith
  intro z hz
  have hn : (z:ℝ) ≤ D := by exact_mod_cast hz
  refine ⟨mul_nonneg (sub_nonneg.mpr hn) (by unfold slope;positivity),k,le_rfl,
    le_rfl,?_,Or.inl rfl⟩
  intro t _ _
  unfold H slope
  rw [mul_one_div,mul_one_div,← add_div,sub_add_sub_cancel]

theorem Table.price (h : Table D c k 2 L p) (hk : 2 ≤ k) (hc : k ≤ c+1) :
    Price D c k L p := by
  obtain ⟨H,hp,_,hs,ha⟩ := h
  refine ⟨hk,hc,fun z => H (z+1),?_,?_⟩
  · intro z _ hz
    have he := hs 0 (z+1) (Nat.zero_le _) (by omega)
    rw [Nat.cast_zero,sub_zero] at he
    exact (le_add_of_nonneg_right (by unfold slope; positivity)).trans (he.trans hp)
  intro z _ hz
  obtain ⟨hn,j,hj,hk,hj',he⟩ := ha (z+1) (by omega)
  refine ⟨hn,j,hj,hk,?_,by simpa [mul_comm z] using he⟩
  intro t ht hu
  simpa using hj' (t+1) (by omega) (by omega)

theorem Table.prepend (h : Table D c k (i+1) L p)
    (hi : 2 ≤ i) (hic : i ≤ c) (hu : 0 ≤ u) (hd : u ≤ D)
    (hl : u^2 ≤ (i:ℝ)*↑(i-1)*L) :
    Table D c k i L (p-u*(slope c (i+1)-slope c i)) := by
  obtain ⟨H,hp,he,hs,ha⟩ := h
  let g := slope c (i+1)-slope c i
  have hg : 0 ≤ g := by
    apply sub_nonneg.mpr
    unfold slope
    exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < c+2-(i+1)))
      (by exact_mod_cast (by omega : c+2-(i+1) ≤ c+2-i))
  let G := fun z : ℕ => H z - max 0 (u-z)*g
  have ht (z t : ℕ) (hz : z ≤ t) (hd' : t ≤ D) :
      G t + ((t:ℝ)-z)*slope c i ≤ G z := by
    have hz' : (z:ℝ) ≤ t := by exact_mod_cast hz
    have hm : max 0 (u-z) ≤ max 0 (u-t)+((t:ℝ)-z) := by
      apply max_le
      · linarith [le_max_left (0:ℝ) (u-t)]
      linarith [le_max_right (0:ℝ) (u-t)]
    have hh := mul_le_mul_of_nonneg_right hm hg
    unfold G g at *
    linarith only [hh,hs z t hz hd']
  have he' : G D = 0 := by simp [G,he,max_eq_left (sub_nonpos.mpr hd)]
  refine ⟨G,by simp only [G,Nat.cast_zero,sub_zero,max_eq_right hu];exact sub_le_sub hp le_rfl,
    he',ht,?_⟩
  intro z hz
  have hn : 0 ≤ G z := by
    have hh := ht z D hz le_rfl
    rw [he',zero_add] at hh
    exact (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hz)) (by unfold slope;positivity)).trans hh
  obtain ⟨_,j,hj,hk,hj',he⟩ := ha z hz
  refine ⟨hn,?_⟩
  by_cases hu' : (z:ℝ) < u
  · refine ⟨i,le_rfl,by omega,?_,Or.inr ?_⟩
    · intro t ht' ht''
      simpa only [slope,mul_one_div] using ht z t ht' ht''
    have hlt : (↑(z*(z-1)):ℝ) < u^2 := by
      have hle : (↑(z*(z-1)):ℝ) ≤ (z:ℝ)^2 := by
        rw [sq]
        exact_mod_cast Nat.mul_le_mul_left z (Nat.sub_le z 1)
      exact hle.trans_lt (pow_lt_pow_left₀ hu' (Nat.cast_nonneg _) (by decide))
    exact_mod_cast (hlt.trans_le (hl.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _)
      (by positivity))))
  refine ⟨j,by omega,hk,?_,he⟩
  intro t ht' ht''
  have hzt : (z:ℝ) ≤ t := Nat.cast_le.mpr ht'
  simpa only [G,max_eq_left (show u-z ≤ 0 by linarith),max_eq_left (show u-t ≤ 0 by linarith),
    zero_mul,sub_zero] using hj' t ht' ht''

end
end Cascade.Scalar
