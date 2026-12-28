module

public import BoundProof.First45.Localise

@[expose] public section

open Finset LastStretch One31
namespace First45
variable {τ T₁ : ℝ}

/-- `X` is a member of rank `j` for the `j`-th block with error at most `H` -/
structure Cl (γ : ℝ) (r n N d H j : ℕ) (X : Finset ℕ) : Prop where
  le : r*j < N
  jd : j ≤ d
  dP : d - j ≤ N - r*j
  mem : X ∈ rk n d (N-r*j) j
  good : GoodG γ r n N (N-r*j) H X

set_option maxHeartbeats 1000000 in
/-- **Localisation.** -/
theorem localise (h1 : 1 < τ) (hT : 0 < T₁) : ∃ Z : ℕ, 1 ≤ Z ∧ ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1/4 ∧ 1 + 2*γ ≤ τ ∧ 2*γ*(Z+1) ≤ 1 ∧ ∀ ω : ℝ, 0 < ω →
    ∃ H C : ℕ, 1 ≤ H ∧ ∀ r t n N d : ℕ, Reg τ T₁ C r t n N d → ∀ D : Finset (Finset ℕ), Fam r t n d D →
    (∀ j, r*j ≤ N → j ≤ d → Wt r t N d j ≤ D.card) →
    ∃ J : ℕ, ∃ Kf ⊆ D, r*J ≤ Z*t ∧ (∃ X ∈ Kf, Cl γ r n N d H J X) ∧
      (∀ X ∈ Kf, ∃ j : ℕ, |(j:ℝ) - J| ≤ 3*H/γ ∧ Cl γ r n N d H j X) ∧
      ((D \ Kf).card : ℝ) ≤ ω/(3*H/γ+1)^6 * Wt r t N d J ∧
      ∀ j, r*j ≤ N → j ≤ d → Wt r t N d j ≤ 2*(3*H/γ+1) * Wt r t N d J := by
  classical
  obtain ⟨Z, hZ, HF⟩ := far_sum h1 hT
  set γ := min (min (1/(2*((Z:ℝ)+1))) ((τ-1)/2)) (1/4) with hγ
  have g0 : 0 < γ := by have : 0 < τ - 1 := by linarith
                        positivity
  have g1 : γ ≤ 1/4 := min_le_right _ _
  have g2 : 1 + 2*γ ≤ τ := by have := (min_le_left _ _ : γ ≤ _).trans (min_le_right _ _); linarith
  have g3 : 2*γ*(Z+1) ≤ 1 := by
    have : γ ≤ 1/(2*((Z:ℝ)+1)) := (min_le_left _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  clear_value γ
  refine ⟨Z, hZ, γ, g0, g1, g2, g3, fun ω hω => ?_⟩
  obtain ⟨K₀, hK0, HR⟩ := rareG g0 (by linarith)
  set ω₂ := min (1/4) (ω/4) with hω₂
  have w0 : 0 < ω₂ := by positivity
  have w1 : ω₂ ≤ 1/4 := min_le_left _ _
  have w2 : 4*ω₂ ≤ ω := by have : ω₂ ≤ ω/4 := min_le_right _ _
                           linarith
  clear_value ω₂
  obtain ⟨H, hH1, HL⟩ := layer_sum g0 hK0 w0
  set V : ℝ := 3*H/γ + 1 with hV
  have V1 : 1 ≤ V := by have : 0 ≤ 3*(H:ℝ)/γ := by positivity
                        linarith
  obtain ⟨C, hC⟩ := HF (ω₂/V^7) (by positivity)
  refine ⟨H, max C 1, hH1, fun r t n N d R D F hD => ?_⟩
  have hr3 := R.r3; have hN := R.hN; have hr0 := R.r0; have hNR := R.NR
  have hcl : ∀ X ∈ D, ∃ j, r*j ≤ N ∧ (X \ range (N - r*j)).card = j :=
    fun X hX => class_exists F hN (by omega) hX
  choose! c hc1 hc2 using hcl
  have hcd : ∀ X ∈ D, c X ≤ d := fun X hX => by
    rw [← F.card X hX]; exact (hc2 X hX).ge.trans (card_le_card sdiff_subset)
  have hrk : ∀ X ∈ D, X ∈ rk n d (N - r*c X) (c X) := fun X hX => mem_rk.mpr ⟨F.sub X hX, F.card X hX, hc2 X hX⟩
  have hdP : ∀ X ∈ D, d - c X ≤ N - r*c X := fun X hX => by
    have a1 := card_sdiff_add_card_inter X (range (N-r*c X))
    have a2 := card_le_card (inter_subset_right (s₁ := X) (s₂ := range (N-r*c X)))
    rw [card_range] at a2
    rw [hc2 X hX, F.card X hX] at a1; omega
  have hlt : ∀ X ∈ D, r*c X < N := fun X hX => by
    refine lt_of_le_of_ne (hc1 X hX) fun he => ?_
    have a1 := hdP X hX
    have a2 : c X = d := by have := hcd X hX; omega
    rw [a2] at he
    have a3 : (r:ℝ)*d = N := by exact_mod_cast he
    have := R.lo; rw [a3] at this; nlinarith
  set S : ℝ := (D.card : ℝ) with hS
  have hS0 : 0 < S := by
    refine lt_of_lt_of_le ?_ (hD 0 (by simp) (Nat.zero_le _))
    have := Nat.choose_pos (show d ≤ N by have := R.d2; omega)
    unfold Wt; simpa using this
  let E : ℕ → Finset (Finset ℕ) := fun l => D.filter fun X => r*c X ≤ Z*t ∧
    ¬ GoodG γ r n N (N-r*c X) l X ∧ GoodG γ r n N (N-r*c X) (l+1:ℕ) X
  let Kf := D.filter fun X => r*c X ≤ Z*t ∧ GoodG γ r n N (N-r*c X) H X
  have hbase : ∀ X ∈ Kf, Cl γ r n N d H (c X) X := fun X hX => by
    obtain ⟨a, b, e⟩ := mem_filter.mp hX
    exact ⟨hlt X a, hcd X a, hdP X a, hrk X a, e⟩
  have hsplit : D \ Kf ⊆ (((range (d+1)).filter fun j => r*j ≤ N ∧ Z*t < r*j).biUnion fun j => rk n d (N-r*j) j) ∪
      (Ico H (2*n)).biUnion E := by
    intro X hX
    obtain ⟨hX, hn⟩ := mem_sdiff.mp hX
    by_cases hf : Z*t < r*c X
    · exact mem_union_left _ (mem_biUnion.mpr ⟨c X, mem_filter.mpr ⟨mem_range.mpr (by have := hcd X hX; omega), hc1 X hX, hf⟩, hrk X hX⟩)
    · have hf : r*c X ≤ Z*t := by omega
      have hb : ¬ GoodG γ r n N (N-r*c X) H X := fun h => hn (mem_filter.mpr ⟨hX, hf, h⟩)
      have htop : GoodG γ r n N (N-r*c X) (2*n:ℕ) X := by
        have := goodG_top (n := n) (N := N) (r := r) (γ := γ) (by linarith) (N - r*c X) X (by omega) (by omega) (by omega)
        push_cast; exact this
      have hex : ∃ m : ℕ, GoodG γ r n N (N-r*c X) m X := ⟨2*n, htop⟩
      have hm := Nat.find_spec hex
      have hm0 : Nat.find hex ≤ 2*n := Nat.find_min' hex htop
      have hm1 : H < Nat.find hex := by
        by_contra hn
        exact hb (hm.mono (by exact_mod_cast (by omega : Nat.find hex ≤ H)))
      obtain ⟨l, hl⟩ : ∃ l, Nat.find hex = l + 1 := ⟨Nat.find hex - 1, by omega⟩
      rw [hl] at hm hm0 hm1
      exact mem_union_right _ (mem_biUnion.mpr ⟨l, mem_Ico.mpr ⟨by omega, by omega⟩,
        mem_filter.mpr ⟨hX, hf, Nat.find_min hex (by omega), hm⟩⟩)
  have close : ∀ s : ℝ, ∀ X ∈ D, ∀ Y ∈ D, GoodG γ r n N (N-r*c X) s X → GoodG γ r n N (N-r*c Y) s Y →
      c Y ≤ c X + ⌊3*s/γ⌋₊ := by
    intro s X hX Y hY a b
    have h3 := (le_abs_self _).trans (two_rowsG g0 F hN hr3 hY hX (hc1 Y hY) (hc1 X hX) b a)
    have h4 := Nat.lt_floor_add_one (3*s/γ)
    have h5 : (c Y : ℝ) < (c X + ⌊3*s/γ⌋₊ + 1 : ℕ) := by push_cast; linarith
    have := Nat.cast_lt.mp h5; omega
  have hE : ∀ l ∈ Ico H (2*n), ((E l).card : ℝ) ≤ (3*((l:ℝ)+1)/γ+1)*(K₀*Real.exp (-(γ*l/6)))*S := by
    intro l _
    let Cs := (E l).image c
    have hCs : Cs.card ≤ ⌊3*((l+1:ℕ):ℝ)/γ⌋₊ + 1 := by
      refine few_close fun x hx y hy => ?_
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hx
      obtain ⟨Y, hY, rfl⟩ := mem_image.mp hy
      obtain ⟨hX, -, -, gX⟩ := mem_filter.mp hX
      obtain ⟨hY, -, -, gY⟩ := mem_filter.mp hY
      exact close _ X hX Y hY gX gY
    have hcov : E l ⊆ Cs.biUnion fun j => (rk n d (N-r*j) j).filter fun X => ¬ GoodG γ r n N (N-r*j) l X := by
      intro X hX
      obtain ⟨hX', -, hb, -⟩ := mem_filter.mp hX
      exact mem_biUnion.mpr ⟨c X, mem_image_of_mem _ hX, mem_filter.mpr ⟨hrk X hX', hb⟩⟩
    have h2 := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hcov).trans card_biUnion_le)
    rw [Nat.cast_sum] at h2
    refine h2.trans ((sum_le_sum (g := fun _ => K₀*Real.exp (-(γ*l/6))*S) fun j hj => ?_).trans ?_)
    · obtain ⟨X, hX, rfl⟩ := mem_image.mp hj
      obtain ⟨hX', hs, -, -⟩ := mem_filter.mp hX
      have hs' : (r:ℝ)*c X ≤ Z*t := by exact_mod_cast hs
      have ht0 : 0 < t := by
        have a1 := (R.mono (le_max_right _ _)).ht
        omega
      refine (HR r t n N d (c X) (by omega) hN ht0 (hlt X hX') (hcd X hX') (hdP X hX') ?_ ?_ l).trans ?_
      · have : (0:ℝ) ≤ t := Nat.cast_nonneg _
        nlinarith
      · obtain ⟨a, b⟩ := R.x_ge h1.le (hlt X hX')
        rw [le_div_iff₀ a] at b; nlinarith
      · rw [R.card_rank (hc1 X hX') (hcd X hX')]
        gcongr
        exact hD _ (hc1 X hX') (hcd X hX')
    · rw [sum_const, nsmul_eq_mul]
      have h3 : (Cs.card : ℝ) ≤ 3*((l:ℝ)+1)/γ+1 := by
        have a1 : (Cs.card : ℝ) ≤ (⌊3*((l+1:ℕ):ℝ)/γ⌋₊ + 1 : ℕ) := by exact_mod_cast hCs
        have a2 := Nat.floor_le (show 0 ≤ 3*((l+1:ℕ):ℝ)/γ by positivity)
        push_cast at a1 a2 ⊢; linarith
      have h4 : 0 ≤ K₀*Real.exp (-(γ*l/6))*S := by positivity
      calc _ ≤ (3*((l:ℝ)+1)/γ+1) * (K₀*Real.exp (-(γ*l/6))*S) := mul_le_mul_of_nonneg_right h3 h4
        _ = _ := by ring
  have hbad : ((D \ Kf).card : ℝ) ≤ 2*ω₂/V^7*S := by
    have h2 := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hsplit).trans ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le)))
    push_cast at h2
    refine h2.trans ?_
    have a1 : ∑ j ∈ (range (d+1)).filter (fun j => r*j ≤ N ∧ Z*t < r*j), ((rk n d (N-r*j) j).card : ℝ) ≤ ω₂/V^7*S := by
      refine le_trans (le_of_eq ?_) (hC r t n N d (R.mono (le_max_left _ _)) S hD)
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨b1, b2, b3⟩ := mem_filter.mp hj
      exact R.card_rank b2 (by have := mem_range.mp b1; omega)
    have a2 : ∑ l ∈ Ico H (2*n), ((E l).card : ℝ) ≤ ω₂/V^7*S := by
      refine (sum_le_sum hE).trans ?_
      rw [← sum_mul]
      gcongr
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact HL (2*n)
    calc _ ≤ ω₂/V^7*S + ω₂/V^7*S := add_le_add a1 a2
      _ = _ := by ring
  have hKf : S/2 ≤ Kf.card := by
    have h2 := card_sdiff_add_card_eq_card (filter_subset (fun X => r*c X ≤ Z*t ∧ GoodG γ r n N (N-r*c X) H X) D)
    have h2 : ((D \ Kf).card : ℝ) + Kf.card = S := by rw [hS]; exact_mod_cast h2
    have : 2*ω₂/V^7*S ≤ 1/2*S := by
      refine mul_le_mul_of_nonneg_right ?_ hS0.le
      have : 1 ≤ V^7 := one_le_pow₀ V1
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hne : Kf.Nonempty := by
    rw [← card_pos]
    have : (0:ℝ) < Kf.card := by linarith
    exact_mod_cast this
  obtain ⟨X₀, hX₀, hmax⟩ := exists_max_image Kf (fun X => Wt r t N d (c X)) hne
  have hX₀' := mem_filter.mp hX₀
  set J := c X₀ with hJ
  have hSJ : S ≤ 2*V*Wt r t N d J := by
    let Cs := Kf.image c
    have hCs : Cs.card ≤ ⌊3*(H:ℝ)/γ⌋₊ + 1 := by
      refine few_close fun x hx y hy => ?_
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hx
      obtain ⟨Y, hY, rfl⟩ := mem_image.mp hy
      obtain ⟨hX, -, gX⟩ := mem_filter.mp hX
      obtain ⟨hY, -, gY⟩ := mem_filter.mp hY
      exact close _ X hX Y hY gX gY
    have hcov : Kf ⊆ Cs.biUnion fun j => rk n d (N-r*j) j := fun X hX =>
      mem_biUnion.mpr ⟨c X, mem_image_of_mem _ hX, hrk X (mem_filter.mp hX).1⟩
    have h2 := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hcov).trans card_biUnion_le)
    rw [Nat.cast_sum] at h2
    have h3 : ∑ j ∈ Cs, ((rk n d (N-r*j) j).card : ℝ) ≤ ∑ j ∈ Cs, Wt r t N d J := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hj
      have hX' := (mem_filter.mp hX).1
      rw [R.card_rank (hc1 X hX') (hcd X hX')]
      exact hmax X hX
    rw [sum_const, nsmul_eq_mul] at h3
    have h4 : (Cs.card : ℝ) ≤ V := by
      have a1 : (Cs.card : ℝ) ≤ (⌊3*(H:ℝ)/γ⌋₊ + 1 : ℕ) := by exact_mod_cast hCs
      have a2 := Nat.floor_le (show 0 ≤ 3*(H:ℝ)/γ by positivity)
      push_cast at a1; linarith
    have h5 : (Cs.card : ℝ) * Wt r t N d J ≤ V * Wt r t N d J := mul_le_mul_of_nonneg_right h4 Wt_nonneg
    linarith
  refine ⟨J, Kf, filter_subset _ _, hX₀'.2.1, ⟨X₀, hX₀, hbase X₀ hX₀⟩, fun X hX => ⟨c X, ?_, hbase X hX⟩, ?_, fun j a b => (hD j a b).trans hSJ⟩
  · have hX' := mem_filter.mp hX
    exact two_rowsG g0 F hN hr3 hX'.1 hX₀'.1 (hc1 X hX'.1) (hc1 X₀ hX₀'.1) hX'.2.2 hX₀'.2.2
  · refine hbad.trans ?_
    calc 2*ω₂/V^7*S ≤ 2*ω₂/V^7*(2*V*Wt r t N d J) := mul_le_mul_of_nonneg_left hSJ (div_nonneg (by linarith) (pow_nonneg (by linarith) 7))
      _ = 4*ω₂/V^6*Wt r t N d J := by
        have : V ≠ 0 := by linarith
        field_simp; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ Wt_nonneg
        exact div_le_div_of_nonneg_right w2 (pow_nonneg (by linarith) 6)

end First45
