module

public import Joined.Recover.StarProjection

@[expose] public section

open Finset LastStretch

namespace Window.Recover

set_option maxHeartbeats 900000 in
/-- Project the selected mark-count event onto the unmarked population.
For one mark the rank probability is at most the mean mark count. -/
theorem star_marked_pool {V H : Finset ℕ} {k y : ℕ} {G : Finset ℕ → Prop}
    (hk : 2 ≤ k) (hy : y ∈ V) (hH : H ⊆ V) (hyH : y ∉ H)
    (γ κ : ℝ) (hγ : 0 < γ) (hγκ : γ ≤ κ/2)
    (hmean : avg V k (passRow G) = γ)
    (hmark : ∀ x ∈ H, κ ≤ avg (V.erase x) (k-1) (fun A => passRow G (insert x A)))
    (hlink : avg (V.erase y) (k-1) (fun A => passRow G (insert y A)) ≤ γ)
    (hsmall : (γ/(κ-γ)^2)^2/2 ≤ γ/4) (hrate : (k : ℝ)/V.card ≤ 1/12)
    (hsize : k ≤ ((V.erase y) \ H).card) :
    let U := (V.erase y) \ H
    ∃ z ≤ 1, let C := fun A => ∃ J ∈ H.powersetCard z, G (A ∪ J)
      (z = 0 → γ/3 ≤ avg U k (passRow C)) ∧
      (z = 1 → κ^2/12 ≤ avg U (k-1) (passRow C)) := by
  classical
  dsimp only
  let U := (V.erase y) \ H
  have hH' : H ⊆ V.erase y := fun x hx => mem_erase.mpr ⟨fun h => hyH (h ▸ hx),hH hx⟩
  have hUV : U ∪ H = V.erase y := sdiff_union_of_subset hH'
  have hUV' : U ∪ H ⊆ V := hUV ▸ erase_subset y V
  have hU : U ⊆ V.erase y := sdiff_subset
  have hkV : k ≤ V.card := hsize.trans ((card_le_card hU).trans (card_le_card (erase_subset _ _)))
  have hk' : k-1+1=k := by omega
  have hkR : ((k-1 : ℕ) : ℝ)+1=k := by exact_mod_cast hk'
  have hγκ' : γ < κ := by linarith
  have hκ : 0 < κ := by linarith
  have hV : (0 : ℝ) < V.card := by exact_mod_cast card_pos.mpr ⟨y,hy⟩
  let μ : ℝ := (k : ℝ)*H.card/V.card
  have hμ : μ ≤ γ/(κ-γ)^2 := by
    have hh := star_marked_labels V H (k-1) hH (by rwa [hk']) (passRow G)
      (fun A => by by_cases h : G A <;> simp [passRow,h])
      (fun A => by by_cases h : G A <;> simp [passRow,h]) γ κ hγκ'
      (by rw [hk',hmean]) hmark
    simpa only [μ,hkR] using hh
  obtain ⟨z,hz,hchosen⟩ := star_marked_choice hk hkV hy hH γ κ hγ hγκ' hmean hmark hlink hsmall hrate
  have hmass : γ/3 ≤ avg V k (passRow (fun X => G X ∧ X ⊆ U ∪ H ∧ (X ∩ H).card = z)) := by
    refine hchosen.trans (avg_mono fun X hXV _ => ?_)
    rw [hUV]
    have he : X ⊆ V.erase y ↔ y ∉ X :=
      ⟨fun h hyX => notMem_erase _ _ (h hyX),
        fun h x hx => mem_erase.mpr ⟨fun hh => h (hh ▸ hx),hXV hx⟩⟩
    by_cases h : G X ∧ y ∉ X ∧ (X ∩ H).card = z
    · have h' : G X ∧ X ⊆ V.erase y ∧ (X ∩ H).card = z := ⟨h.1,he.mpr h.2.1,h.2.2⟩
      simp [passRow,h,h']
    · have h' : ¬ (G X ∧ X ⊆ V.erase y ∧ (X ∩ H).card = z) :=
        fun hh => h ⟨hh.1,he.mp hh.2.1,hh.2.2⟩
      simp [passRow,h,h']
  let C := fun A => ∃ J ∈ H.powersetCard z, G (A ∪ J)
  refine ⟨z,hz,?_,?_⟩
  · intro hz0
    subst z
    have hrank : (U.card.choose (k-0) : ℝ) * H.card.choose 0 ≤ 1 * V.card.choose k := by
      simp only [Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one,one_mul]
      exact_mod_cast Nat.choose_le_choose k ((card_le_card hU).trans (card_le_card (erase_subset _ _)))
    have hh := star_projection_density hUV' k 0 hkV (by simpa using hsize) (by omega)
      G 1 (γ/3) (by norm_num) (by positivity) hrank hmass
    simpa only [div_one,Nat.sub_zero,C] using hh
  · intro hz1
    subst z
    have hHp : 1 ≤ H.card := by
      by_contra! hh
      have hE : H = ∅ := card_eq_zero.mp (by omega)
      rw [hE] at hchosen
      have hnil : avg V k (passRow (fun A => G A ∧ y ∉ A ∧ (A ∩ ∅).card = 1)) = 0 := by
        simp [passRow,avg]
      rw [hnil] at hchosen
      linarith
    have hμp : 0 < μ := by
      dsimp [μ]
      have : 0 < (H.card : ℝ) := by exact_mod_cast hHp
      have : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      positivity
    have hUcard : U.card ≤ V.card-1 := by
      simpa only [card_erase_of_mem hy] using card_le_card hU
    have hprod : (V.card : ℝ) * (V.card-1).choose (k-1) = (V.card.choose k : ℝ) * k := by
      have h := Nat.add_one_mul_choose_eq (V.card-1) (k-1)
      rw [show V.card-1+1=V.card by have := card_pos.mpr ⟨y,hy⟩; omega,hk'] at h
      exact_mod_cast h
    have hrank : (U.card.choose (k-1) : ℝ) * H.card.choose 1 ≤ μ * V.card.choose k := by
      simp only [Nat.choose_one_right]
      dsimp [μ]
      rw [div_mul_eq_mul_div, le_div_iff₀ hV]
      have h1 : (U.card.choose (k-1) : ℝ) ≤ (V.card-1).choose (k-1) := by
        exact_mod_cast Nat.choose_le_choose (k-1) hUcard
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (H.card : ℝ)*V.card by positivity)
      have h3 := congrArg (fun w : ℝ => w * H.card) hprod
      nlinarith only [h2,h3]
    have hproj := star_projection_density hUV' k 1 hkV ((Nat.sub_le _ _).trans hsize)
      hHp G μ (γ/3) hμp (by positivity) hrank hmass
    have hbnd : κ^2/12 ≤ (γ/3)/μ := by
      rw [le_div_iff₀ hμp]
      have hsq := pow_le_pow_left₀ (show 0 ≤ κ/2 by positivity)
        (show κ/2 ≤ κ-γ by linarith) 2
      have hprod' := (le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < κ-γ))).mp hμ
      have hh := mul_le_mul_of_nonneg_left hsq hμp.le
      nlinarith only [hprod',hh]
    exact hbnd.trans hproj

end Window.Recover
