module

public import FixedProof.Corner.CubeSum19

@[expose] public section

/-! Proposition 19 with explicit smallness. -/
open Finset
namespace Corner.Cube
open LargeT Near

variable {n d m K : ℕ}

/-- what lies above the cap -/
theorem extra_le {F : Finset (Finset ℕ)} (hF : F ⊆ Cn n d) :
    F.card + (ball n d m K \ F).card ≤ (ball n d m K).card + ∑ j ∈ range d, ((layer n d m (K+(j+1))).filter fun A => A ∈ F).card := by
  classical
  have h1 : F ⊆ (ball n d m K ∩ F) ∪ (range d).biUnion fun j => (layer n d m (K+(j+1))).filter fun A => A ∈ F := by
    intro A hA
    have hC := hF hA
    by_cases h : sz m A ≤ K
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_ball.mpr ⟨hC, h⟩, hA⟩)
    · have := sz_le_card (j := m) hC
      exact mem_union_right _ (mem_biUnion.mpr ⟨sz m A - K - 1, mem_range.mpr (by omega), mem_filter.mpr ⟨mem_layer.mpr ⟨hC, by omega⟩, hA⟩⟩)
  have h3 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have h4 := card_sdiff_add_card_inter (ball n d m K) F
  omega

/-- what is missing below the cap, layer by layer -/
theorem miss_ge (F : Finset (Finset ℕ)) {N : ℕ} (hN : N ≤ K + 1) :
    ∑ l ∈ range N, ((layer n d m (K-l)).filter fun A => A ∉ F).card ≤ (ball n d m K \ F).card := by
  classical
  rw [← card_biUnion]
  · refine card_le_card fun A hA => ?_
    obtain ⟨l, _, hl⟩ := mem_biUnion.mp hA
    obtain ⟨h1, h2⟩ := mem_filter.mp hl
    obtain ⟨h3, h4⟩ := mem_layer.mp h1
    exact mem_sdiff.mpr ⟨mem_ball.mpr ⟨h3, by omega⟩, h2⟩
  · intro l hl l' hl' hne
    have hl := mem_range.mp hl; have hl' := mem_range.mp hl'
    refine disjoint_left.mpr fun A h1 h2 => hne ?_
    have h1 := (mem_layer.mp (mem_filter.mp h1).1).2
    have h2 := (mem_layer.mp (mem_filter.mp h2).1).2
    omega

theorem recover_near (r : ℕ) (hr : 3 ≤ r) : ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1 / 4 ∧ ∃ A₀ : ℝ,
    ∀ (n t d m K : ℕ) (h ε A x y : ℝ), Near r n t d m K h ε A x y → ε ≤ 1 / (10000 * r) → A₀ ≤ A →
    ∀ D : Fin r → Finset (Finset ℕ), Rows n t d D → (∀ i, Out n m (D i)) → (ball n d m K).card ^ r ≤ ∏ i, (D i).card →
    (∀ i, (((layer n d m K).filter fun A => A ∉ D i).card : ℝ) ≤ ζ * (layer n d m K).card) → ∀ i, D i = ball n d m K := by
  classical
  have r3 : (3:ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0:ℝ) < r := by linarith
  obtain ⟨C₂, hC₂, A₂, hT⟩ := tail r hr
  obtain ⟨C₃, hC₃, A₃, hU⟩ := up_layers r hr
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (2 * (r - 1)) ^ 4 * C₃ + C₂ := ⟨_, rfl⟩
  have k0 : (0:ℝ) < (2 * (r - 1)) ^ 4 := by have : (0:ℝ) < r - 1 := by linarith
                                            positivity
  have C0 : 0 < C := by rw [hC]; positivity
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = Real.exp (-(36 * r)) / (2 * (r * (C * (r + 4)))) := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; positivity
  refine ⟨min (1 / 5) (Real.exp (50 / 3 * Real.log g) / r), by positivity, (min_le_left _ _).trans_lt (by norm_num),
    max (max (256 * r) A₂) A₃, fun n t d m K h ε A x y P he hA D hD hO hprod hmiss => ?_⟩
  have hA1 := (le_max_left (256 * (r:ℝ)) A₂).trans ((le_max_left _ _).trans hA)
  have A1 : 1 ≤ A := by linarith
  have hr1 : 0 < r := by omega
  have h0 := P.h0
  obtain ⟨W0, hU⟩ := hU n t d m K h ε A x y P he ((le_max_right _ _).trans hA)
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (layer n d m K).card := ⟨_, rfl⟩
  have split : ∀ (i : Fin r) k, (((layer n d m k).filter fun A => A ∈ D i).card : ℝ) + ((layer n d m k).filter fun A => A ∉ D i).card = (layer n d m k).card :=
    fun i k => by exact_mod_cast card_filter_add_card_filter_not (s := layer n d m k) (fun A => A ∈ D i)
  have hhalf : ∀ i, ((layer n d m K).card : ℝ) ≤ 2 * ((layer n d m K).filter fun A => A ∈ D i).card := fun i => by
    have h1 := (hmiss i).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) W0.le)
    linarith [split i K]
  have hT := hT n t d m K h ε A x y P he ((le_max_right _ _).trans ((le_max_left _ _).trans hA)) D hD hhalf
  obtain ⟨t0, -, -, t3⟩ := P.th_bd he
  -- the shares
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ : ℕ, l₀ = ⌊1 / h⌋₊ := ⟨_, rfl⟩
  have near : ∀ l ≤ l₀, (l:ℝ) * h ≤ 1 := fun l hl => by
    have : (l:ℝ) ≤ 1 / h := (Nat.cast_le.mpr hl).trans (by rw [hl₀]; exact Nat.floor_le (by positivity))
    rwa [le_div_iff₀ h0] at this
  have l1 : 1 / h ≤ l₀ + 1 := by rw [hl₀]; exact (Nat.lt_floor_add_one _).le
  have Lpos : ∀ l : ℕ, l * h ≤ 1 → (0:ℝ) < (layer n d m (K-l)).card := fun l hl =>
    lt_of_lt_of_le (by positivity) (P.low_layers he A1 hl).2.2
  obtain ⟨M, hM⟩ : ∃ M : Fin r → ℕ → ℝ, ∀ i l, M i l = (((layer n d m (K-l)).filter fun A => A ∉ D i).card : ℝ) / (layer n d m (K-l)).card :=
    ⟨_, fun _ _ => rfl⟩
  have M0 : ∀ i l, 0 ≤ M i l := fun i l => by rw [hM]; positivity
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℕ → ℝ, ∀ l, Δ l = ∑ i, M i l := ⟨_, fun _ => rfl⟩
  have Δ0 : ∀ l, 0 ≤ Δ l := fun l => by rw [hΔ]; exact sum_nonneg fun i _ => M0 i l
  have step : ∀ l, l + 1 ≤ l₀ → Δ (l + 1) ≤ Δ l := fun l hl => by
    rw [hΔ, hΔ]; refine sum_le_sum fun i _ => ?_
    rw [hM, hM]; exact miss_mono P he A1 (near _ hl) (hO i) Lpos
  have anti : ∀ k l, l ≤ k → k ≤ l₀ → Δ k ≤ Δ l := by
    intro k l hkl
    induction k, hkl using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ k _ ih => intro hk; exact (step k hk).trans (ih (by omega))
  have small : ∀ l ≤ l₀, 0 < Δ l → Real.exp (3 / 50 * Real.log (Δ l)) ≤ g := by
    intro l hl hpos
    have h1 : Δ l ≤ Real.exp (50 / 3 * Real.log g) := by
      refine (anti l 0 (Nat.zero_le _) hl).trans ?_
      rw [hΔ]
      have : ∀ i ∈ univ, M i 0 ≤ Real.exp (50 / 3 * Real.log g) / r := fun i _ => by
        rw [hM, Nat.sub_zero, div_le_iff₀ W0]
        exact (hmiss i).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) W0.le)
      refine (sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
      rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
    have h2 := (Real.log_le_iff_le_exp hpos).mpr h1
    calc _ ≤ Real.exp (Real.log g) := Real.exp_le_exp.mpr (by linarith)
      _ = g := Real.exp_log g0
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ l ∈ range (l₀ + 1), Δ l := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; exact sum_nonneg fun l _ => Δ0 l
  -- extras of one row
  have ext : ∀ i, ∑ j ∈ range d, (((layer n d m (K+(j+1))).filter fun A => A ∈ D i).card : ℝ) ≤ C * W * g * ((r + 4) * S) := by
    intro i
    have hq : (((r - 1 : ℕ) : ℝ)) + 5 = r + 4 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hS, ← hq]
    refine sum_up (q := r - 1) (by omega) Δ0 (fun l hl => anti l₀ l hl le_rfl) (κ := 3 / 100 * th r h) (by positivity) ?_ (by norm_num)
      (by have := hW ▸ W0; positivity) (fun j l hl hj => ?_) d
    · have h1 : h * 15 ≤ th r h := by nlinarith
      have h2 : 1 / (3 / 100 * th r h) ≤ 20 / 9 * (1 / h) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) h0]; linarith
      have : (0:ℝ) ≤ l₀ := Nat.cast_nonneg _
      linarith
    · have hδ : ∀ i, (((layer n d m (K-l)).filter fun A => A ∉ D i).card : ℝ) ≤ Δ l * (layer n d m (K-l)).card := fun i => by
        rw [← div_le_iff₀ (Lpos l (near l hl)), ← hM, hΔ]
        exact single_le_sum (f := fun i => M i l) (fun i _ => M0 i l) (mem_univ i)
      have a1 := pairs_all P he hA1 (near l hl) hD hO (Δ0 l) hδ i hj
      have a2 := hT i (j + 1)
      have a3 := hU (j + 1)
      rw [← hW] at a2 a3
      have := inter (T := th r h * ((j + 1 : ℕ) : ℝ)) C0.le (hW ▸ W0.le) (Δ0 l) (small l hl) (E := (((layer n d m (K+(j+1))).filter fun A => A ∈ D i).card : ℝ)) ?_ ?_
      · rw [show 3 / 100 * th r h * ((j + 1 : ℕ) : ℝ) = 3 / 100 * (th r h * ((j + 1 : ℕ) : ℝ)) by ring]; exact this
      · calc _ ≤ _ := a1
          _ ≤ (2 * (r - 1)) ^ 4 * Δ l ^ 2 * (C₃ * Real.exp (11 / 25 * th r h * ((j + 1 : ℕ) : ℝ)) * W) := mul_le_mul_of_nonneg_left a3 (by positivity)
          _ = ((2 * (r - 1)) ^ 4 * C₃) * (W * (Δ l ^ 2 * Real.exp (11 / 25 * (th r h * ((j + 1 : ℕ) : ℝ))))) := by
              rw [← mul_assoc (11 / 25 : ℝ)]; ring
          _ ≤ C * (W * (Δ l ^ 2 * Real.exp (11 / 25 * (th r h * ((j + 1 : ℕ) : ℝ))))) :=
              mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (by have := hW ▸ W0; positivity)
          _ = _ := by ring
      · calc _ ≤ _ := a2
          _ = C₂ * (W * Real.exp (-(14 / 25 * (th r h * ((j + 1 : ℕ) : ℝ))))) := by rw [← mul_assoc (14 / 25 : ℝ)]; ring
          _ ≤ C * (W * Real.exp (-(14 / 25 * (th r h * ((j + 1 : ℕ) : ℝ))))) :=
              mul_le_mul_of_nonneg_right (by rw [hC]; linarith [mul_pos k0 hC₃]) (by have := hW ▸ W0; positivity)
          _ = _ := by ring
  -- what is missing
  have miss : Real.exp (-(36 * r)) * W * S ≤ ∑ i, ((ball n d m K \ D i).card : ℝ) := by
    have h1 : ∀ i, ∑ l ∈ range (l₀ + 1), Real.exp (-(36 * r)) * W * M i l ≤ ((ball n d m K \ D i).card : ℝ) := fun i => by
      have hlK := (P.low_layers he A1 (near l₀ le_rfl)).1
      have h4 : ∑ l ∈ range (l₀ + 1), (((layer n d m (K-l)).filter fun A => A ∉ D i).card : ℝ) ≤ ((ball n d m K \ D i).card : ℝ) := by
        exact_mod_cast miss_ge (n := n) (d := d) (m := m) (D i) (show l₀ + 1 ≤ K + 1 by omega)
      refine le_trans (sum_le_sum fun l hl => ?_) h4
      have hl := near l (Nat.lt_succ_iff.mp (mem_range.mp hl))
      have h2 := (P.low_layers he A1 hl).2.2
      rw [← hW] at h2
      have h3 : Real.exp (-(36 * r)) * W ≤ (layer n d m (K-l)).card := by
        refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hW ▸ W0.le)) h2
        have := mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ 36 * r by positivity); linarith
      refine (mul_le_mul_of_nonneg_right h3 (M0 i l)).trans (le_of_eq ?_)
      rw [hM]; field_simp [(Lpos l hl).ne']
    calc _ = ∑ i, ∑ l ∈ range (l₀ + 1), Real.exp (-(36 * r)) * W * M i l := by
          rw [sum_comm, hS, mul_sum]; exact sum_congr rfl fun l _ => by rw [hΔ, mul_sum]
      _ ≤ _ := sum_le_sum fun i _ => h1 i
  -- the balance
  have bal : ∑ i, ((ball n d m K \ D i).card : ℝ) ≤ ∑ i, ∑ j ∈ range d, (((layer n d m (K+(j+1))).filter fun A => A ∈ D i).card : ℝ) := by
    have h1 := sum_ge_of_prod hr1 hprod
    have h2 := sum_le_sum fun i (_ : i ∈ univ) => extra_le (m := m) (K := K) (hD.1 i)
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
    have h3 : ∑ i, (ball n d m K \ D i).card ≤ ∑ i, ∑ j ∈ range d, ((layer n d m (K+(j+1))).filter fun A => A ∈ D i).card := by omega
    exact_mod_cast h3
  have W0' : 0 < W := hW ▸ W0
  have tot : ∑ i, ∑ j ∈ range d, (((layer n d m (K+(j+1))).filter fun A => A ∈ D i).card : ℝ) ≤ Real.exp (-(36 * r)) * W * S / 2 := by
    refine (sum_le_card_nsmul _ _ _ fun i _ => ext i).trans (le_of_eq ?_)
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul, hg]; field_simp
  have Z : ∑ i, ((ball n d m K \ D i).card : ℝ) ≤ 0 := by linarith
  have Z2 : Real.exp (-(36 * r)) * W * S ≤ 0 := by linarith
  have mz : ∀ i, ball n d m K ⊆ D i := fun i => by
    have := (single_le_sum (f := fun i => ((ball n d m K \ D i).card : ℝ)) (fun i _ => Nat.cast_nonneg _) (mem_univ i)).trans Z
    rw [← sdiff_eq_empty_iff_subset, ← card_eq_zero]
    exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
  intro i
  refine eq_ball (hD.1 i) (card_le_card (mz i)) fun j => ?_
  by_cases hj : j < d
  · have e2 := (single_le_sum (f := fun i => ∑ j ∈ range d, (((layer n d m (K+(j+1))).filter fun A => A ∈ D i).card : ℝ))
      (fun i _ => sum_nonneg fun j _ => Nat.cast_nonneg _) (mem_univ i)).trans (tot.trans (by linarith : _ ≤ (0:ℝ)))
    have := (single_le_sum (f := fun j => (((layer n d m (K+(j+1))).filter fun A => A ∈ D i).card : ℝ)) (fun j _ => Nat.cast_nonneg _) (mem_range.mpr hj)).trans e2
    exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
  · have := (card_filter_le (layer n d m (K+(j+1))) fun A => A ∈ D i).trans_eq (layer_big (by omega))
    omega

end Corner.Cube
