module

public import Joined.Long.Anchor
public import Joined.Long.MeanBound

@[expose] public section

/-! Lemma 33.5 from its statement for the free pairs of a uniform design. -/

open Finset Filter Window
open scoped Topology

namespace WindowLong

/-- The conclusion of 24.4(5) in §33.5: over a uniform design, the free pairs of either
part have squared distances of their coefficient differences to the integers of
total `o(|part| r S²)`. -/
def Stmt_33_5_free (δ₀ : ℝ) : Prop :=
  ∀ s K q, LongCounterexample δ₀ s K q → Tendsto (slopeCost s K q) atTop (𝓝 0) →
    ∀ η : ℝ, 0 < η → ∃ z : ℕ → ℕ, ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      let I := initialSegment (s.params i).n b.m
      ∀ p ∈ [(I, holes (s.params i) (z i)), (Iᶜ, repeats (s.params i) (z i))],
        ∑ H ∈ p.1.powersetCard p.2, ∑ x ∈ p.1 \ H, ∑ y ∈ p.1 \ H,
            intDist ((q i).coeff x - (q i).coeff y) ≤
          (p.1.powersetCard p.2).card * (η * p.1.card * ((s.params i).r * (q i).scale^2))

theorem part_rounding {n : ℕ} (M : Finset (Fin n)) (h : ℕ) (c : Fin n → ℝ) {V η : ℝ}
    (hne : M.Nonempty) (hη : 0 ≤ η) (hη' : η ≤ 1/2) (hV : 0 ≤ V) (hcenter : ∑ x ∈ M, c x = 0)
    (hsq : ∑ x ∈ M, (c x)^2 ≤ V) (hh : 4 * h ≤ M.card) (hm : V ≤ η * M.card)
    (hB : ∑ H ∈ M.powersetCard h, ∑ x ∈ M \ H, ∑ y ∈ M \ H, intDist (c x - c y) ≤
      (M.powersetCard h).card * (η * M.card * V)) :
    ∑ x ∈ M, intDist (c x) ≤ 780 * η * V := by
  have hall := free_pairs_to_all M h (fun x y => intDist (c x - c y))
    (fun _ _ => intDist_nonneg _) hh _ hB
  have h1 := anchor_rounding M c hne (η := 2 * η) (by positivity) (by linarith) hV hcenter hsq (by
    rw [sum_comm]
    refine hall.trans_eq (by ring))
  have hc : (0 : ℝ) < M.card := by exact_mod_cast hne.card_pos
  have h2 : 768 * V^2 / M.card ≤ 768 * η * V := by
    rw [div_le_iff₀ hc]
    have := mul_le_mul_of_nonneg_right hm hV
    nlinarith only [this]
  linarith

theorem rounding_of_free_pairs {δ₀ : ℝ} (hfree : Stmt_33_5_free δ₀) : Stmt_33_5 δ₀ := by
  intro s K q h hc ε hε
  set η := min (1/2) (ε / 1560) with hηdef
  have hη : 0 < η := by positivity
  have hηε : 1560 * η ≤ ε := by
    have := min_le_right (1/2 : ℝ) (ε / 1560); linarith
  obtain ⟨z, hz⟩ := hfree s K q h hc η hη
  obtain ⟨C, -, hF⟩ := long_facts h
  filter_upwards [hz, hF (min (1/8) (η / 6)) (by positivity)] with i hz hF
  set a := s.params i
  set b := Split.pure a (K i) with hb
  set I := initialSegment a.n b.m with hI
  set V := (a.r : ℝ) * (q i).scale^2 with hVdef
  have hr := hF.r_pos
  have hV : 0 ≤ V := by positivity
  have hτ1 : b.α + b.β ≤ 1/8 := hF.rates.trans (min_le_left _ _)
  have hα := hF.alpha_pos
  have hβ := hF.beta_pos
  have hK := hF.K_pos
  have hsc : (q i).scale^2 ≤ η / 6 * K i :=
    hF.scale_le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith))
  have hmn : b.m ≤ a.n := hF.m_le
  have hIcard : I.card = b.m := card_initialSegment hmn
  have hOcard : Iᶜ.card = b.N := by
    rw [card_compl, Fintype.card_fin, hIcard]; rfl
  have hm := hF.m_eq
  have ht : (0 : ℝ) ≤ a.t := by positivity
  have hrK : (a.r : ℝ) * K i ≤ b.m := by rw [hm]; linarith
  have hrKpos : 0 < (a.r : ℝ) * K i := by positivity
  have hNbig : (a.r : ℝ) * K i / 6 ≤ b.N := by
    have h1 := hF.outside_eq
    have h2 := hF.beta_eq
    have h3 := mul_le_mul_of_nonneg_left hF.g_ge hr.le
    have h4 : b.β * b.N ≤ 1 * b.N :=
      mul_le_mul_of_nonneg_right (by linarith) hF.N_pos.le
    linarith
  have hV6 : V ≤ η * (a.r * K i / 6) := by
    have := mul_le_mul_of_nonneg_left hsc hr.le
    linarith
  have hVin : V ≤ η * I.card := by
    rw [hIcard]
    exact hV6.trans (mul_le_mul_of_nonneg_left (by linarith) hη.le)
  have hVout : V ≤ η * Iᶜ.card := by
    rw [hOcard]; exact hV6.trans (mul_le_mul_of_nonneg_left hNbig hη.le)
  have hholes : 4 * holes a (z i) ≤ I.card := by
    rw [hIcard]
    have h1 : (4 * a.t : ℝ) ≤ b.m := by
      have h2 := hF.alpha_eq
      have h3 : b.α * b.m ≤ 1/8 * b.m := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have h2 : 4 * a.t ≤ b.m := by exact_mod_cast h1
    unfold holes; omega
  have hreps : 4 * repeats a (z i) ≤ Iᶜ.card := by
    rw [hOcard]
    have h1 : (4 * (a.t + a.u) : ℝ) ≤ b.N := by
      have h2 := hF.beta_eq
      have h3 : b.β * b.N ≤ 1/8 * b.N := mul_le_mul_of_nonneg_right (by linarith) hF.N_pos.le
      linarith
    have h2 : 4 * ((a.t : ℤ) + a.u) ≤ b.N := by exact_mod_cast h1
    unfold repeats; omega
  have hsum : ∑ x ∈ I, ((q i).coeff x)^2 + ∑ x ∈ Iᶜ, ((q i).coeff x)^2 = V := by
    rw [sum_add_sum_compl]; exact hF.sum_sq
  have hs1 : 0 ≤ ∑ x ∈ I, ((q i).coeff x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hs2 : 0 ≤ ∑ x ∈ Iᶜ, ((q i).coeff x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hneI : I.Nonempty := card_pos.mp (by
    rw [hIcard]; exact_mod_cast hrKpos.trans_le hrK)
  have hneO : Iᶜ.Nonempty := card_pos.mp (by rw [hOcard]; exact_mod_cast hF.N_pos)
  have e1 := part_rounding I (holes a (z i)) (q i).coeff hneI hη.le (min_le_left _ _) hV
    hF.sum_in (by linarith) hholes hVin (hz (I, holes a (z i)) List.mem_cons_self)
  have e2 := part_rounding Iᶜ (repeats a (z i)) (q i).coeff hneO hη.le (min_le_left _ _) hV
    hF.sum_out (by linarith) hreps hVout (hz (Iᶜ, repeats a (z i))
      (List.mem_cons_of_mem _ List.mem_cons_self))
  have htot : ∑ x, ((q i).coeff x - round ((q i).coeff x))^2 =
      ∑ x ∈ I, intDist ((q i).coeff x) + ∑ x ∈ Iᶜ, intDist ((q i).coeff x) :=
    (sum_add_sum_compl I _).symm
  rw [htot, abs_of_nonneg (add_nonneg (sum_nonneg fun _ _ => intDist_nonneg _)
    (sum_nonneg fun _ _ => intDist_nonneg _))]
  change _ ≤ ε * |V|
  rw [abs_of_nonneg hV]
  have := mul_le_mul_of_nonneg_right hηε hV
  linarith

/-- Theorem X2 from the mean bound (33.2) at the two tilts, and the free pair
estimate of Lemma 33.5. -/
theorem long_transition_of_free_pairs {δ₀ : ℝ} (hδ : 0 < δ₀) (hδ' : δ₀ ≤ 1/20)
    (hfull : Stmt_mean_full δ₀) (hmark : Stmt_mean_marked δ₀)
    (hfree : Stmt_33_5_free δ₀) : Stmt_X2 δ₀ :=
  long_transition hδ hδ' hfull hmark (rounding_of_free_pairs hfree)

end WindowLong
