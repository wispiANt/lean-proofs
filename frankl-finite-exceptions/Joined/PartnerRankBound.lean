module

public import Joined.CrossingAtoms
public import Joined.RankCrossCount
public import Joined.WitnessCrossing

@[expose] public section

open Finset Window

namespace WindowRanks

/-- The crossing and weighted-rank conclusions of §22.3(3) once the
accepted partner rows with the stated deterministic envelope have
been selected. The exponential error is explicit. -/
theorem rank_weight_bound_of_partner_envelope :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Parameters) (b : Split a) (D : Family a.n),
      Shifted D → Admissible a D →
      ∀ (q shift s' j : ℕ), q + 1 = a.r → b.m = width a b.K + shift →
        b.m ≤ a.n → b.K ≤ a.d → b.K + j ≤ b.m → j ≤ b.g → b.g ≤ b.N →
        8 ≤ b.K → 8 ≤ b.g →
        0 < b.a → b.a ≤ 1 / 8 → 0 < b.e → b.e ≤ 1 / 8 →
        0 ≤ b.ell → 8 * b.ell ≤ 1 / 2 →
        ∀ slope error : ℝ, slope + slope ≤ b.α → slope + slope ≤ b.β →
          bernoulliLogMGF b.a (8 * b.ell) ≤ 8 * b.ell * slope →
          bernoulliLogMGF b.e (-(8 * b.ell)) ≤ 8 * b.ell * slope →
          ∀ B : Fin q → Row a.n, (∀ i, B i ∈ b.rank (-(s' : ℤ)) ∧ B i ∈ D) →
          (∀ y ≤ b.m,
            prefixTotal B b.m - prefixTotal B (b.m - y) -
              (q : ℝ) * b.a * y ≤ error + slope * y) →
          (∀ y ≤ b.N,
            -(error + slope * y) ≤
              prefixTotal B (b.m + y) - prefixTotal B b.m - (q : ℝ) * b.e * y) →
          b.W j * b.p D j ≤ C * b.W 0 *
            Real.exp (-(7 * b.ell * j) + 8 * b.ell * ((shift : ℝ) + q * s' + error)) := by
  obtain ⟨C₀, hC₀, hcross⟩ := normalized_original_crossing
  obtain ⟨C₁, hC₁, hatom⟩ := endpointAtom_small_rate_bound
  obtain ⟨c, hc, hcentral⟩ := endpointAtom_mean_lower
  refine ⟨2 * C₀ * C₁ / (c * c), by positivity, ?_⟩
  intro a b D hD hAdm q shift s' j hq hsplit hm hK hin hjg hout hK8 hg8 ha ha8 he he8 hℓ htlim
    slope error hα hβ hψ₁ hψ₂ B hB hleft hright
  let t := 8 * b.ell
  let ε := (shift : ℝ) + q * s' + error
  let Δ := Real.exp (-t * j + t * ε)
  let U := endpointHits b.m (b.K + j) (fun y k =>
    t * (((b.K + j : ℕ) : ℝ) - b.a * b.m) + (y : ℝ) * (t * slope) - t * ε ≤
      t * ((k : ℝ) - b.a * y))
  let V := endpointHits b.N (b.g - j) (fun y k =>
    -t * (((b.g - j : ℕ) : ℝ) - b.e * b.N) + (y : ℝ) * (t * slope) - t * ε ≤
      -t * ((k : ℝ) - b.e * y))
  have ht : 0 ≤ t := by unfold t; positivity
  have hab : b.a ∈ Set.Ioo 0 1 := ⟨ha, by linarith⟩
  have heb : b.e ∈ Set.Ioo 0 1 := ⟨he, by linarith⟩
  have hmpos : 0 < (b.m : ℝ) := by
    have hm' : 0 < b.m := by omega
    exact_mod_cast hm'
  have hnpos : 0 < (b.N : ℝ) := by
    have hn' : 0 < b.N := by omega
    exact_mod_cast hn'
  have hmeanI : b.a * b.m = b.K := div_mul_cancel₀ _ hmpos.ne'
  have hmeanO : b.e * b.N = b.g := div_mul_cancel₀ _ hnpos.ne'
  have hCover : ∀ X ∈ b.rank j ∩ D, insidePositions b X ∈ U ∨ outsidePositions b X ∈ V := by
    intro X hX
    obtain ⟨hXj, hXD⟩ := mem_inter.mp hX
    have hXi : prefixCount b.m X = b.K + j := by
      have hh := (mem_filter.mp hXj).2
      unfold Split.offset at hh
      omega
    have hXc := mem_slice.mp (mem_filter.mp hXj).1
    have hXo : (outsidePositions b X).card = b.g - j := by
      rw [outsidePositions_card, hXc, hXi, Split.g]
      omega
    have hw := witness_forces_rank_crossing b D hD hAdm hq hsplit (j : ℤ) X B hXj
      (fun i => (hB i).1) hXD (fun i => (hB i).2) slope error hα hβ hleft hright
    rcases hw with ⟨y, hy, hcrossing⟩ | ⟨y, hy, hcrossing⟩
    · left
      refine mem_endpointHits.mpr ⟨mem_powersetCard.mpr
        ⟨insidePositions_subset b X, (insidePositions_card b X).trans hXi⟩,
        y, mem_Icc.mpr ⟨Nat.zero_le _, hy⟩, ?_⟩
      rw [insidePositions_prefixCount b X hy, Nat.cast_sub]
      · rw [hmeanI]
        have hs := mul_le_mul_of_nonneg_left hcrossing ht
        push_cast at hs ⊢
        dsimp [ε] at *
        linarith only [hs]
      · apply card_le_card
        intro z hz
        have ⟨hzX, hzy⟩ := mem_inter.mp hz
        exact mem_inter.mpr ⟨hzX, mem_initialSegment.mpr
          ((mem_initialSegment.mp hzy).trans_le (Nat.sub_le ..))⟩
    · right
      refine mem_endpointHits.mpr ⟨mem_powersetCard.mpr
        ⟨outsidePositions_subset b X, hXo⟩, y, mem_Icc.mpr ⟨Nat.zero_le _, hy⟩, ?_⟩
      have hpre : prefixCount b.m X ≤ prefixCount (b.m + y) X := by
        apply card_le_card
        intro z hz
        have ⟨hzX, hzI⟩ := mem_inter.mp hz
        exact mem_inter.mpr ⟨hzX, mem_initialSegment.mpr
          ((mem_initialSegment.mp hzI).trans_le (Nat.le_add_right ..))⟩
      rw [outsidePositions_prefixCount, Nat.cast_sub hpre, hmeanO]
      simp only [Nat.cast_sub hjg]
      have hs := mul_le_mul_of_nonneg_left hcrossing ht
      dsimp [ε] at *
      push_cast at hs ⊢
      linarith only [hs]
  let I := endpointAtom b.m (b.K + j) b.a
  let O := endpointAtom b.N (b.g - j) b.e
  let I₀ := endpointAtom b.m b.K b.a
  let O₀ := endpointAtom b.N b.g b.e
  let S := Real.sqrt (b.K : ℝ)
  let T := Real.sqrt (b.g : ℝ)
  let IU := (U.card : ℝ) * bernoulliPoint b.m (b.K + j) b.a
  let OV := (V.card : ℝ) * bernoulliPoint b.N (b.g - j) b.e
  have hrI : 8 ≤ (b.m : ℝ) * b.a := by
    rw [mul_comm, hmeanI]
    exact_mod_cast hK8
  have hrO : 8 ≤ (b.N : ℝ) * b.e := by
    rw [mul_comm, hmeanO]
    exact_mod_cast hg8
  have hS : 0 < S := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < b.K by omega))
  have hT : 0 < T := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < b.g by omega))
  have hIcross : IU * S ≤ C₀ * Δ := by
    have hrw : ((b.K + j : ℕ) : ℝ) - b.a * b.m = j := by
      push_cast
      rw [hmeanI]
      ring
    have h := hcross b.m (b.K + j) hin b.a t (t * ε) (t * slope) ha ha8 hrI
      (by rwa [abs_of_nonneg ht]) hψ₁
    rw [hrw, mul_comm (b.m : ℝ) b.a, hmeanI] at h
    have h' : IU ≤ C₀ / S * Δ := by
      unfold IU U Δ bernoulliPoint
      rw [hrw]
      simpa only [mul_assoc, S] using h
    exact (le_div_iff₀ hS).mp (h'.trans_eq (by ring))
  have hOcross : OV * T ≤ C₀ * Δ := by
    have hrw : ((b.g - j : ℕ) : ℝ) - b.e * b.N = -(j : ℝ) := by
      rw [Nat.cast_sub hjg, hmeanO]
      ring
    have h := hcross b.N (b.g - j) ((Nat.sub_le _ _).trans hout) b.e (-t) (t * ε) (t * slope)
      he he8 hrO (by rwa [abs_neg, abs_of_nonneg ht]) hψ₂
    rw [hrw, mul_comm (b.N : ℝ) b.e, hmeanO] at h
    have h' : OV ≤ C₀ / T * Δ := by
      unfold OV V Δ bernoulliPoint
      rw [hrw]
      simpa only [mul_assoc, neg_neg, mul_neg, T, neg_mul] using h
    exact (le_div_iff₀ hT).mp (h'.trans_eq (by ring))
  have hIatom : I * S ≤ C₁ := by
    have h := hatom b.m (b.K + j) b.a ha (by linarith) (by linarith only [hrI])
    rwa [mul_comm (b.m : ℝ) b.a, hmeanI] at h
  have hOatom : O * T ≤ C₁ := by
    have h := hatom b.N (b.g - j) b.e he (by linarith) (by linarith only [hrO])
    rwa [mul_comm (b.N : ℝ) b.e, hmeanO] at h
  have hkhalf : 2 * b.K ≤ b.m := by
    have hh := mul_le_mul_of_nonneg_right ha8 hmpos.le
    rw [hmeanI] at hh
    exact_mod_cast (show (2 : ℝ) * b.K ≤ b.m by linarith)
  have hghalf : 2 * b.g ≤ b.N := by
    have hh := mul_le_mul_of_nonneg_right he8 hnpos.le
    rw [hmeanO] at hh
    exact_mod_cast (show (2 : ℝ) * b.g ≤ b.N by linarith)
  have hI₀ : c ≤ I₀ * S := hcentral b.m b.K (by omega) hkhalf
  have hO₀ : c ≤ O₀ * T := hcentral b.N b.g (by omega) hghalf
  have hmass : b.p D j * (I * O) ≤ IU * O + I * OV :=
    rank_cross_atom_bound b D j hm hK hjg hin ((Nat.sub_le _ _).trans hout)
      ⟨ha.le, hab.2.le⟩ ⟨he.le, heb.2.le⟩ U V hCover
  have hIpos : 0 ≤ I := by
    unfold I endpointAtom
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg ha.le _))
      (pow_nonneg (sub_nonneg.mpr hab.2.le) _)
  have hOVpos : 0 ≤ OV := by
    unfold OV bernoulliPoint
    exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg he.le _) (pow_nonneg (sub_nonneg.mpr heb.2.le) _))
  have hmass' : b.p D j * (I * O) * (S * T) ≤ 2 * C₀ * C₁ * Δ := by
    calc
      _ ≤ (IU * O + I * OV) * (S * T) := mul_le_mul_of_nonneg_right hmass (mul_nonneg hS.le hT.le)
      _ = (IU * S) * (O * T) + (I * S) * (OV * T) := by ring
      _ ≤ (C₀ * Δ) * C₁ + C₁ * (C₀ * Δ) := add_le_add
        (mul_le_mul hIcross hOatom (mul_nonneg (by
          unfold O endpointAtom
          exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg he.le _))
            (pow_nonneg (sub_nonneg.mpr heb.2.le) _)) hT.le) (by positivity))
        (mul_le_mul hIatom hOcross (mul_nonneg hOVpos hT.le) hC₁.le)
      _ = _ := by ring
  have hid : b.W 0 * (I * O) * Real.exp (b.ell * j) = b.W j * (I₀ * O₀) :=
    weighted_rank_odds_conversion b j hm hK hjg hin hout hab heb
  have hWp : 0 ≤ b.W j * b.p D j := by unfold Split.W Split.p; positivity
  have hmult : b.W j * b.p D j * (c * c) ≤
      (b.W 0 * Real.exp (b.ell * j)) * (2 * C₀ * C₁ * Δ) := by
    calc
      b.W j * b.p D j * (c * c) ≤ (b.W j * b.p D j) * ((I₀ * S) * (O₀ * T)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hI₀ hO₀ hc.le (hc.trans_le hI₀).le) hWp
      _ = (b.W 0 * Real.exp (b.ell * j)) * (b.p D j * (I * O) * (S * T)) := by
        linear_combination -(b.p D j * (S * T)) * hid
      _ ≤ (b.W 0 * Real.exp (b.ell * j)) * (2 * C₀ * C₁ * Δ) :=
        mul_le_mul_of_nonneg_left hmass' (by unfold Split.W; positivity)
  have hdiv := (le_div_iff₀ (mul_pos hc hc)).mpr hmult
  have hfinal : (b.W 0 * Real.exp (b.ell * j) * (2 * C₀ * C₁ * Δ)) / (c * c) =
        2 * C₀ * C₁ / (c * c) * b.W 0 * Real.exp (-(7 * b.ell * j) + 8 * b.ell * ε) := by
    calc
      _ = (2 * C₀ * C₁ / (c * c)) * b.W 0 *
          (Real.exp (b.ell * j) * Real.exp (-t * j + t * ε)) := by unfold Δ; ring_nf
      _ = _ := by
        rw [← Real.exp_add]
        congr 1
        unfold t
        ring_nf
  exact hdiv.trans_eq hfinal

end WindowRanks
