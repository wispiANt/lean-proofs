module

public import FixedProof.PrescribedCharge
public import FixedProof.PrescribedReading
public import FixedProof.ClippedMomentData
public import FixedProof.ClippedParameters

@[expose] public section

open Finset Last Last.Comp
open scoped Pointwise

namespace Nonlinear

/-- Explicit finite readout budget, uniform over prescribed groups whose
cardinality is at least the given positive threshold. -/
noncomputable def prescribedReadoutBudget {r n m L : ℕ}
    (c : Fin n → ℝ) (κ δ C C₁ S h A ε rate M₄ M₆ V E R₆₂ E₄ I μ cap : ℝ) : ℝ :=
  let P : ℝ := √(m : ℝ)
  let C₀ : ℝ := 48 * (r : ℝ)
  let tail : ℝ := readingTail r C₀ (5 / 6) δ (normSq c / m)
  let H₄ : ℝ := 16 * Signs.fourthEnvelope A I / (m : ℝ) ^ (2 : ℕ)
  let R₄ : ℝ := 16 * (M₄ + 64 * LastTools.momC 4 * V ^ (4 : ℕ)) * (S / P) ^ (4 : ℕ)
  let J₄ : ℝ := scoreMoment V 4 * (S / P) ^ (4 : ℕ)
  let J₈ : ℝ := scoreMoment V 8 * (S / P) ^ (8 : ℕ)
  let dC : ℝ := (1 + 4 * κ) * rate
  let ratio : ℝ := √(5 * (r : ℝ) / μ)
  let D : ℝ := Real.exp (3 * C₀ + (3 * C₀) ^ (2 : ℕ) / (2 * (r : ℝ))) + tail
  let rowError : ℝ := P * (C * (√(√H₄) * √(5 * (r : ℝ) * (E / P ^ (2 : ℕ))) + √H₄) +
      D * (ratio * √R₄))
  (((r : ℝ) + 1) * (((r : ℝ) * cst r (6 * A) + (r : ℝ) * (6 * A)) *
    (Rr S h P + (P + ((r - 1) * L : ℕ)) * (cap * ε)))) +
    r * (√(5 * (r : ℝ) * √(M₄ * S ^ (4 : ℕ))) *
        √(dC ^ (2 : ℕ) * (2 * H₄ + 8 * (√(5 * (r : ℝ) * J₄) * √H₄))) +
      ratio * √(2 * (1 - κ) ^ (2 : ℕ) * E + 2 * dC ^ (2 : ℕ) * (√(M₄ * S ^ (4 : ℕ)) * √J₈)) +
      rowError + 720 * rate * A * normSq c / P ^ (2 : ℕ) +
      √(E₄ * (64 * rate ^ (2 : ℕ) * (M₆ + scoreMoment V 6))) / P ^ (2 : ℕ) + tail * R₆₂)

set_option maxHeartbeats 2300000 in
/-- The finite prescribed-label comparison, with the total true row score
still on the left as required by the rounding theorem. -/
theorem finite_prescribed_comparison {r : ℕ} (hr : 3 ≤ r) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧
    ∀ {C₁ : ℝ}, 0 ≤ C₁ → ∀ {δ : ℝ}, 0 < δ →
    ∃ qmax A₀ C : ℝ, 0 < C ∧ 0 < qmax ∧ 0 < A₀ ∧
    ∀ {n m d K L t u : ℕ} {c : Fin n → ℝ}
      {S h A ε rate M₄ M₆ V E R₆₂ E₄ I : ℝ}
      (frame : Long r n t u d m K L c S h A)
      (f : Test n m d K ((r - 1) * L) L) (ht : 2 ≤ t)
      (p : Signs.Prescription) {G : Finset (Fin n)} (hG : G ⊆ p.side n m) (hnG : G.Nonempty)
      (hA : A₀ ≤ A) (hl : (r : ℝ) ≤ rate) (hu : rate ≤ 6 * (r : ℝ))
      (hQ : normSq c / m ≤ qmax) (hm : 0 < m)
      (hδ' : 2 * δ ≤ 1) (hband : 3 * ((r : ℝ) - 1) * δ ≤ 1)
      {rep : Finset ℕ} (hrep : rep ⊆ range r) (hrep2 : rep.card = 2)
      (moment : (5 * (r : ℝ)) * avg n m (fun σ => (f.cut σ : ℝ) ^ 16) ≤ A * S ^ 16)
      (exc : dmean n m t u (fun H R => by classical exact if f.NoPartition r rep H R then 0 else 1)
        (fun _ => 1) ≤ ε)
      (data : ClippedMomentData (r := r) f c S M₄ M₆ V E)
      (Vi : ((t - 1 : ℕ) : ℝ) / m * normSq c ≤ I)
      (Vo : ((u + t - 1 : ℕ) : ℝ) / ((n - m : ℕ) : ℝ) * normSq c ≤ I)
      (hE₄ : 0 ≤ E₄),
      let P : ℝ := √(m : ℝ)
      let y : Equiv.Perm (Fin n) → ℝ := fun σ => lin c (chain m d σ K) / P
      let z : Equiv.Perm (Fin n) → ℝ := fun σ => (f.cut σ : ℝ) / P
      let g := Signs.pin p m G
      P * avg n m (fun σ => Curved.moment rate C₁ (y σ) (z σ - y σ)) ≤ R₆₂ →
      avg n m (fun σ => if |z σ - y σ| ≤ 3 * ((r : ℝ) - 1) * δ then 0 else 1) ≤ E₄ / P ^ (6 : ℕ) →
      (r : ℝ) * (P * avg n m (fun σ => Sc.psi rate (z σ)) -
        κ * avg n m (fun σ => (f.cut σ : ℝ) * Real.exp (-2 * rate * (y σ) ^ (2 : ℕ)))) +
        (1 - κ) * (∑ i ∈ range r, dmean n m t u g
          (fun σ => lin c (σ • rowPos n m d (repN t u rep i) K))) ≤
        prescribedReadoutBudget (r := r) (m := m) (L := L) c κ δ C C₁ S h A ε
          rate M₄ M₆ V E R₆₂ E₄ I G.card (Signs.pinCap p n m t u) +
        (r : ℝ) * (Curved.cost rate C₁ ((r : ℝ) - 1) * δ * R₆₂) := by
  obtain ⟨κ, κ0, κ4, parameters⟩ := clipped_parameters hr
  refine ⟨κ, κ0, κ4, ?_⟩
  intro C₁ C10 δ δ0
  obtain ⟨qmax, A₀, Apos, qpos, params⟩ := parameters C10 δ0
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith
  have C00 : 0 ≤ 48 * (r : ℝ) := by positivity
  choose C C0 trans using fun i : Fin r => prescribed_charge_transport
    (by omega : 2 ≤ r) (aMax := 3 * (r : ℝ)) (α' := (2 : ℝ) / 3) (α := 5 / 6) one_pos δ0 C00 i
  let Cmax := ∑ i, C i
  have Cmax0 : 0 < Cmax := sum_pos (fun i _ => C0 i) ⟨⟨0, by omega⟩, mem_univ _⟩
  refine ⟨qmax, A₀, Cmax, Cmax0, qpos, Apos, ?_⟩
  intro n m d K L t u c S h A ε rate M₄ M₆ V E R₆₂ E₄ I frame f ht p G hG hnG
    hA hl hu hQ hm hδ' hband rep hrep hrep2 moment exc data Vi Vo hE₄
    P y z g weighted rare
  let C₀ : ℝ := 48 * (r : ℝ)
  let tail : ℝ := readingTail r C₀ (5 / 6) δ (normSq c / m)
  let H₄ : ℝ := 16 * Signs.fourthEnvelope A I / (m : ℝ) ^ (2 : ℕ)
  let R₄ : ℝ := 16 * (M₄ + 64 * LastTools.momC 4 * V ^ (4 : ℕ)) * (S / P) ^ (4 : ℕ)
  let J₄ : ℝ := scoreMoment V 4 * (S / P) ^ (4 : ℕ)
  let J₈ : ℝ := scoreMoment V 8 * (S / P) ^ (8 : ℕ)
  let dC : ℝ := (1 + 4 * κ) * rate
  let a := radialRate r rate
  let j : Fin r := ⟨0, by omega⟩
  let α' : ℝ := 2 / 3
  let α : ℝ := 5 / 6
  let Q₀ := normSq c / m
  let F := uniformCharge rate C₀ C₁ δ tail
  have hrate : 0 ≤ rate := r0.le.trans hl
  have Q00 : 0 ≤ Q₀ := by unfold Q₀ normSq; positivity
  have htail := (readingTail_le_energy (r := r) (C₀ := C₀) (α := α) Q00 (by dsimp [α]; linarith) (by omega) δ0).1
  let D := Real.exp (3 * C₀ + (3 * C₀) ^ (2 : ℕ) / (2 * (r : ℝ))) + tail
  let rowError : ℝ := P * (Cmax * (√(√H₄) * √(5 * (r : ℝ) * (E / P ^ (2 : ℕ))) + √H₄) +
        D * (√(5 * (r : ℝ) / G.card) * √R₄))
  have D0 : 0 ≤ D := add_nonneg (Real.exp_pos _).le htail
  have ha := radial_rate_interval hr hl hu
  have a0 : 0 ≤ a := zero_le_one.trans ha.1
  have hQ' (H R : Finset (Fin n)) : 0 ≤ freeQ m c H R := by unfold freeQ; positivity
  have Hpar (H R : Finset (Fin n)) :=
    params hl hu (hQ' H R) (freeQ_le_norm c H R) hQ j
  have hsmall (H R : Finset (Fin n)) := (Hpar H R).1
  have hc4 := clipped_normalized_score_moment (d := d) (K := K) frame.cen data.energy hm 4 (by decide)
  have hc8 := clipped_normalized_score_moment (d := d) (K := K) frame.cen data.energy hm 8 (by decide)
  have even_power (x : ℝ) (k : ℕ) : |x| ^ (2 * k) = x ^ (2 * k) := by
    rw [pow_mul, sq_abs, ← pow_mul]
  have hj4 : avg n m (fun σ => (y σ) ^ (4 : ℕ)) ≤ J₄ := by
    simpa only [y, show (4 : ℕ) = 2 * 2 by rfl, even_power] using hc4
  have hj8 : avg n m (fun σ => (y σ) ^ (8 : ℕ)) ≤ J₈ := by
    simpa only [y, show (8 : ℕ) = 2 * 4 by rfl, even_power] using hc8
  have read := prescribed_reading frame f ht p hG hnG hrep hrep2 moment exc C00 δ0
    (by norm_num : 0 ≤ α') (by norm_num : α' < α) (by norm_num : α < 1) a0 κ0.le κ4 j
    hsmall (fun H R => (Hpar H R).2.1.mono hA)
    (fun H R i l => ((Hpar H R).2.2.1 i l).mono hA) Vi Vo data.fourth hj4 hj8 data.approximation
  rw [ha.2.2] at read
  let shift := -(1 - κ) * (∑ i ∈ range r, dmean n m t u g
    (fun σ => lin c (σ • rowPos n m d (repN t u rep i) K)))
  let rows := fun i : Fin r => dmean n m t u g (rowCharge t u c f rep δ α' α C₀ a κ j i)
  have S0 : 0 ≤ S := zero_le_one.trans frame.hS
  have P0 : 0 < P := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have S1 : S ≤ P := (Real.le_sqrt S0 (Nat.cast_nonneg _)).mpr frame.hSm
  have A0 : 0 < A := Apos.trans_le hA
  have Mbound : avg n m (fun σ => (z σ - y σ) ^ (4 : ℕ)) ≤ R₄ :=
    cutoff_score_residual_fourth f frame.cen hm data.fourth data.energy
  have M2bound : avg n m (fun σ => (z σ - y σ) ^ (2 : ℕ)) ≤ E / P ^ (2 : ℕ) := by
    simp_rw [z, y, ← sub_div, div_pow, div_eq_inv_mul, avg_mul]
    exact mul_le_mul_of_nonneg_left data.approximation (by positivity)
  have cost (i : Fin r) : P * avg n m (fun σ => F (y σ) (z σ)) ≤ rows i + rowError := by
    have tr := trans i ha.1 ha.2.1 κ0.le κ4 frame.frame f ht frame.cen rep p hG hnG
      A0.le frame.cb Vi Vo hsmall j F D0 (uniformCharge_quadratic r0 C00 C10 htail hl)
      (fun H R y z => (Hpar H R).2.2.2 i y z) M2bound Mbound
    have Cib : C i ≤ Cmax := single_le_sum (fun i _ => (C0 i).le) (mem_univ i)
    refine tr.trans (add_le_add (le_refl _) ?_)
    dsimp [rowError, D]
    gcongr
  let compErr := (((r : ℝ) + 1) * (((r : ℝ) * cst r (6 * A) + (r : ℝ) * (6 * A)) *
      (Rr S h P + (P + ((r - 1) * L : ℕ)) * (Signs.pinCap p n m t u * ε)))) +
    r * (√(5 * (r : ℝ) * √(M₄ * S ^ (4 : ℕ))) *
        √(dC ^ (2 : ℕ) * (2 * H₄ + 8 * (√(5 * (r : ℝ) * J₄) * √H₄))) +
      √(5 * (r : ℝ) / G.card) * √(2 * (1 - κ) ^ (2 : ℕ) * E + 2 * dC ^ (2 : ℕ) * (√(M₄ * S ^ (4 : ℕ)) * √J₈)))
  have taylor := clipped_taylor (κ := κ) (shift := shift) (compErr := compErr) f (by omega : 0 < r) hm frame.frame.mln S0 S1 hrate
    (by dsimp [C₀]; linarith only [hu]) C10 δ0.le hδ' hband htail A0.le frame.cen frame.cb
    data.sixth_nonnegative (scoreMoment_nonneg data.energy_nonnegative 6) hE₄ rows (fun _ => rowError)
    weighted rare data.sixth (clipped_score_moment frame.cen data.energy 6 (by decide)) cost
    (by dsimp [shift, compErr, rows, chainTestAvg, linearReading] at read ⊢; linarith only [read])
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at taylor
  have sum_algebra (s e u d a b c : ℝ) :
      (r : ℝ) * (s / r + (e + r * u) / r + d + a + b + c) + -s =
        e + (r : ℝ) * (u + d + b + c) + (r : ℝ) * a := by
    field_simp [r0.ne'] <;> ring
  have result := add_le_add (mul_le_mul_of_nonneg_left taylor r0.le) (le_refl (-shift))
  rw [sum_algebra] at result
  convert result using 1 <;>
    simp only [prescribedReadoutBudget, compErr, shift, rowError, D, P, C₀, H₄, R₄, J₄, J₈, dC, tail] <;> ring

end Nonlinear
