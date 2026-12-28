module

public import Joined.Location.PrecisionJointMoments
public import Joined.Location.PrecisionWitnessEnergy

@[expose] public section

namespace Window.Location

open Finset LastTools

theorem precision_rescaled_witness_inside {m' m N' N : ℕ} (hm : 0 < m') (hN : 0 < N')
    (v : Fin (m'+N') → ℝ) (r h₀ : ℝ) (x : Fin m) :
    (precisionRescaledWitness (N := N) hm hN v r h₀).coeff (x.castAdd N) =
      precisionTransportedInside hm v x/precisionPartSlope m' v := by
  simp only [precisionRescaledWitness, Fin.addCases_left]

theorem precision_rescaled_witness_outside {m' m N' N : ℕ} (hm : 0 < m') (hN : 0 < N')
    (v : Fin (m'+N') → ℝ) (r h₀ : ℝ) (y : Fin N) :
    (precisionRescaledWitness (m := m) hm hN v r h₀).coeff (y.natAdd m) =
      precisionTransportedOutside hN v y/precisionPartSlope m' v := by
  simp only [precisionRescaledWitness, Fin.addCases_right]

theorem precision_centered_inside {m N : ℕ} (v : Fin (m+N) → ℝ) (hv : Monotone v) :
    let F (x : Fin m) := precisionInside v x-partMean univ (precisionInside v)
    Monotone F ∧ ∑ x,F x = 0 := by
  intro F
  refine ⟨fun x y h => sub_le_sub_right (hv (show x.castAdd N ≤ y.castAdd N from h)) _,?_⟩
  unfold F
  rw [sum_sub_distrib,sum_partMean,sub_self]

theorem precision_centered_outside {m N : ℕ} (v : Fin (m+N) → ℝ) (hv : Monotone v) :
    let G (x : Fin N) := precisionOutside v x-partMean univ (precisionOutside v)
    Monotone G ∧ ∑ x,G x = 0 := by
  intro G
  refine ⟨fun x y h => sub_le_sub_right (hv (show x.natAdd m ≤ y.natAdd m from Nat.add_le_add_left h _)) _,?_⟩
  unfold G
  rw [sum_sub_distrib,sum_partMean,sub_self]

/-- The rescaled precision coefficients have comparable within-part
energy to the auxiliary coefficients, with the slope squared factored out. -/
theorem precision_rescaled_energy {m' m N' N : ℕ} (hm' : 0 < m') (hm : m' ≤ m)
    (hN : 0 < N) (hn : N ≤ N') (v : Fin (m'+N') → ℝ) (hv : Monotone v)
    (hMesh : ((m-m':ℕ):ℝ)/m' ≤ 1/48 ∧ ((N'-N:ℕ):ℝ)/N ≤ 1/48)
    (r h₀ : ℝ) (hr : 0 < r) (hD : 0 < precisionPartSlope m' v) :
    let q := precisionRescaledWitness (m := m) (N := N) hm' (hN.trans_le hn) v r h₀
    let D := precisionPartSlope m' v
    let V := precisionPartVariance m' r v
    V/8 ≤ D^2*q.scale^2 ∧ D^2*q.scale^2 ≤ 8*V := by
  intro q D V
  let F (x : Fin m') := precisionInside v x-partMean univ (precisionInside v)
  let G (y : Fin N') := precisionOutside v y-partMean univ (precisionOutside v)
  let U := ∑ x : Fin m,(precisionTransportedInside hm' v x)^2
  let W := ∑ y : Fin N,(precisionTransportedOutside (hN.trans_le hn) v y)^2
  have hu := upward_mesh_sum_comparison hm' hm hMesh.1 F (precision_centered_inside v hv).1
  have hw := downward_mesh_sum_comparison hN hn hMesh.2 G (precision_centered_outside v hv).1
  have hEq : D^2*q.scale^2 = (U+W)/r := by
    have hq : q.scale^2 = (∑ x,(q.coeff x)^2)/r := Real.sq_sqrt (by positivity)
    rw [hq,Fin.sum_univ_add]
    simp_rw [show ∀ x : Fin m,q.coeff (x.castAdd N) = precisionTransportedInside hm' v x/D from
      precision_rescaled_witness_inside hm' _ v r h₀,
      show ∀ y : Fin N,q.coeff (y.natAdd m) = precisionTransportedOutside (hN.trans_le hn) v y/D from
        precision_rescaled_witness_outside hm' _ v r h₀,
      div_pow,← sum_div,← add_div]
    change D^2*((U+W)/D^2/r) = _
    have hD' : D ≠ 0 := hD.ne'
    field_simp
  rw [hEq]
  unfold V
  rw [part_variances_coordinates]
  change ((∑ x,(F x)^2)+(∑ y,(G y)^2))/r/8 ≤ (U+W)/r ∧
    (U+W)/r ≤ 8*(((∑ x,(F x)^2)+(∑ y,(G y)^2))/r)
  constructor
  · refine (le_of_eq ?_).trans (div_le_div_of_nonneg_right (add_le_add hu.1 hw.1) hr.le)
    ring
  · refine (div_le_div_of_nonneg_right (add_le_add hu.2 hw.2) hr.le).trans_eq ?_
    ring

set_option maxHeartbeats 1000000 in
/-- The part means contribute exactly the same offset in both scores.
The score error uses only the centered partwise transport. -/
theorem precision_rescaled_coupling_moment {m' m N' N k l : ℕ} (hm' : 0 < m') (hm : m' ≤ m)
    (hN : 0 < N) (hn : N ≤ N') (hk : 0 < k) (hkm : k < m') (hl : 0 < l) (hlN : l < N)
    (v : Fin (m'+N') → ℝ) (hv : Monotone v) (hv₀ : ∑ x,v x = 0)
    (r h₀ : ℝ) (K : ℕ) (hr : 0 < r) (hD : 0 < precisionPartSlope m' v)
    (hMean : ((k:ℝ)+l)/((m'+N':ℕ):ℝ)*m' = (K:ℝ)+h₀)
    (hRates : (k:ℝ)/m' ≤ 4/r ∧ (l:ℝ)/N' ≤ 4/r) :
    let q := precisionRescaledWitness (m := m) (N := N) hm' (hN.trans_le hn) v r h₀
    let D := precisionPartSlope m' v
    expectation (precisionJointRows m' m N' N k l) (fun p =>
      (score v (precisionAuxRow p)-D*(score q.coeff (precisionOriginalRow p)-((k:ℝ)-K)+h₀))^2) ≤
      112*(((m-m':ℕ):ℝ)/m'+((N'-N:ℕ):ℝ)/N)*precisionPartVariance m' r v := by
  intro q D
  let F (x : Fin m') := precisionInside v x-partMean univ (precisionInside v)
  let G (y : Fin N') := precisionOutside v y-partMean univ (precisionOutside v)
  let U := ∑ x,(F x)^2
  let W := ∑ y,(G y)^2
  let f := precisionTransportedInside (m := m) hm' v
  let g := precisionTransportedOutside (N := N) (hN.trans_le hn) v
  let S := precisionJointRows m' m N' N k l
  have hMoment := split_embedding_centered_moment hm' hm hN hn hk hkm hl hlN F G
    (precision_centered_inside v hv).1 (precision_centered_outside v hv).1
    (precision_centered_inside v hv).2 (precision_centered_outside v hv).2
  have hPoint (p : (Row m' × ↥(slice m m')) × (Row N × ↥(slice N' N))) (hp : p ∈ S) :
      score v (precisionAuxRow p)-D*(score q.coeff (precisionOriginalRow p)-((k:ℝ)-K)+h₀) =
      score F p.1.1+score G (embeddedRow p.2)-(score f (embeddedRow p.1)+score g p.2.1) := by
    have hk' : p.1.1.card = k := mem_slice.mp (mem_product.mp (mem_product.mp hp).1).1
    have hl' : p.2.1.card = l := mem_slice.mp (mem_product.mp (mem_product.mp hp).2).1
    have hE (a : ℕ) (b : ℕ) (z : Row a × ↥(slice b a)) : (embeddedRow z).card = z.1.card := by
      unfold embeddedRow
      rw [card_map]
    have hDecomp := centered_rank_score_decomposition hm' (hN.trans_le hn) v hv₀ p.1.1 (embeddedRow p.2)
    change score v (precisionAuxRow p) =
      (partMean univ (precisionOutside v)-partMean univ (precisionInside v))*
        (((p.1.1.card+(embeddedRow p.2).card:ℕ):ℝ)/(m'+N':ℕ)*m'-p.1.1.card)+
        score F p.1.1+score G (embeddedRow p.2) at hDecomp
    rw [← (part_means_coordinates v).1,← (part_means_coordinates v).2,hE,hk',hl',Nat.cast_add,hMean] at hDecomp
    change score v (precisionAuxRow p) = D*((K:ℝ)+h₀-k)+_+_ at hDecomp
    have hQ : score q.coeff (precisionOriginalRow p) =
        (score f (embeddedRow p.1)+score g p.2.1)/D := by
      unfold precisionOriginalRow
      rw [score_join_parts]
      simp_rw [show ∀ x : Fin m,q.coeff (x.castAdd N) = f x/D from
        precision_rescaled_witness_inside hm' _ v r h₀,
        show ∀ y : Fin N,q.coeff (y.natAdd m) = g y/D from
          precision_rescaled_witness_outside hm' _ v r h₀]
      unfold score
      rw [← sum_div,← sum_div,← add_div]
    rw [hDecomp,hQ]
    have hD' : D ≠ 0 := hD.ne'
    field_simp
    ring
  have hRewrite : expectation S (fun p =>
      (score v (precisionAuxRow p)-D*(score q.coeff (precisionOriginalRow p)-((k:ℝ)-K)+h₀))^2) =
      expectation S (fun p =>
        (score F p.1.1+score G (embeddedRow p.2)-(score f (embeddedRow p.1)+score g p.2.1))^2) := by
    unfold expectation
    exact congrArg (fun z : ℝ => z/(S.card:ℝ)) (sum_congr rfl (fun p hp => congrArg (fun z : ℝ => z^2) (hPoint p hp)))
  rw [hRewrite,part_variances_coordinates]
  let a := ((m-m':ℕ):ℝ)/m'
  let b := ((N'-N:ℕ):ℝ)/N
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hu : 0 ≤ U := by unfold U; positivity
  have hw : 0 ≤ W := by unfold W; positivity
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRates.1 hu) ha
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRates.2 hw) hb
  refine hMoment.trans ((mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num)).trans ?_)
  change 28*(a*(4/r*U)+b*(4/r*W)) ≤ 112*(a+b)*((U+W)/r)
  have h3 := mul_nonneg ha (div_nonneg hw hr.le)
  have h4 := mul_nonneg hb (div_nonneg hu hr.le)
  have he : 112*(a+b)*((U+W)/r)-28*(a*(4/r*U)+b*(4/r*W)) =
      112*(a*(W/r)+b*(U/r)) := by ring
  apply sub_nonneg.mp
  rw [he]
  exact mul_nonneg (by norm_num) (add_nonneg h3 h4)

end Window.Location
