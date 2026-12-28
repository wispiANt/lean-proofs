module

public import FixedProof.ObservedRow
public import FixedProof.DesignationPositions
public import FixedProof.ScoreGapEstimate
public import FixedProof.SideShift

@[expose] public section

open Finset LastTools
open scoped Pointwise

namespace Last.Signs

variable {n m d K L r t u : ℕ}

/-- The two side sample sizes at offset zero, for either kind of row. -/
theorem zero_rank_sizes (s : Frame r n t u d m K L)
    {D : ℕ} (hD : D ≤ u + t - 1) :
    (rowPos n m d D K ∩ inside n m).card = K ∧
      (rowPos n m d D K ∩ (inside n m)ᶜ).card = d - K := by
  let X := rowPos n m d D K
  have hm := s.hm
  have hmN := s.mn
  have hBd := s.Bd
  have hN := s.N3'
  have rK : K ≤ r * K := by have := s.hr; simpa only [one_mul] using Nat.mul_le_mul_right K (show 1 ≤ r by omega)
  have kn : K ≤ n := by omega
  have dK : K ≤ d := by omega
  have ins : X ∩ inside n m = univ.filter (fun x : Fin n => 0 ≤ x.val ∧ x.val < K) := by
    ext x
    simp only [X, rowPos, mem_filter, mem_univ, true_and, mem_inter, mem_inside]
    omega
  constructor
  · rw [show rowPos n m d D K ∩ inside n m = X ∩ inside n m from rfl, ins, card_seg' kn, Nat.sub_zero]
  · let J := d - K - D
    let A := univ.filter fun x : Fin n => m ≤ x.val ∧ x.val < m + J
    let R := reps n D
    have disj : Disjoint A R := by
      refine disjoint_left.mpr fun x hx hy => ?_
      simp only [A, R, reps, mem_filter, mem_univ, true_and, J] at hx hy
      omega
    have out : X ∩ (inside n m)ᶜ = A ∪ R := by
      ext x
      simp only [X, A, R, rowPos, reps, mem_filter, mem_univ, true_and, mem_inter, mem_inside,
        mem_compl, mem_union, J]
      omega
    rw [show rowPos n m d D K ∩ (inside n m)ᶜ = X ∩ (inside n m)ᶜ from rfl,
      out, card_union_of_disjoint disj, card_seg' (by dsimp [J]; omega), card_reps (by omega)]
    dsimp [J]
    omega

/-- Exact mean of the true central row score in the prescribed law. -/
theorem zero_rank_pinned_mean (p : Prescription) (s : Frame r n t u d m K L)
    (ht : 2 ≤ t) (rep : Finset ℕ) (i : ℕ) {G : Finset (Fin n)}
    (hG : G ⊆ p.side n m) (nonempty : G.Nonempty)
    {c : Fin n → ℝ} (centre : Centred m c) :
    dmean n m t u (pin p m G) (fun σ => lin c (σ • rowPos n m d (repN t u rep i) K)) =
      (match p with
       | .hole => rowShift m K false (mean G c)
       | .repeatLabel => rowShift (n - m) (d - K) (decide (i ∈ rep)) (mean G c)) := by
  classical
  let D := repN t u rep i
  let X := rowPos n m d D K
  let I := inside n m
  let O := Iᶜ
  let H := holes n m t
  let R := reps n (u + t - 1)
  let XI := X ∩ I
  let XO := X ∩ O
  have dcases : D = u + t - 1 ∨ D = 0 := by unfold D repN; split <;> simp
  have Dle : D ≤ u + t - 1 := by omega
  have hm := s.hm
  have hN := s.mn
  have hb := s.Bd
  have hn' := s.N3'
  have subH : H ⊆ I := by
    intro x hx
    simp only [H, holes, mem_filter, mem_univ, true_and] at hx
    exact mem_inside.mpr hx.2
  have subR : R ⊆ O := by
    intro x hx
    simp only [R, reps, mem_filter, mem_univ, true_and] at hx
    exact mem_compl.mpr (fun hi => by rw [mem_inside] at hi; omega)
  have hH : H.Nonempty := card_pos.mp (by rw [show H.card = t - 1 from card_holes (by omega) s.mln s.ht]; omega)
  have hR : R.Nonempty := card_pos.mp (by rw [show R.card = u + t - 1 from card_reps (by omega)]; omega)
  have cardI : I.card = m := card_inside s.mln
  have cardO : O.card = n - m := card_outside s.mln
  obtain ⟨cI, cO⟩ : XI.card = K ∧ XO.card = d - K := zero_rank_sizes s Dle
  have splitX (σ : Equiv.Perm (Fin n)) : lin c (σ • X) = lin c (σ • XI) + lin c (σ • XO) := by
    have decomp : XI ∪ XO = X := by ext x; simp only [XI, XO, O, mem_union, mem_inter, mem_compl]; tauto
    have disj : Disjoint XI XO :=
      disjoint_left.mpr fun x hx hy => (mem_compl.mp (mem_inter.mp hy).2) (mem_inter.mp hx).2
    conv_lhs => rw [← decomp, smul_finset_union]
    unfold lin
    exact sum_union (disjoint_left.mpr fun x hx hy =>
      disjoint_left.mp disj (mem_smul_iff.mp hx) (mem_smul_iff.mp hy))
  have centeredI : avg n m (fun σ => lin c (σ • XI)) = 0 := by
    rw [avg_side (.inl rfl) (inter_subset_right : XI ⊆ I)]
    exact (smean_linear (card_le_card (inter_subset_right : XI ⊆ I)) c).trans (by rw [show ∑ x ∈ I, c x = 0 from centre.1, mul_zero])
  have centeredO : avg n m (fun σ => lin c (σ • XO)) = 0 := by
    rw [avg_side (.inr rfl) (inter_subset_right : XO ⊆ O)]
    exact (smean_linear (card_le_card (inter_subset_right : XO ⊆ O)) c).trans (by rw [show ∑ x ∈ O, c x = 0 from centre.2, mul_zero])
  change dmean n m t u (pin p m G) (fun σ => lin c (σ • X)) = _
  simp only [splitX, dmean_add]
  cases p
  · have absent : H ⊆ I \ XI := by
      intro x hx
      exact mem_sdiff.mpr ⟨subH hx, fun hXi => disjoint_left.mp (designation_positions s dcases).1 (mem_inter.mp hXi).1 hx⟩
    have other : dmean n m t u (pin .hole m G) (fun σ => lin c (σ • XO)) = 0 := by
      change avg n m (fun σ => designationDensity I G (σ • H) * lin c (σ • XO)) = _
      rw [avg_indep subH (inter_subset_right : XO ⊆ O) (designationDensity I G) (lin c),
        centeredO, mul_zero]
    rw [other, add_zero]
    have rK : K ≤ r * K := by
      simpa only [one_mul] using Nat.mul_le_mul_right K (show 1 ≤ r by have := s.hr; omega)
    have h := side_shift_of_designation (.inl rfl) (inter_subset_right : XI ⊆ I)
      (by rw [cI]; have := s.B5; omega) (by rw [cI, cardI]; have := s.B5; omega)
      false absent hH hG nonempty c centre.1
    rw [cI, cardI] at h
    exact h
  · let included := decide (i ∈ rep)
    have placement : R ⊆ if included then XO else O \ XO := by
      intro x hx
      by_cases hi : i ∈ rep
      · have dval : D = u + t - 1 := by simp [D, repN, hi]
        have hpos : x ∈ X := by
          have hrep : n - (u + t - 1) ≤ x.val := by simpa [R, reps] using hx
          simp only [X, rowPos, mem_filter, mem_univ, true_and, dval]
          exact Or.inr (Or.inr hrep)
        simpa [included, hi, XO] using And.intro hpos (subR hx)
      · have dval : D = 0 := by simp [D, repN, hi]
        have xn : x.val < n := x.isLt
        have hrep : n - (u + t - 1) ≤ x.val := by simpa [R, reps] using hx
        change x ∈ if decide (i ∈ rep) then XO else O \ XO
        simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte, mem_sdiff]
        refine ⟨subR hx, fun hX => ?_⟩
        have hpos := (mem_inter.mp hX).1
        simp only [X, rowPos, dval, mem_filter, mem_univ, true_and] at hpos
        omega
    have other : dmean n m t u (pin .repeatLabel m G) (fun σ => lin c (σ • XI)) = 0 := by
      change avg n m (fun σ => designationDensity O G (σ • R) * lin c (σ • XI)) = _
      simp_rw [mul_comm (designationDensity O G _)]
      rw [avg_indep (inter_subset_right : XI ⊆ I) subR (lin c) (designationDensity O G),
        centeredI, zero_mul]
    rw [other, zero_add]
    have h := side_shift_of_designation (.inr rfl) (inter_subset_right : XO ⊆ O)
      (by rw [cO]; omega) (by rw [cO, cardO]; omega)
      included placement hR hG nonempty c centre.2
    rw [cO, cardO] at h
    exact h

/-- The mean signed label score for the chosen type of prescription. -/
noncomputable def signedMean (p : Prescription) {n : ℕ} (G : Finset (Fin n))
    (c : Fin n → ℝ) : ℝ :=
  Prescription.rec (motive := fun _ => ℝ) (mean G c) (-mean G c) p

/-- Exact difference between the total shift and minus the signed mean. -/
noncomputable def shiftCorrection (p : Prescription) (n m t u : ℕ)
    (G : Finset (Fin n)) (c : Fin n → ℝ) : ℝ :=
  match p with
  | .hole => ((t : ℝ) - 1) / ((m : ℝ) - 1) * mean G c
  | .repeatLabel => -((t : ℝ) + u - 1) / (((n - m : ℕ) : ℝ) - 1) * mean G c

/-- The total zero-rank shift over the prescribed experiment. The
correction is exact and has the scale asserted in step 20. -/
theorem total_pinned_score (p : Prescription) (s : Frame r n t u d m K L)
    (ht : 2 ≤ t) (rep : Finset ℕ) (hrep : rep ⊆ range r) (two : rep.card = 2)
    {G : Finset (Fin n)} (hG : G ⊆ p.side n m) (hG₀ : G.Nonempty)
    {c : Fin n → ℝ} (centre : Centred m c) :
    (∑ i ∈ range r, dmean n m t u (pin p m G)
      (fun σ => lin c (σ • rowPos n m d (repN t u rep i) K))) +
        signedMean p G c = shiftCorrection p n m t u G c := by
  simp_rw [zero_rank_pinned_mean p s ht rep _ hG hG₀ centre]
  have hm := s.hm
  have hs := s.mn
  cases p
  · exact hole_shift r m K t hm (by omega) (mean G c)
  · have fit : K ≤ d := s.hKd
    have e : r * (d - K) = (n - m) + t + u := by
      have data := s.hN
      zify [s.mln, fit]
      omega
    simpa only [signedMean, shiftCorrection, sub_eq_add_neg] using
      repeat_shift r (n - m) (d - K) t u rep hrep two (by omega) e (mean G c)

end Last.Signs
