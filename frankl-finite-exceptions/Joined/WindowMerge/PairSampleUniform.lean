module

public import Mathlib.Logic.Equiv.Embedding
public import Joined.WindowMerge.OrderedPairAverages
public import Joined.WindowMerge.PairSampleExponential

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

private def splitPairIndices (m : ℕ) : Fin 2 ⊕ (Fin m × Bool) ≃ Fin (m+1) × Bool where
  toFun x := match x with
    | Sum.inl i => (0, finTwoEquiv i)
    | Sum.inr i => (i.1.succ, i.2)
  invFun x := Fin.cases (Sum.inl (finTwoEquiv.symm x.2)) (fun i => Sum.inr (i, x.2)) x.1
  left_inv x := by cases x <;> simp
  right_inv x := by
    obtain ⟨j, b⟩ := x
    refine Fin.cases ?_ (fun i => ?_) j <;> simp

private def remainingLabels {α : Type*} [DecidableEq α] {U : Finset α}
    (p : Fin 2 ↪ {i // i ∈ U}) :
    ↥(Set.range p)ᶜ ≃ {i // i ∈ (U.erase (p 1).val).erase (p 0).val} where
  toFun x := ⟨x.val.val, by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, x.val.property⟩⟩
    · intro h
      exact x.property ⟨0, Subtype.ext h.symm⟩
    · intro h
      exact x.property ⟨1, Subtype.ext h.symm⟩⟩
  invFun x := ⟨⟨x.val, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase x.property)⟩, by
    rintro ⟨i, hi⟩
    have h := congrArg Subtype.val hi
    fin_cases i
    · exact (Finset.mem_erase.mp x.property).1 h.symm
    · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase x.property)).1 h.symm⟩
  left_inv x := by rfl
  right_inv x := by rfl

private theorem pair_embedding_sum_succ {α : Type*} [DecidableEq α] (U : Finset α)
    (G : ((Fin (m+1) × Bool) → α) → ℝ) :
    (∑ e : Fin (m+1) × Bool ↪ {i // i ∈ U}, G (fun x => (e x).val)) =
      ∑ p : Fin 2 ↪ {i // i ∈ U},
        ∑ e : Fin m × Bool ↪ {i // i ∈ (U.erase (p 1).val).erase (p 0).val},
          G (fun x => Fin.cases ((p (finTwoEquiv.symm x.2)).val)
            (fun j => (e (j,x.2)).val) x.1) := by
  classical
  let P := Fin 2 ↪ {i // i ∈ U}
  let E := (Equiv.embeddingCongr (splitPairIndices m).symm (Equiv.refl _)).trans
    (Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted.trans
      (Equiv.sigmaCongrRight (fun p : P => Equiv.embeddingCongr (Equiv.refl _) (remainingLabels p))))
  rw [← Fintype.sum_sigma' (fun (p : P) (e : Fin m × Bool ↪
      {i // i ∈ (U.erase (p 1).val).erase (p 0).val}) =>
        G (fun x => Fin.cases ((p (finTwoEquiv.symm x.2)).val)
          (fun j => (e (j,x.2)).val) x.1))]
  apply Fintype.sum_equiv E
  intro e
  congr 1
  funext x
  obtain ⟨i,b⟩ := x
  refine Fin.cases ?_ (fun j => ?_) i
  · change (e (0,b)).val = (e ((splitPairIndices m) (Sum.inl (finTwoEquiv.symm b)))).val
    simp [splitPairIndices]
  · simp only [Fin.cases_succ]
    change (e (j.succ,b)).val = (e ((splitPairIndices m) (Sum.inr (j,b)))).val
    rfl

private theorem pair_subtype_sum {α : Type*} [DecidableEq α] (U : Finset α)
    (H : α → α → ℝ) :
    (∑ p : Fin 2 ↪ {i // i ∈ U}, H (p 1).val (p 0).val) =
      ∑ i ∈ U, ∑ j ∈ U.erase i, H i j := by
  rw [sum_embedding_fin_two (fun i j : {i // i ∈ U} => H i.val j.val)]
  have hin (i : {i // i ∈ U}) : (∑ j ∈ Finset.univ.erase i, H i.val j.val) =
      ∑ j ∈ U.erase i.val, H i.val j := by
    have hmap : (Finset.univ.erase i).map (Function.Embedding.subtype _) = U.erase i.val := by
      ext j
      constructor
      · intro hj
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hj
        exact Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h), x.property⟩
      · intro hj
        obtain ⟨hne, hU⟩ := Finset.mem_erase.mp hj
        exact Finset.mem_map.mpr ⟨⟨j,hU⟩, Finset.mem_erase.mpr
          ⟨fun h => hne (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩
    rw [← hmap, Finset.sum_map]
    rfl
  simp_rw [hin]
  exact (Finset.sum_subtype U (fun _ => Iff.rfl) (fun i => ∑ j ∈ U.erase i, H i j)).symm

/-- The sequential drawing law for the pair statistic is the uniform law
on ordered distinct slots. The identity also fixes the normalizer. -/
theorem pair_sample_exp_uniform {α : Type*} [DecidableEq α]
    (f : α → α → ℝ) (θ : ℝ) (m : ℕ) (U : Finset α) (hU : 2*m ≤ U.card) :
    (∑ e : Fin m × Bool ↪ {i // i ∈ U},
      Real.exp (θ*∑ j : Fin m, f (e (j,true)).val (e (j,false)).val)) =
      (U.card.descFactorial (2*m) : ℝ)*pairSampleExp f θ m U := by
  classical
  induction m generalizing U with
  | zero =>
    have h : Fintype.card (Fin 0 × Bool ↪ {i // i ∈ U}) = 1 := by
      rw [Fintype.card_embedding_eq, Fintype.card_prod]
      simp
    simp [pairSampleExp, h, nsmul_eq_mul]
  | succ m ih =>
    rw [pair_embedding_sum_succ U (fun e => Real.exp (θ*∑ j : Fin (m+1), f (e (j,true)) (e (j,false))))]
    let R (i j : α) := (U.erase i).erase j
    let G (i j : α) := Real.exp (θ*f i j)*pairSampleExp f θ m (R i j)
    let N := U.card
    let D := ((N-2).descFactorial (2*m) : ℝ)
    have h (p : Fin 2 ↪ {i // i ∈ U}) :
        (∑ e : Fin m × Bool ↪ {i // i ∈ R (p 1).val (p 0).val},
          Real.exp (θ*∑ j : Fin (m+1),
            f (Fin.cases ((p (finTwoEquiv.symm true)).val) (fun i => (e (i,true)).val) j)
              (Fin.cases ((p (finTwoEquiv.symm false)).val) (fun i => (e (i,false)).val) j))) =
          D*G (p 1).val (p 0).val := by
      have hp : (p 0).val ≠ (p 1).val := fun h => by
        have h' := p.injective (Subtype.ext h)
        omega
      have h₁ := Finset.card_erase_add_one (p 1).property
      have h₂ := Finset.card_erase_add_one
        (Finset.mem_erase.mpr ⟨hp, (p 0).property⟩ : (p 0).val ∈ U.erase (p 1).val)
      have hR : (R (p 1).val (p 0).val).card = N-2 := by dsimp [R, N]; omega
      have hcap : 2*m ≤ (R (p 1).val (p 0).val).card := by rw [hR]; dsimp [N]; omega
      simp only [Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, mul_add, Real.exp_add,
        ← Finset.mul_sum]
      change Real.exp (θ*f (p 1).val (p 0).val) * _ = _
      rw [ih _ hcap, hR]
      dsimp [D, G]
      ring
    rw [Finset.sum_congr rfl (fun p _ => h p), ← Finset.mul_sum, pair_subtype_sum]
    change D * (∑ i ∈ U, ∑ j ∈ U.erase i, G i j) = _
    rw [pairSampleExp]
    have hN : 2 ≤ N := by dsimp [N]; omega
    have hD : (N.descFactorial (2*(m+1)) : ℝ) = ((N : ℝ)*((N : ℝ)-1))*D := by
      rw [show 2*(m+1) = 2*m+1+1 by omega]
      have hh : N-2+1+1 = N := by omega
      conv_lhs => rw [← hh]
      rw [Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ, hh]
      simp only [Nat.cast_mul, D]
      have h : ((N-2+1 : ℕ) : ℝ) = (N : ℝ)-1 := by
        rw [show N-2+1 = N-1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
      rw [h]
      ring
    change _ = (N.descFactorial (2*(m+1)) : ℝ) *
      ((∑ i ∈ U, ∑ j ∈ U.erase i, G i j)/((N : ℝ)*((N : ℝ)-1)))
    rw [hD]
    have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hpos : 0 < (N : ℝ)*((N : ℝ)-1) := mul_pos (by linarith) (by linarith)
    rw [mul_comm ((N : ℝ)*((N : ℝ)-1)) D, mul_assoc, ← mul_div_assoc,
      mul_div_cancel_left₀ _ hpos.ne']

end
end WindowMerge
