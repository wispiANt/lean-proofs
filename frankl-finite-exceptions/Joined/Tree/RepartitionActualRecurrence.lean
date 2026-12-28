module

public import Joined.Tree.PrivateRepartitionDisjointBound
public import Joined.Tree.RepartitionActualPathCorrelation
public import Joined.Tree.RepartitionFiniteRecurrence
public import Joined.Tree.RepartitionSingleMarginal

@[expose] public section

open Finset Window WindowSlices Last.Lev
open scoped BigOperators Pointwise

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- Slot geometry for the initial disjoint positional rows. -/
theorem binary_repartition_initial_nonempty (m N K g d : ℕ)
    (hm : 2^d*K ≤ m) (hN : 2^d*g ≤ N) : Nonempty (BinaryRepartitionState m N K g d) := by
  classical
  have hc : Fintype.card (Fin d → Bool) = 2^d := by simp
  let e := Fintype.equivFinOfCardEq hc
  let row (m k : ℕ) (x : Fin d → Bool) := orderInterval (Function.Embedding.refl (Fin m)) ((e x).val*k) k
  have hcard (m k : ℕ) (h : 2^d*k ≤ m) (x : Fin d → Bool) : (row m k x).card = k := by
    apply orderInterval_card
    rw [← Nat.add_one_mul]
    exact (Nat.mul_le_mul_right k (e x).isLt).trans h
  have hdis (m k : ℕ) : Pairwise (fun x y => Disjoint (row m k x) (row m k y)) := by
    intro x y hxy
    have hne : (e x).val ≠ (e y).val := fun h => hxy (e.injective (Fin.ext h))
    refine disjoint_left.mpr fun z hx hy => ?_
    have hx' : (e x).val*k ≤ z.val ∧ z.val < (e x).val*k+k := by
      simpa [row,orderInterval] using hx
    have hy' : (e y).val*k ≤ z.val ∧ z.val < (e y).val*k+k := by
      simpa [row,orderInterval] using hy
    rcases lt_or_gt_of_ne hne with h | h
    · have hle := Nat.mul_le_mul_right k h
      rw [Nat.add_one_mul] at hle
      omega
    · have hle := Nat.mul_le_mul_right k h
      rw [Nat.add_one_mul] at hle
      omega
  exact ⟨⟨row m K,row N g,hcard m K hm,hcard N g hN,hdis m K,hdis N g⟩⟩

set_option maxHeartbeats 1200000 in
/-- The finite rejection recurrence on the actual independently
continued cutoff array. Both endpoint terms and the two-row
tail use the same partition experiment. -/
theorem binary_repartition_rejection_recurrence {m N n d : ℕ} (A : CompletedOrderData m N n)
    (B : BinaryRepartitionState m N A.K A.g d) (hd₀ : 0 < d)
    (hK : 0 < A.K) (hg : 0 < A.g) (hm : (d+3)*A.K ≤ m) (hN : (d+3)*A.g ≤ N)
    (hI : 2*A.K+4*A.M ≤ m) (hO : 2*A.g+4*A.M ≤ N) (hclip : A.L ≤ A.M)
    (hσ : StrictMono A.inside) (hτ : StrictMono A.outside)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y) (hF : Shifted A.family)
    (k : ℕ) :
    let b := 2^d
    let j := k/(8*b)
    let f := fun r => actualPrivateRejection A r
    let D := fun r => productMean (univ : Row m) (univ : Row N) A.K A.g (f r)
    let L := fun r => Real.sqrt (lowPositiveEnergy (univ : Row m) (univ : Row N) A.K A.g 1 (f r))
    let U := 𝔼 p : OrderPair m N, if (j : ℤ) < A.clippedCutoff 1 p then (1 : ℝ) else 0
    let E := ∑ a ∈ range d, Real.sqrt (2*(((a*A.K : ℕ) : ℝ)/(m-A.K-A.K : ℕ)*((A.K : ℝ)/(m-A.K-a*A.K : ℕ))+
      (((a*A.g : ℕ) : ℝ)/(N-A.g-A.g : ℕ))*((A.g : ℝ)/(N-A.g-a*A.g : ℕ))))
    D k ≤ L k*L (k/2) + ((2 : ℝ)^d)⁻¹*Real.sqrt (D k*D (k/2))+
      ((2 : ℝ)^d+(2 : ℝ)^(2*d))*D j^2+
      ((d : ℝ)*2^d)*privateDisagreementProbability A+(2 : ℝ)^d*U+(2 : ℝ)^d*E := by
  classical
  intro b j f D L U E
  let S := Fin d → (Fin d → Bool) → RepartitionHalfSeed A.K × RepartitionHalfSeed A.g
  have hn (k : ℕ) : Nonempty (RepartitionHalfSeed k) := ⟨⟨orderInterval (Function.Embedding.refl (Fin (2*k))) 0 k,
    mem_powersetCard.mpr ⟨subset_univ _,orderInterval_card _ (by omega)⟩⟩⟩
  letI := hn A.K
  letI := hn A.g
  let P := OrderPair m N
  let Z := Fin (d+1) × (Fin d → Bool) → RepartitionPrivateSeed m N A.K A.g
  let Ω := S × P × Z
  have hc : Fintype.card (Fin d → Bool) = 2^d := by simp
  let e : Fin (2^d) ≃ (Fin d → Bool) := (Fintype.equivFinOfCardEq hc).symm
  let first : Fin (2^d) := ⟨0,by positivity⟩
  let X (o : Ω) (i : Fin b) := binaryRepartitionCutoff A B o.1 0 (by omega) o.2.1 o.2.2 (e i)
  let Y (o : Ω) (i : Fin b) := binaryRepartitionCutoff A B o.1 d le_rfl o.2.1 o.2.2 (e i)
  let w (_ : Ω) := (Fintype.card Ω : ℝ)⁻¹
  let avg (T : Ω → ℝ) := 𝔼 s : S, 𝔼 p : P, 𝔼 z : Z, T (s,p,z)
  have hmean (T : Ω → ℝ) : (∑ o, w o*T o) = avg T := by
    calc
      _ = 𝔼 o : Ω, T o := by rw [Fintype.expect_eq_sum_div_card,div_eq_inv_mul,mul_sum]
      _ = _ := by
        dsimp only [avg]
        rw [← univ_product_univ,expect_product]
        exact expect_congr rfl fun s _ => by rw [← univ_product_univ,expect_product]
  have hi : 2*A.K ≤ m := by omega
  have ho : 2*A.g ≤ N := by omega
  have hf (r : ℕ) (R : Row m) (hR : R ∈ slice m A.K) (V : Row N) (hV : V ∈ slice N A.g) :
      f r R V ∈ Set.Icc 0 1 :=
    actual_private_rejection_unit_interval A r R V hR hV hi ho
  have hD (r : ℕ) : 0 ≤ D r :=
    expect_nonneg fun R hR => expect_nonneg fun V hV => (hf r R hR V hV).1
  have hmarg (r : ℕ) :
      (𝔼 p : P, if A.clippedCutoff 1 p < -(r : ℤ) then (1 : ℝ) else 0) = D r := by
    simpa only [D,productMean,f,actualPrivateRejection,Window.slice] using
      actual_private_single_cutoff_disintegration A hi ho (fun t => if t < -(r : ℤ) then (1 : ℝ) else 0)
  have hmon : Antitone D := by
    intro r t hrt
    rw [← hmarg r,← hmarg t]
    refine expect_le_expect fun p _ => ?_
    by_cases h : A.clippedCutoff 1 p < -(t : ℤ)
    · have h' : A.clippedCutoff 1 p < -(r : ℤ) := h.trans_le (by exact_mod_cast Int.neg_le_neg (Int.ofNat_le.mpr hrt))
      simp [h,h']
    · simp only [h,ite_false]; split <;> norm_num
  have hjk : j ≤ k := Nat.div_le_self ..
  have hj₂ : j ≤ k/2 := Nat.div_le_div_left (show 2 ≤ 8*b by
    have hb : 0 < b := by dsimp [b]; positivity
    omega) (by decide)
  have hs (o : Ω) : (∑ i, X o i) = ∑ x, binaryRepartitionCutoff A B o.1 0 (by omega) o.2.1 o.2.2 x :=
    Equiv.sum_comp e (fun x => binaryRepartitionCutoff A B o.1 0 (by omega) o.2.1 o.2.2 x)
  have ht (o : Ω) : (∑ i, Y o i) = ∑ x, binaryRepartitionCutoff A B o.1 d le_rfl o.2.1 o.2.2 x :=
    Equiv.sum_comp e (fun x => binaryRepartitionCutoff A B o.1 d le_rfl o.2.1 o.2.2 x)
  have hx (i : Fin b) (T : ℤ → ℝ) : avg (fun o => T (X o i)) = 𝔼 p : P, T (A.clippedCutoff 1 p) := by
    unfold avg
    rw [expect_congr rfl (fun s _ => binary_repartition_cutoff_marginal A B s 0 (by omega) (e i) hi ho T)]
    exact Fintype.expect_const _
  have hpos : avg (fun o => if ∃ i ≠ first, (j : ℤ) < X o i then (1 : ℝ) else 0) ≤ (2 : ℝ)^d*U := by
    have hpoint (o : Ω) :
        (if ∃ i ≠ first, (j : ℤ) < X o i then (1 : ℝ) else 0) ≤ ∑ i, if (j : ℤ) < X o i then 1 else 0 := by
      split_ifs with H
      · obtain ⟨i,_,hi⟩ := H
        have hh := single_le_sum (f := fun i => if (j : ℤ) < X o i then (1 : ℝ) else 0)
          (fun i _ => by split <;> norm_num) (mem_univ i)
        rwa [if_pos hi] at hh
      · exact sum_nonneg fun i _ => by split <;> norm_num
    calc
      _ ≤ avg (fun o => ∑ i, if (j : ℤ) < X o i then 1 else 0) := by
        exact expect_le_expect fun s _ => expect_le_expect fun p _ => expect_le_expect fun z _ => hpoint (s,p,z)
      _ = _ := by
        simp only [avg,expect_sum_comm]
        change (∑ i : Fin b, avg (fun o => if (j : ℤ) < X o i then 1 else 0)) = _
        rw [sum_congr rfl (fun i _ => hx i (fun t => if (j : ℤ) < t then (1 : ℝ) else 0))]
        simp [b,U]
        exact expect_congr rfl fun p _ => by by_cases h : (j : ℤ) < A.clippedCutoff 1 p <;> simp [h]
  have he₂ (i : Fin b) :
      avg (fun o => if X o first < -(k : ℤ) ∧ Y o i < -((k/2 : ℕ) : ℤ) then (1 : ℝ) else 0) ≤
        D k*D (k/2)+(1/2 : ℝ)^d*L k*L (k/2)+(1/4 : ℝ)^d*Real.sqrt (D k*D (k/2))+E := by
    let a₀ : Fin (d+1) := ⟨0,by omega⟩
    let a₁ : Fin (d+1) := ⟨d,by omega⟩
    have hne : (a₀,e first) ≠ (a₁,e i) := fun h => (Nat.ne_of_lt hd₀) (congrArg (fun q : Fin (d+1) × (Fin d → Bool) => q.1.val) h)
    change (𝔼 s : S, 𝔼 p : P, 𝔼 z : Z, if X (s,p,z) first < _ ∧ Y (s,p,z) i < _ then 1 else 0) ≤ _
    rw [expect_congr rfl (fun s _ => expect_congr rfl fun p _ =>
      binary_repartition_endpoint_rejection A B s p a₀ a₁ (e first) (e i) hne k (k/2) hi ho)]
    have hc := binary_repartition_actual_path_correlation B (e first) (e i) hK hg hm hN (f k) (f (k/2))
      (fun R hR V hV => by rw [abs_of_nonneg (hf k R hR V hV).1]; exact (hf k R hR V hV).2)
      (fun R hR V hV => by rw [abs_of_nonneg (hf (k/2) R hR V hV).1]; exact (hf (k/2) R hR V hV).2)
    have hv (r : ℕ) := rejection_probability_variance_le_mean (univ : Row m) (univ : Row N)
      A.K A.g (by simpa using (show A.K ≤ m by omega)) (by simpa using (show A.g ≤ N by omega)) (f r) (hf r)
    let G (s : S) (p : P) :=
      f k (p.1 • B.inside (e first)) (p.2 • B.outside (e first))*
      f (k/2) (p.1 • (binaryRepartitionRun B s d).inside (e i))
        (p.2 • (binaryRepartitionRun B s d).outside (e i))
    change (𝔼 s : S, 𝔼 p : P, G s p) ≤ _
    have hProd (s : S) : (𝔼 p : P, G s p) =
        𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N), G s (π,ρ) := by
      change (𝔼 p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N), G s p) = _
      rw [← univ_product_univ,expect_product]
    rw [expect_congr rfl (fun s _ => hProd s)]
    have hmul := (le_abs_self _).trans hc
    have hlow : 0 ≤ lowPositiveEnergy (univ : Row m) (univ : Row N) A.K A.g 1 (f k) := by
      unfold lowPositiveEnergy poolSquareMean
      exact sum_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _
    rw [Real.sqrt_mul hlow] at hmul
    refine (sub_le_iff_le_add.mp hmul).trans ?_
    dsimp only [L,D,E]
    have hvar := Real.sqrt_le_sqrt (mul_le_mul (hv k) (hv (k/2)) (by unfold poolSquareMean; positivity) (hD k))
    linarith only [mul_le_mul_of_nonneg_left hvar (show 0 ≤ (1/4 : ℝ)^d by positivity)]
  have he₃ (i s : Fin b) :
      avg (fun o => if i ≠ s ∧ Y o i < -(j : ℤ) ∧ Y o s < -(j : ℤ) then (1 : ℝ) else 0) ≤ 1*D j^2 := by
    by_cases h : i = s
    · simp only [avg,h,ne_eq,not_true_eq_false,false_and,ite_false,expect_const_zero,one_mul]
      exact sq_nonneg _
    · unfold avg
      calc
        _ ≤ 𝔼 r : S, 1*D j^2 := by
          refine expect_le_expect fun r _ => ?_
          have hh := binary_repartition_final_pair_rejection
            A B r (e i) (e s) (fun he => h (e.injective he)) j hσ hτ hd hsep hF hi ho
          have heq :
              (𝔼 p : P, 𝔼 z : Z, if i ≠ s ∧ Y (r,p,z) i < -(j : ℤ) ∧ Y (r,p,z) s < -(j : ℤ) then (1 : ℝ) else 0) =
              𝔼 p : P, 𝔼 z : Z, if Y (r,p,z) i < -(j : ℤ) ∧ Y (r,p,z) s < -(j : ℤ) then (1 : ℝ) else 0 :=
            expect_congr rfl fun p _ => expect_congr rfl fun z _ => if_congr (and_iff_right h) rfl rfl
          rw [heq]
          simpa only [Y,one_mul,D,productMean,Window.slice,f] using hh
        _ = _ := Fintype.expect_const _
  have hfirst : (∑ o, w o*(if X o first < -(k : ℤ) then (1 : ℝ) else 0)) = D k := by
    rw [hmean,hx first (fun t => if t < -(k : ℤ) then (1 : ℝ) else 0),hmarg]
  have hcon : (∑ o, w o*(if (∑ i, X o i) ≠ (∑ i, Y o i) then (1 : ℝ) else 0)) ≤
      ((d : ℝ)*2^d)*privateDisagreementProbability A := by
    rw [hmean]
    simp only [avg,hs,ht]
    exact binary_repartition_actual_conservation A B hI hO hclip
  simpa only [mul_one] using repartition_finite_cutoff_recurrence univ w (fun _ _ => by dsimp only [w]; positivity)
    d k first X Y (D k) (D (k/2)) (D j) (L k) (L (k/2)) (((d : ℝ)*2^d)*privateDisagreementProbability A)
    ((2 : ℝ)^d*U) 1 E (hD k) (hD (k/2)) (hmon hjk) (hmon hj₂) zero_le_one hfirst hcon
    (by rw [hmean]; exact hpos) (fun i => by rw [hmean]; exact he₂ i)
    (fun i s => by rw [hmean]; exact he₃ i s)

end WindowTree
