module

public import Joined.RankOneTagTransport

@[expose] public section

open Finset Window

namespace WindowRanks

open Classical in
theorem density_avoidance_error {n : ℕ} (S : Family n) (B : Row n) (p : Row n → Prop) [DecidablePred p] :
    |density S p-density (S.filter (Disjoint · B)) p| ≤
      (∑ x ∈ B, (((S.filter (fun X => x ∈ X)).card : ℕ) : ℝ))/S.card := by
  classical
  let T := S.filter (Disjoint · B)
  have hB := hits_card_le_sum S B
  have hdis : S.filter (fun X => ¬ Disjoint X B) = S \ T := by
    ext X
    simp only [T,mem_filter,mem_sdiff]
    tauto
  rw [hdis,card_sdiff_of_subset (filter_subset _ _)] at hB
  have hT : T.card ≤ S.card := card_le_card (filter_subset _ _)
  have h₁ : (S.card : ℝ)-(T.card : ℝ) ≤ ∑ x ∈ B, ((S.filter (fun X => x ∈ X)).card : ℝ) := by
    exact_mod_cast hB
  change |density S p-density T p| ≤ _
  suffices hG : |density S p-density T p| ≤ ((S.card : ℝ)-T.card)/S.card from
    hG.trans (div_le_div_of_nonneg_right h₁ (Nat.cast_nonneg _))
  by_cases hne : T.Nonempty
  · exact density_subset_error S T (filter_subset _ _) hne p
  have hTzero := not_nonempty_iff_eq_empty.mp hne
  rw [hTzero]
  simp only [density,filter_empty,card_empty,Nat.cast_zero,zero_div,sub_zero,abs_of_nonneg (by positivity : 0 ≤
    ((S.filter p).card : ℝ)/S.card)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_filter_le S p) (Nat.cast_nonneg _)

private theorem disjoint_erase_iff {n : ℕ} (X M : Row n) (x : Fin n) :
    Disjoint (X.erase x) M ↔ Disjoint X (M.erase x) := by
  simp only [disjoint_left,mem_erase]
  aesop

/-- The rank-one inside link at a moved split is bounded by the old
outside link and the exact costs of the two avoidance restrictions. -/
theorem rank_one_link_transfer {a : Parameters} (m K moved : ℕ) (D : Family a.n)
    (hD : Shifted D) (hm : m+moved ≤ a.n) (hpos : 1 < m)
    (hN : 1 < a.n-m) (hg : 0 < a.d-K)
    (x y : Fin a.n) (hx : x.val < m+moved) (hy : m ≤ y.val) (hy' : y.val < m+moved)
    (hxy : x = y ∨ x.val < m) :
    let p : Split a := ⟨m,K⟩
    let q : Split a := ⟨m+moved,K⟩
    rankLink q D 1 x ≤ rankLink p D 0 y +
      (moved : ℝ)*((K : ℝ)/(q.m-1 : ℕ)+((p.g-1 : ℕ) : ℝ)/(p.N-1 : ℕ)) +
      (K : ℝ)/p.m := by
  classical
  intro p q
  let M := initialSegment a.n (m+moved) \ initialSegment a.n m
  let M₁ := M.erase x
  let M₂ := M.erase y
  let M₂' := if x = y then M₂ else insert x M₂
  let S := (q.rank 1).filter (fun X => x ∈ X)
  let T := (p.rank 0).filter (fun X => y ∈ X)
  have hK : K ≤ a.d := by omega
  have hkl₀ : K+((p.g-1)+1) = a.d := by
    change _ + (a.d-K-1+1) = _
    omega
  have hkl₁ : K+1+(p.g-1) = a.d := by
    change _ + (a.d-K-1) = _
    omega
  have hM₃ : M.card = moved := by
    have hI : initialSegment a.n m ⊆ initialSegment a.n (m+moved) :=
      fun z hz => mem_initialSegment.mpr ((mem_initialSegment.mp hz).trans_le (Nat.le_add_right _ _))
    rw [show M = initialSegment a.n (m+moved) \ initialSegment a.n m from rfl,
      card_sdiff_of_subset hI,card_initialSegment hm,card_initialSegment (by omega)]
    omega
  have hMq : (0 : ℝ) < (q.m-1 : ℕ) := by exact_mod_cast (show 0 < q.m-1 by change 0 < m+moved-1; omega)
  have hMp : (0 : ℝ) < (p.N-1 : ℕ) := by exact_mod_cast (show 0 < p.N-1 by change 0 < a.n-m-1; omega)
  have hm₀ : (0 : ℝ) < p.m := by exact_mod_cast (show 0 < m by omega)
  have hSR (z : Fin a.n) (hz : z ∈ M₁) :
      ((S.filter (fun X => z ∈ X)).card : ℝ) = (K : ℝ)/(q.m-1 : ℕ)*S.card := by
    have hZ := mem_erase.mp hz
    have H := tagged_inside_hits_inside q hm K (p.g-1) hkl₁ x z hx
      (mem_initialSegment.mp (mem_sdiff.mp hZ.2).1) hZ.1.symm
    have H' : ((q.m-1 : ℕ) : ℝ)*(S.filter (fun X => z ∈ X)).card = (K : ℝ)*S.card := by
      have H₀ : (q.m-1)*(S.filter (fun X => z ∈ X)).card = K*S.card := by
        simpa [S,q,Nat.cast_add] using H
      exact_mod_cast H₀
    apply mul_left_cancel₀ hMq.ne'
    rw [H',← mul_assoc,mul_div_cancel₀ _ hMq.ne']
  have hTR (z : Fin a.n) (hz : z ∈ M₂) :
      ((T.filter (fun X => z ∈ X)).card : ℝ) = ((p.g-1 : ℕ) : ℝ)/(p.N-1 : ℕ)*T.card := by
    have hZ := mem_erase.mp hz
    have hzO : p.m ≤ z.val := by
      have H : ¬ z.val < m := by simpa [mem_initialSegment] using (mem_sdiff.mp hZ.2).2
      exact not_lt.mp H
    have H := tagged_outside_hits_outside p (by change m ≤ a.n; omega) K (p.g-1) hkl₀ y z hy hzO hZ.1.symm
    have H' : ((p.N-1 : ℕ) : ℝ)*(T.filter (fun X => z ∈ X)).card = ((p.g-1 : ℕ) : ℝ)*T.card := by
      have H₀ : (p.N-1)*(T.filter (fun X => z ∈ X)).card = (p.g-1)*T.card := by simpa [T,p] using H
      exact_mod_cast H₀
    apply mul_left_cancel₀ hMp.ne'
    rw [H',← mul_assoc,mul_div_cancel₀ _ hMp.ne']
  have hTx (hx' : x ≠ y) :
      ((T.filter (fun X => x ∈ X)).card : ℝ) = (K : ℝ)/p.m*T.card := by
    have hxI := hxy.resolve_left hx'
    have H := tagged_outside_hits_inside p (by change m ≤ a.n; omega) K ((p.g-1)+1)
      hkl₀ y x hy hxI
    have H' : (p.m : ℝ)*(T.filter (fun X => x ∈ X)).card = (K : ℝ)*T.card := by
      have H₀ : p.m*(T.filter (fun X => x ∈ X)).card = K*T.card := by simpa [T,p] using H
      exact_mod_cast H₀
    apply mul_left_cancel₀ hm₀.ne'
    rw [H',← mul_assoc,mul_div_cancel₀ _ hm₀.ne']
  have hMC₁ : M₁.card ≤ moved := (card_erase_le (s := M) (a := x)).trans_eq hM₃
  have hMC₂ : M₂.card ≤ moved := (card_erase_le (s := M) (a := y)).trans_eq hM₃
  have hSdev := density_avoidance_error S M₁ (· ∈ D)
  rw [sum_congr rfl hSR,sum_const,nsmul_eq_mul] at hSdev
  have hTdev := density_avoidance_error T M₂' (· ∈ D)
  have hTSum :
      ∑ z ∈ M₂', ((T.filter (fun X => z ∈ X)).card : ℝ) ≤
        (M₂.card : ℝ)*(((p.g-1 : ℕ) : ℝ)/(p.N-1 : ℕ)*T.card)+
          (K : ℝ)/p.m*T.card := by
    have H := sum_congr (s₁ := M₂) rfl hTR
    rw [sum_const,nsmul_eq_mul] at H
    by_cases h : x = y
    · have hf : M₂' = M₂ := by simp [M₂',h]
      rw [hf,H]
      exact le_add_of_nonneg_right (by positivity)
    · have hxI := hxy.resolve_left h
      have hxNot : x ∉ M₂ := fun hx =>
        (mem_sdiff.mp (mem_erase.mp hx).2).2 (mem_initialSegment.mpr hxI)
      have hf : M₂' = insert x M₂ := by simp [M₂',h]
      rw [hf,sum_insert hxNot,H,hTx h,add_comm]
  have hSdev' : |density S (· ∈ D)-density (S.filter (Disjoint · M₁)) (· ∈ D)| ≤
      (moved : ℝ)*((K : ℝ)/(q.m-1 : ℕ)) := by
    refine hSdev.trans ?_
    rw [← mul_assoc]
    by_cases h : S.card = 0
    · simp [h]; positivity
    · rw [mul_div_cancel_right₀ _ (by exact_mod_cast h)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hMC₁) (by positivity)
  have hTdev' : |density T (· ∈ D)-density (T.filter (Disjoint · M₂')) (· ∈ D)| ≤
      (moved : ℝ)*(((p.g-1 : ℕ) : ℝ)/(p.N-1 : ℕ))+(K : ℝ)/p.m := by
    refine hTdev.trans ((div_le_div_of_nonneg_right hTSum (Nat.cast_nonneg _)).trans ?_)
    rw [← mul_assoc,← add_mul]
    by_cases h : T.card = 0
    · simp [h]; positivity
    · rw [mul_div_cancel_right₀ _ (by exact_mod_cast h)]
      exact add_le_add (mul_le_mul_of_nonneg_right (show (M₂.card : ℝ) ≤ moved by exact_mod_cast hMC₂) (by positivity)) le_rfl
  have H := rank_one_restricted_link m K moved D hD x y hx hy hy' hxy hg
  have hCorr₁ : S.filter (Disjoint · M₁) = (q.rank 1).filter
      (fun X => x ∈ X ∧ Disjoint (X.erase x) M) := by
    rw [show M₁ = M.erase x from rfl,filter_filter]
    simp only [← disjoint_erase_iff]
  have hCorr₂ : T.filter (Disjoint · M₂') = (p.rank 0).filter
      (fun X => y ∈ X ∧ x ∉ X.erase y ∧ Disjoint (X.erase y) M) := by
    ext X
    simp only [T,mem_filter]
    rw [and_assoc]
    by_cases h : x = y
    · subst x
      simp [M₂',M₂,← disjoint_erase_iff]
    · have hne : x ≠ y := h
      simp [M₂',M₂,disjoint_insert_right,← disjoint_erase_iff,hne,and_assoc]
  rw [hCorr₁] at hSdev'
  rw [hCorr₂] at hTdev'
  dsimp only at H
  have hSrank : rankLink q D 1 x = density S (· ∈ D) := by simp [rankLink,S,density,filter_filter]
  have hTrank : rankLink p D 0 y = density T (· ∈ D) := by simp [rankLink,T,density,filter_filter]
  rw [hSrank,hTrank,mul_add]
  linarith only [(le_abs_self _).trans hSdev',(neg_le_abs _).trans hTdev',H.2]

end WindowRanks
