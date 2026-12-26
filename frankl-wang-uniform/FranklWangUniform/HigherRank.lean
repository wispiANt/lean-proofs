module

public import FranklWangUniform.FailureCount

@[expose] public section

namespace FranklWangUniform.TailData
open Finset
noncomputable section
variable {p : EndpointParameters} (T : TailData p)

/-- For a fixed R, active x disjoint from R are in bijection with
the eligible residuals, by complementing in D minus R. -/
theorem residual_card {R : Finset (Fin p.n)} (hR : R ⊆ T.tail) :
    (T.single.filter fun x => R ⊆ T.tail \ x).card = (firstFailureResiduals T R).card := by
  let f (s : Finset (Fin p.n)) := T.tail \ (R ∪ s)
  have inv (s) (hs : s ⊆ T.tail \ R) : f (f s) = s := by
    ext v
    have h : v ∈ s → v ∈ T.tail ∧ v ∉ R := fun hv => mem_sdiff.mp (hs hv)
    simp only [f, mem_sdiff, mem_union]
    tauto
  have sub (x) (hx : x ∈ T.single.filter fun x => R ⊆ T.tail \ x) : x ⊆ T.tail \ R := by
    obtain ⟨hm,hs⟩ := mem_filter.mp hx
    exact fun v hv => mem_sdiff.mpr ⟨(mem_powersetCard.mp (mem_filter.mp hm).1).1 hv,
      fun hvR => (mem_sdiff.mp (hs hvR)).2 hv⟩
  refine card_bij' (fun x _ => f x) (fun s _ => f s) ?_ ?_ (fun x hx => inv x (sub x hx))
    (fun s hs => inv s (mem_powersetCard.mp (mem_filter.mp hs).1).1)
  · intro x hx
    have hs := sub x hx
    have hm := (mem_filter.mp hx).1
    have hc := (mem_powersetCard.mp (mem_filter.mp hm).1).2
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩, show f (f x) ∈ T.single by
      rw [inv x hs]; exact hm⟩
    · exact fun v hv => mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1,
        fun h => (mem_sdiff.mp hv).2 (mem_union_left _ h)⟩
    · unfold f
      rw [← sdiff_sdiff_left, card_sdiff_of_subset hs, card_sdiff_of_subset hR,
        T.tail_card, hc]
      unfold EndpointParameters.n
      have := p.two_le_d
      omega
  · intro s hs
    refine mem_filter.mpr ⟨(mem_filter.mp hs).2, ?_⟩
    exact fun v hv => mem_sdiff.mpr ⟨hR hv,
      fun h => (mem_sdiff.mp h).2 (mem_union_left _ hv)⟩

theorem failure_sum_le (i : ℕ) (hi : p.l + 1 < i) (hd : i ≤ p.d) :
    (∑ x ∈ T.single, ∑ R ∈ (T.tail \ x).powersetCard i, T.failures R) ≤
    (∑ R ∈ T.tail.powersetCard i, T.failures R) *
      (p.n - 2 - i - 1).choose (p.q - i - 1) := by
  have loc (x : Finset (Fin p.n)) : (T.tail \ x).powersetCard i =
      (T.tail.powersetCard i).filter fun R => R ⊆ T.tail \ x := by
    ext R
    simp only [mem_powersetCard,mem_filter]
    exact ⟨fun ⟨hs,hc⟩ => ⟨⟨hs.trans sdiff_subset,hc⟩,hs⟩,fun ⟨⟨_,hc⟩,hs⟩ => ⟨hs,hc⟩⟩
  simp_rw [loc, sum_filter]
  rw [sum_comm, sum_mul]
  apply sum_le_sum
  intro R hR
  rw [← sum_filter, sum_const, smul_eq_mul,mul_comm]
  by_cases hf : T.failures R = 0
  · simp [hf]
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hR
  have hd' := p.two_le_d
  have hl := p.one_le_l
  rw [T.residual_card hs]
  apply Nat.mul_le_mul_left
  obtain ⟨v,hv⟩ : (R.filter fun v => R.erase v ∈ T.legal).Nonempty := by
    apply card_pos.mp
    unfold failures at hf
    split at hf <;> omega
  obtain ⟨hv,he⟩ := mem_filter.mp hv
  have hn : 2 * (p.q - R.card) ≤ (T.tail \ R).card := by
    rw [card_sdiff_of_subset hs,T.tail_card,hc]
    unfold EndpointParameters.n EndpointParameters.q
    omega
  have e := ekr_on (filter_subset _ _) (firstFailure_intersect T hs hv he) hn
  rw [card_sdiff_of_subset hs,T.tail_card,hc] at e
  unfold firstFailureResiduals
  rw [hc]
  exact e

def badDensity (Q : Finset (Fin p.n)) (i : ℕ) : ℚ :=
  (Q.powersetCard i \ T.legal).card / (Q.card.choose i : ℚ)

theorem failure_density (Q : Finset (Fin p.n)) (i : ℕ) (hi : i < Q.card) :
    (∑ R ∈ Q.powersetCard (i+1), T.failures R : ℕ) =
      (T.badDensity Q (i+1) - T.badDensity Q i) *
        (Q.card.choose (i+1) : ℚ) * (↑(i+1 : ℕ) : ℚ) := by
  have a : (0 : ℚ) < Q.card.choose (i+1) := by exact_mod_cast Nat.choose_pos hi
  have b : (0 : ℚ) < Q.card.choose i := by exact_mod_cast Nat.choose_pos hi.le
  have c : (Q.card.choose (i+1) : ℚ) * (↑(i+1 : ℕ) : ℚ) =
      Q.card.choose i * (↑(Q.card-i : ℕ) : ℚ) := by exact_mod_cast Nat.choose_succ_right_eq _ _
  unfold badDensity
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ a.ne',mul_assoc _ (Q.card.choose (i+1) : ℚ),c,
    ← mul_assoc,div_mul_cancel₀ _ b.ne',eq_sub_iff_add_eq]
  exact_mod_cast T.count_failures Q i

theorem layer_balance (i : ℕ) (hi : i < p.q) :
    (p.n-2).choose i * (p.n-2-i-1).choose (p.q-i-1) * (p.n-2-i) =
      (p.n-2).choose (p.d-1) * p.q.choose i * (p.q-i) := by
  let N := p.n - 2
  let b := p.d - 1
  have hn : N = p.q + b := by
    have := p.two_le_d
    unfold N b EndpointParameters.n
    omega
  have h := Nat.add_one_mul_choose_eq (N-i-1) (p.q-i-1)
  rw [Nat.sub_add_cancel (show 1 ≤ N-i by omega),
    Nat.sub_add_cancel (show 1 ≤ p.q-i by omega),
    Nat.choose_symm_of_eq_add (show N-i = p.q-i+b by omega)] at h
  have a := Nat.choose_mul (n := N) (k := i+b) (s := i) (by omega)
  have c := Nat.choose_mul (n := N) (k := i+b) (s := b) (by omega)
  rw [Nat.add_sub_cancel_left] at a
  rw [Nat.add_sub_cancel,show N-b = p.q by omega] at c
  change N.choose i * (N-i-1).choose (p.q-i-1) * (N-i) =
    N.choose b * p.q.choose i * (p.q-i)
  rw [mul_assoc,mul_comm _ (N-i),h,← mul_assoc,← a,← c,Nat.choose_symm_add]

theorem normalized_failure (i : ℕ) (hi : p.l + 1 ≤ i) (hd : i < p.d) :
    (∑ x ∈ T.single, (T.badDensity (T.tail \ x) (i+1) - T.badDensity (T.tail \ x) i)) *
      ((↑(p.n-2-(i+1) : ℕ) : ℚ) / (↑(p.q-(i+1) : ℕ) : ℚ)) ≤
      (T.badDensity T.tail (i+1) - T.badDensity T.tail i) *
        ((p.n-2).choose (p.d-1) : ℚ) := by
  have hq : i+1 < p.q := by unfold EndpointParameters.q; have := p.one_le_l; omega
  have hn : i < T.tail.card := by
    rw [T.tail_card]; unfold EndpointParameters.n; omega
  have h := T.failure_sum_le (i+1) (by omega) hd
  apply_fun (Nat.cast : ℕ → ℚ) at h using (Nat.mono_cast (α := ℚ))
  rw [Nat.cast_sum,Nat.cast_mul,T.failure_density _ _ hn,T.tail_card] at h
  have hloc (x) (hx : x ∈ T.single) := T.failure_density (T.tail \ x) i
    (by rw [T.active_card hx]; omega)
  rw [sum_congr rfl (show ∀ x ∈ T.single, (↑(∑ R ∈ (T.tail \ x).powersetCard (i+1), T.failures R) : ℚ) =
      (T.badDensity (T.tail \ x) (i+1) - T.badDensity (T.tail \ x) i) *
        (p.q.choose (i+1) : ℚ) * (↑(i+1 : ℕ) : ℚ) from fun x hx => by
          rw [hloc x hx,T.active_card hx])] at h
  rw [← sum_mul,← sum_mul] at h
  have bal : ((p.n-2).choose (i+1) : ℚ) * (p.n-2-(i+1)-1).choose (p.q-(i+1)-1) *
      (↑(p.n-2-(i+1) : ℕ) : ℚ) = (p.n-2).choose (p.d-1) * (p.q.choose (i+1) : ℚ) *
        (↑(p.q-(i+1) : ℕ) : ℚ) := by exact_mod_cast layer_balance (p := p) (i+1) hq
  have hp : (0 : ℚ) < p.q.choose (i+1) := by exact_mod_cast Nat.choose_pos hq.le
  have hpos : (0 : ℚ) < ↑(p.q-(i+1) : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hq
  rw [← mul_div_assoc, div_le_iff₀ hpos]
  apply le_of_mul_le_mul_right _ (show (0 : ℚ) < p.q.choose (i+1) * (↑(i+1 : ℕ) : ℚ) by positivity)
  have hn' : (0 : ℚ) ≤ ↑(p.n-2-(i+1) : ℕ) := by positivity
  have le := mul_le_mul_of_nonneg_right h hn'
  convert le using 1
  · ring
  · linear_combination -(T.badDensity T.tail (i+1) - T.badDensity T.tail i) * (↑(i+1 : ℕ) : ℚ) * bal

end
end FranklWangUniform.TailData
