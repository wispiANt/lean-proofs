module
public import PBase
@[expose] public section

/-! A fixed-size set carrying at least as many edges as vertices has bounded
expected multiplicity. Only the count of vertices in any such set is needed. -/
namespace Par.Bridge
open KS KSRandom Finset Filter Topology
noncomputable section
open scoped Classical
variable {n L : ℕ} {p c : ℝ}
local notation "V" => Fin n

def cells (s : Board n) (X : Finset V) :=
  ((X ×ˢ X).filter fun e => e.1 < e.2).filter (· ∈ s)

def dense (L : ℕ) (s : Board n) (i : V) :=
  ∃ X : Finset V, i ∈ X ∧ X.card < L ∧ X.card ≤ (cells s X).card

theorem cells_sub (s : Board n) (X : Finset V) : cells s X ⊆ X ×ˢ X :=
  (filter_subset _ _).trans (filter_subset _ _)

private theorem dense_union (L : ℕ) (s : Board n) (i : V) :
    ind (dense L s i) ≤ ∑ k ∈ range L, ∑ X ∈ (univ : Finset V).powersetCard k,
      ∑ A ∈ (X ×ˢ X).powersetCard k, ind (i ∈ X) * ind (A ⊆ s) := by
  have nn (X : Finset V) (A : Board n) :=
    mul_nonneg (ind_bounds (i ∈ X)).1 (ind_bounds (A ⊆ s)).1
  by_cases h : dense L s i
  · rw [ind_yes h]
    obtain ⟨X,hx,l,e⟩ := h
    obtain ⟨A,asub,ae⟩ := exists_subset_card_eq e
    refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => nn _ _) (mem_range.mpr l))
    refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => nn _ _)
      (mem_powersetCard.mpr ⟨subset_univ X,rfl⟩))
    refine le_trans ?_ (single_le_sum (fun _ _ => nn _ _)
      (mem_powersetCard.mpr ⟨asub.trans (cells_sub s X),ae⟩))
    have sub : A ⊆ s := fun _ ha => (mem_filter.mp (asub ha)).2
    rw [ind_yes hx,ind_yes sub,one_mul]
  rw [ind_no h]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn _ _

private theorem dense_X (X : Finset V) (hp : 0 ≤ p) :
    avg p (fun s : Board n => ∑ i, ∑ A ∈ (X ×ˢ X).powersetCard X.card,
      ind (i ∈ X) * ind (A ⊆ s)) ≤ X.card * (2:ℝ)^(X.card*X.card) * p^X.card := by
  have cyl (A : Board n) : avg p (fun s => ind (A ⊆ s)) = p^A.card := by
    simpa [KSAttachment.cylinder] using avg_cyl p A ∅ (by simp)
  rw [avg_sum]
  simp only [avg_sum,avg_mul,cyl]
  rw [sum_comm]
  have eq : ∑ i : V, ind (i ∈ X) = (X.card:ℝ) := by
    rw [← sum_subset (subset_univ X) (fun i _ hi => ind_no hi)]
    rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun _ h => ind_yes h)]
    simp
  have bound : ((X ×ˢ X).powersetCard X.card).card ≤ 2^(X.card*X.card) := by
    have b : (X ×ˢ X).powersetCard X.card ⊆ (X ×ˢ X).powerset :=
      fun _ ha => mem_powerset.mpr (mem_powersetCard.mp ha).1
    simpa [card_product] using card_le_card b
  refine le_trans (sum_le_sum (g:=fun _ => (X.card:ℝ) * p^X.card) ?_) ?_
  · intro A ha
    rw [← sum_mul,eq,(mem_powersetCard.mp ha).2]
  rw [sum_const,nsmul_eq_mul,← mul_assoc,mul_comm _ (X.card:ℝ)]
  gcongr
  exact_mod_cast bound

def smallCost (c : ℝ) (L : ℕ) := ∑ k ∈ range L, k * (2:ℝ)^(k*k) * c^k

theorem dense_count (L : ℕ) (hc : 0 ≤ c) (hn : 0 < (n:ℝ)) (hq : c/n ≤ 1) :
    avg (c/n) (fun s : Board n => ∑ i, ind (dense L s i)) ≤ smallCost c L := by
  have hp := div_nonneg hc hn.le
  refine le_trans (avg_mono hp hq (fun s => sum_le_sum (s:=univ) fun i _ => dense_union L s i)) ?_
  conv_lhs =>
    arg 2; ext s; rw [sum_comm]; arg 2; ext k; rw [sum_comm]
  rw [avg_sum]
  apply sum_le_sum
  intro k _
  rw [avg_sum]
  refine le_trans (sum_le_sum (g:=fun _ => (k:ℝ) * (2:ℝ)^(k*k) * (c/n)^k) ?_) ?_
  · intro X hx
    rw [← (mem_powersetCard.mp hx).2]
    exact dense_X X hp
  rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin]
  calc
    _ ≤ (n:ℝ)^k * (k * (2:ℝ)^(k*k) * (c/n)^k) := by
      gcongr
      exact_mod_cast Nat.choose_le_pow n k
    _ = _ := by rw [div_pow]; field_simp
end
end Par.Bridge
