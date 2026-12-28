module

public import Joined.EntropyEvent
public import Joined.Tree.PoolNatTransport
public import Joined.WindowHomogeneous.HalfSpace
public import Joined.WindowRepairs.Links
public import Joined.WindowRepairs.Moments

@[expose] public section

/-! A pool in which few rows are missing is repaired by few exchanges, and a pool in which
many rows lie in a small family is rare. -/

namespace WindowRepairs

open Finset Window WindowHomogeneous WindowTree WindowCompare
open scoped BigOperators

variable {N : ℕ}

theorem sum_ind {α : Type*} (S : Finset α) (p : α → Prop) [DecidablePred p] :
    ∑ x ∈ S, ind (p x) = (S.filter p).card := by
  classical
  rw [← sum_boole]
  exact sum_congr rfl fun x _ => by unfold ind; split_ifs <;> rfl

theorem density_eq_rowAvg (d : ℕ) (P : Row N) (E : Row N → Prop) [DecidablePred E] :
    density (P.powersetCard d) E = rowAvg d P fun X => ind (E X) := by
  classical
  rw [← avg_indicator]; unfold rowAvg ind
  congr 1; funext X; split_ifs <;> rfl

attribute [local instance] Classical.propDecidable


theorem repair_of_small_density (q : ℕ) (hq : 2 ≤ q) : ∃ κ : ℝ, 0 < κ ∧
    ∀ {N d m : ℕ}, 0 < d → 8 ≤ m → ∀ A : Family N,
      (∀ X ∈ slice N d, X ∈ A → ∀ x ∈ X, ∀ y ∉ X, x < y → rightShift X x y ∈ A) →
      ∀ U : Row N, U.card = m*d → rowAvg d U (fun X => ind (X ∉ A)) ≤ κ →
        Repairable A d m U (m/q) := by
  obtain ⟨κ,hκ,h⟩ := nat_small_density_repair q hq
  refine ⟨κ,hκ,?_⟩
  intro N d m hd hm A hA U hU hdens
  let A' : Finset (RowPair N m) := univ.filter fun X => X.1 ∈ A
  have hA' (X : RowPair N m) : X ∈ A' ↔ X.1 ∈ A := by simp [A']
  have hshift : PartIncreasing d 1 (fun X : RowPair N m => -(if X ∉ A' then (1:ℝ) else 0)) := by
    constructor
    · intro X hX x hx y hy hxy
      simp only [hA']
      by_cases hh : X.1 ∈ A
      · have h₁ := hA X.1 (mem_product.mp hX).1 hh x hx y hy hxy
        simp [hh,h₁]
      · simp only [hh,not_false_eq_true,ite_true]
        split_ifs <;> norm_num
    · intro X _ x _ y _ _
      simp only [hA']; exact le_rfl
  let V : RowPair N m := (U,univ)
  have hdens' : partitionMean (liftNat V.1) (liftNat V.2) d 1 (natRejection d 1 A') ≤ κ := by
    rw [natRejection_density,← avg_indicator]
    refine le_trans (le_of_eq ?_) hdens
    unfold expectation rowAvg expectation
    rw [sum_product,card_product]
    simp only [V,hA',sum_const,nsmul_eq_mul,ind]
    have : ((powersetCard 1 (univ : Row m)).card:ℝ) ≠ 0 := by
      rw [card_powersetCard,card_univ,Fintype.card_fin,Nat.choose_one_right]
      exact_mod_cast (by omega : m ≠ 0)
    rw [← mul_sum]; push_cast
    rw [mul_comm ((powersetCard d U).card:ℝ),mul_div_mul_left _ _ this]
    exact congrArg (· / _) (sum_congr rfl fun i _ => by split_ifs <;> rfl)
  have h₁ := h d 1 hd one_pos (natRejection d 1 A')
    (fun P Q => by unfold natRejection; split_ifs <;> simp) hm
    (by simpa [liftNat,V] using hU) (by simp [liftNat,V]) (natRejection_increasing A' V hshift) hdens'
  obtain ⟨X,hX,Y,hY,hc⟩ := poolRepairable_of_natRepair A' V h₁
  obtain ⟨hX₁,_⟩ := mem_product.mp hX
  obtain ⟨hp,hu⟩ := mem_filter.mp hX₁
  obtain ⟨_,hs,hdj⟩ := mem_filter.mp hp
  refine ⟨X.1,fun i => (Y i).1,⟨fun i => (mem_powersetCard.mp (hs i)).2,hdj,hu⟩,?_,?_⟩
  · intro i
    exact ⟨(hA' _).mp (hY i).2,(mem_powersetCard.mp (mem_product.mp (hY i).1).1).2⟩
  · refine (sum_le_sum fun i _ => ?_).trans hc
    exact Nat.le_add_right _ _

/-- 2.14(c) for pools: the pools in which `B` has density at least `κ`. -/
theorem pool_entropy {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (hN : m*d ≤ N) {B : Family N}
    (hB : B ⊆ slice N d) {κ : ℝ} (hκ : 0 < κ) :
    rowAvg (m*d) univ (fun U : Row N => ind (κ ≤ rowAvg d U fun X => ind (X ∈ B))) ≤
      ((2:ℝ)^κ⁻¹*dens d B)^(κ*m) := by
  classical
  let E : Family N := (slice N (m*d)).filter fun U => κ ≤ rowAvg d U fun X => ind (X ∈ B)
  have hE : E ⊆ slice N (m*d) := filter_subset _ _
  have hdm : d ≤ m*d := Nat.le_mul_of_pos_left _ hm
  have hd₀ : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hR : 0 ≤ ((2:ℝ)^κ⁻¹*dens d B)^(κ*m) :=
    Real.rpow_nonneg (mul_nonneg (by positivity) (rowAvg_nonneg fun _ _ _ => ind_nonneg _)) _
  have hLe : rowAvg (m*d) univ (fun U : Row N => ind (κ ≤ rowAvg d U fun X => ind (X ∈ B))) =
      density (slice N (m*d)) (· ∈ E) := by
    rw [show slice N (m*d) = (univ : Row N).powersetCard (m*d) from rfl,density_eq_rowAvg]
    refine rowAvg_congr fun U hU hc => ind_congr ?_
    exact ⟨fun h => mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hU,hc⟩,h⟩,fun h => (mem_filter.mp h).2⟩
  rw [hLe]
  rcases E.eq_empty_or_nonempty with h₀ | h₀
  · rw [h₀]; simpa [density] using hR
  have hB' : density (slice N d) (· ∈ B) = dens d B := density_eq_rowAvg _ _ _
  have hE₀ : (E.card:ℝ) ≠ 0 := by exact_mod_cast h₀.card_ne_zero
  have hhit : κ ≤ ∑ Y ∈ B, restrictLaw (k := m*d) (b := d)
      (fun X : Row N => if X ∈ E then (E.card:ℝ)⁻¹ else 0) Y := by
    unfold restrictLaw
    rw [sum_comm]
    have he (U : Row N) (hU : U ∈ slice N (m*d)) :
        (∑ Y ∈ B, if Y ⊆ U then (if U ∈ E then (E.card:ℝ)⁻¹ else 0)/(m*d).choose d else 0) =
          if U ∈ E then (E.card:ℝ)⁻¹*rowAvg d U (fun X => ind (X ∈ B)) else 0 := by
      have hc := (mem_powersetCard.mp hU).2
      by_cases hu : U ∈ E
      · simp only [ite_eq_left hu]
        rw [rowAvg_eq,hc]
        have h₁ : ∑ X ∈ U.powersetCard d, ind (X ∈ B) = (B.filter (· ⊆ U)).card := by
          rw [sum_ind]; congr 2
          ext Y
          simp only [mem_filter,mem_powersetCard]
          exact ⟨fun h => ⟨h.2,h.1.1⟩,fun h => ⟨⟨h.2,(mem_powersetCard.mp (hB h.1)).2⟩,h.1⟩⟩
        rw [h₁,← sum_filter,sum_const,nsmul_eq_mul]; ring
      · simp [hu]
    rw [sum_congr rfl he,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hE,← mul_sum,
      ← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    calc
      κ*E.card = ∑ _U ∈ E, κ := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ _ := sum_le_sum fun U hU => (mem_filter.mp hU).2
  have h := entropy_sampling_event N (m*d) d hd hdm hN E B hE h₀ hB κ hκ hhit
  rw [hB'] at h
  convert h using 2
  push_cast; field_simp

end WindowRepairs
