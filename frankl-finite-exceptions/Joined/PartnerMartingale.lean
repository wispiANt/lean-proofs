module

public import Joined.FirstPassage
public import Joined.PartnerHistory

@[expose] public section

open Finset Window

namespace WindowRanks

private theorem fiber_bridge_step (M k q y : ℕ) (hhalf : 2 * (y + 1) ≤ M)
    (H : Fin q → Row M) (θ B : ℝ) (hθ : |θ| ≤ 1 / 2)
    (hB : (q : ℝ) * k / M ≤ B) :
    let total := (q : ℝ) * k
    let loss := 8 * B * θ^2
    (∑ X ∈ historyFiber (k := k) y H,
      bridgePotential M (y + 1) total (partnerColumnCount X (y + 1)) θ loss) ≤
      ∑ X ∈ historyFiber (k := k) y H,
        bridgePotential M y total (partnerColumnCount X y) θ loss := by
  classical
  let F := historyFiber (k := k) y H
  let total := (q : ℝ) * k
  let loss := 8 * B * θ^2
  let φ (z : ℕ) (X : PartnerRows M k q) := bridgePotential M z total (partnerColumnCount X z) θ loss
  change (∑ X ∈ F, φ (y + 1) X) ≤ ∑ X ∈ F, φ y X
  by_cases hF : F.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hF]
  obtain ⟨Y, hY⟩ := hF
  let I := initialSegment M y
  let O : Row M := Iᶜ
  let G (i : Fin q) := sliceWithPrefix I O (H i) k
  let S : ℝ := ∑ i, ((H i).card : ℝ)
  let x : Fin M := ⟨y, by omega⟩
  have hI : I.card = y := card_initialSegment (by omega)
  have hO : O.card = M - y := by simp [O, card_compl, hI]
  have hd : Disjoint I O := disjoint_compl_right
  have hx : x ∈ O := by simp [x, O, I, mem_initialSegment]
  have hHY : partnerHistory Y y = H := mem_historyFiber.mp hY
  have hIn (i : Fin q) : (Y i).val ∩ I = H i := congrFun hHY i
  have hH (i : Fin q) : H i ⊆ I := by rw [← hIn]; exact inter_subset_right
  have hk (i : Fin q) : (H i).card ≤ k := by
    rw [← hIn]
    exact (card_le_card inter_subset_left).trans_eq (mem_slice.mp (Y i).property)
  have hfit (i : Fin q) : k - (H i).card ≤ O.card := by
    have hZ : (Y i).val ∈ G i := by
      unfold G
      have he : I ∪ O = univ := union_compl I
      simp only [sliceWithPrefix, mem_filter, he, hIn, and_true]
      exact (Y i).property
    have hG := sliceWithPrefix_eq_image I O (H i) k hd (hH i) (hk i)
    change (Y i).val ∈ sliceWithPrefix I O (H i) k at hZ
    rw [hG] at hZ
    obtain ⟨T, hT, _⟩ := mem_image.mp hZ
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hT
    exact hc ▸ card_le_card hsub
  let E : ↥F ≃ ∀ i, ↥(G i) := historyFiberEquiv y H
  have hEq : (F.card : ℝ) = ∏ i, ((G i).card : ℝ) := by
    exact_mod_cast (show F.card = ∏ i, (G i).card from by
      have hh := Fintype.card_congr E
      simpa only [Fintype.card_coe, Fintype.card_pi] using hh)
  have htotal (X : ↥F) : partnerColumnCount X.val y = S := by
    unfold partnerColumnCount S
    rw [mem_historyFiber.mp X.property]
  have hbefore : (∑ X ∈ F, φ y X) = (∏ i, ((G i).card : ℝ)) * bridgePotential M y total S θ loss := by
    calc
      _ = ∑ _ ∈ F, bridgePotential M y total S θ loss := by
        apply sum_congr rfl
        intro X hX
        unfold φ
        rw [htotal ⟨X, hX⟩]
      _ = _ := by rw [sum_const, nsmul_eq_mul, hEq]
  have hafter : (∑ X ∈ F, φ (y + 1) X) =
      ∑ X : ∀ i, ↥(G i), bridgePotential M (y + 1) total
        (S + ∑ i, boolCount (decide (x ∈ (X i).val))) θ loss := by
    rw [← Finset.sum_coe_sort F]
    apply Fintype.sum_equiv E
    intro X
    rw [show φ (y + 1) X.val =
          bridgePotential M (y + 1) total (partnerColumnCount X.val (y + 1)) θ loss from rfl,
      partner_count_succ X.val x.isLt, htotal X]
    rfl
  rw [hbefore, hafter]
  exact partner_bridge_prefix_step q M y k hhalf I O hO H hd hH hk hfit x hx θ B hθ hB

open Classical in
/-- The fiber-wise bound sums over any survivor event determined by
the revealed prefix. This is the hypothesis for first passage. -/
theorem partner_bridge_survivor_step (M k q y : ℕ) (hhalf : 2 * (y + 1) ≤ M)
    (keep : PartnerRows M k q → Prop)
    (hkeep : ∀ X Y, partnerHistory X y = partnerHistory Y y → (keep X ↔ keep Y))
    (θ B : ℝ) (hθ : |θ| ≤ 1 / 2) (hB : (q : ℝ) * k / M ≤ B) :
    let total := (q : ℝ) * k
    let loss := 8 * B * θ^2
    (∑ X ∈ univ.filter keep, bridgePotential M (y + 1) total (partnerColumnCount X (y + 1)) θ loss) ≤
      ∑ X ∈ univ.filter keep, bridgePotential M y total (partnerColumnCount X y) θ loss := by
  classical
  dsimp only
  let T : Finset (PartnerRows M k q) := univ.filter keep
  let f (t : ℕ) (X : PartnerRows M k q) :=
    bridgePotential M t ((q : ℝ) * k) (partnerColumnCount X t) θ (8 * B * θ^2)
  change (∑ X ∈ T, f (y + 1) X) ≤ ∑ X ∈ T, f y X
  have hexpand (t : ℕ) :
      (∑ X ∈ T, f t X) = ∑ H : Fin q → Row M, ∑ X ∈ T.filter (fun X => partnerHistory X y = H), f t X := by
    exact (sum_fiberwise_of_maps_to (t := univ) (fun X (_ : X ∈ T) => mem_univ (partnerHistory X y))
      (f t)).symm
  rw [hexpand, hexpand]
  apply sum_le_sum
  intro H _
  let F := T.filter (fun X => partnerHistory X y = H)
  change (∑ X ∈ F, f (y + 1) X) ≤ ∑ X ∈ F, f y X
  by_cases hF : F.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hF]
  obtain ⟨Y, hY⟩ := hF
  have hyH := (mem_filter.mp hY).2
  have hyKeep := (mem_filter.mp (mem_filter.mp hY).1).2
  have hFull : F = historyFiber y H := by
    ext X
    rw [mem_historyFiber]
    simp only [F, T, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨(hkeep X Y (h.trans hyH.symm)).mpr hyKeep, h⟩⟩
  rw [hFull]
  exact fiber_bridge_step M k q y hhalf H θ B hθ hB

/-- First-half maximal deviation of independent partner rows. The
count is signed so both one-sided estimates use the same law. -/
theorem partner_half_crossing (M k q : ℕ) (hM : 0 < M)
    (hB : (q : ℝ) * k / M ≤ 2)
    (sign : ℝ) (hsign : sign = 1 ∨ sign = -1)
    (A slope : ℝ) (hA : 0 ≤ A) (hslope : 0 < slope) (hslope' : slope ≤ 1) :
    ((univ.filter (fun X : PartnerRows M k q => ∃ y ≤ M / 2,
      A + slope * y ≤ sign * (partnerColumnCount X y - ((q : ℝ) * k / M) * y))).card : ℝ) ≤
      (Fintype.card (PartnerRows M k q) : ℝ) * Real.exp (-(slope * A / 32)) := by
  classical
  let L := M / 2
  let θ := slope / 32
  let loss := 8 * (2 : ℝ) * (sign * θ)^2
  let total := (q : ℝ) * k
  let cross (y : ℕ) (X : PartnerRows M k q) :=
    A + slope * y ≤ sign * (partnerColumnCount X y - (total / M) * y)
  let φ (y : ℕ) (X : PartnerRows M k q) :=
    if y ≤ L then bridgePotential M y total (partnerColumnCount X y) (sign * θ) loss else 0
  have hsignabs : |sign| = 1 := by rcases hsign with rfl | rfl <;> norm_num
  have hsignsq : sign ^ 2 = 1 := by rcases hsign with rfl | rfl <;> norm_num
  have hθ : 0 < θ := by unfold θ; positivity
  have hθ' : |sign * θ| ≤ 1 / 2 := by
    rw [abs_mul, hsignabs, one_mul, abs_of_nonneg hθ.le]
    unfold θ
    linarith
  have hLoss : loss ≤ θ * slope := by
    unfold loss θ
    rw [mul_pow, hsignsq]
    nlinarith [sq_nonneg slope]
  have hpos (y : ℕ) (X : PartnerRows M k q) : 0 ≤ φ y X := by
    unfold φ bridgePotential
    split <;> positivity
  have hhit (y : ℕ) (hy : y ≤ L) (X : PartnerRows M k q) (_ : X ∈ univ)
      (hX : cross y X) : Real.exp (θ * A) ≤ φ y X := by
    unfold φ bridgePotential
    rw [ite_eq_left hy]
    apply Real.exp_le_exp.mpr
    have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
    have hy' : y < M := hy.trans_lt (by unfold L; omega)
    have hden : 0 < (M : ℝ) - y := sub_pos.mpr (by exact_mod_cast hy')
    have hscale : (1 : ℝ) ≤ (M : ℝ) / (M - (y : ℝ)) :=
      (one_le_div hden).mpr (by linarith [show 0 ≤ (y : ℝ) by positivity])
    let Z := sign * (partnerColumnCount X y - (total / M) * y)
    have hZ : A + slope * y ≤ Z := hX
    have hZ₀ : 0 ≤ Z := (add_nonneg hA (by positivity)).trans hZ
    have hval : Z ≤ Z * ((M : ℝ) / (M - (y : ℝ))) := le_mul_of_one_le_right hZ₀ hscale
    have hh := mul_le_mul_of_nonneg_left (hZ.trans hval) hθ.le
    have hh' := mul_le_mul_of_nonneg_right hLoss (Nat.cast_nonneg (α := ℝ) y)
    have hform : sign * θ * ((partnerColumnCount X y - total / (M : ℝ) * y) * M / (M - (y : ℝ))) =
        θ * (Z * ((M : ℝ) / (M - (y : ℝ)))) := by unfold Z; ring
    rw [hform]
    linarith only [hh, hh']
  have hstep (y : ℕ) (hy : y ≤ L) :
      (∑ X ∈ survivingPaths (univ : Finset (PartnerRows M k q)) cross (y + 1), φ (y + 1) X) ≤
        ∑ X ∈ survivingPaths (univ : Finset (PartnerRows M k q)) cross (y + 1), φ y X := by
    by_cases hlt : y + 1 ≤ L
    · let keep (X : PartnerRows M k q) := ∀ z < y + 1, ¬ cross z X
      have hkeep (X Y : PartnerRows M k q) (he : partnerHistory X y = partnerHistory Y y) :
          keep X ↔ keep Y := by
        constructor <;> intro h z hz
        · unfold cross
          rw [← partner_count_eq_of_history (Nat.le_of_lt_succ hz) he]
          exact h z hz
        · unfold cross
          rw [partner_count_eq_of_history (Nat.le_of_lt_succ hz) he]
          exact h z hz
      have hhalf : 2 * (y + 1) ≤ M := by unfold L at hlt; omega
      let U := @Finset.filter (PartnerRows M k q) keep (fun X => Classical.propDecidable (keep X)) univ
      have hEq : survivingPaths (univ : Finset (PartnerRows M k q)) cross (y + 1) = U := by
        ext X
        simp [survivingPaths, keep, U]
      rw [hEq]
      simp only [φ, ite_eq_left hlt, ite_eq_left hy]
      exact partner_bridge_survivor_step M k q y hhalf keep hkeep (sign * θ) 2 hθ' hB
    · simp only [φ, ite_eq_right hlt, sum_const_zero]
      exact sum_nonneg (fun X _ => hpos y X)
  have h0 (X : PartnerRows M k q) : φ 0 X = 1 := by
    have hcount : partnerColumnCount X 0 = 0 := by
      unfold partnerColumnCount partnerHistory
      have hi : initialSegment M 0 = ∅ := by ext z; simp [mem_initialSegment]
      simp [hi]
    simp [φ, hcount, bridgePotential]
  have hpass := first_passage_card_bound (univ : Finset (PartnerRows M k q)) cross φ
    L (Real.exp (θ * A)) hpos hhit hstep
  simp only [h0, sum_const, card_univ, nsmul_eq_mul, mul_one] at hpass
  have hh := (le_div_iff₀ (Real.exp_pos (θ * A))).mpr hpass
  refine hh.trans_eq ?_
  unfold θ
  rw [div_eq_mul_inv, ← Real.exp_neg]
  congr 1
  ring

end WindowRanks
