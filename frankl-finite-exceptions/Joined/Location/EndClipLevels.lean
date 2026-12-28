module

public import Joined.Location.ClipConstruction
public import Joined.Location.PrecisionCoefficients

@[expose] public section

namespace Window.Location

open Finset

/-- Interior labels lie between the two end averages of a monotone
score. This makes the two ends precisely the support of clipping. -/
theorem between_end_means {L : ℕ} (A B : Row L) (hA : A.Nonempty) (hB : B.Nonempty)
    (v : Fin L → ℝ) (hv : Monotone v)
    (x : Fin L) (hx₁ : ∀ a ∈ A, a ≤ x) (hx₂ : ∀ b ∈ B, x ≤ b) :
    partMean A v ≤ v x ∧ v x ≤ partMean B v := by
  have hAn : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hBn : (0:ℝ) < B.card := by exact_mod_cast hB.card_pos
  unfold partMean
  constructor
  · apply (div_le_iff₀ hAn).2
    calc
      _ ≤ ∑ _ ∈ A, v x := sum_le_sum fun a ha => hv (hx₁ a ha)
      _ = _ := by simp [mul_comm]
  · apply (le_div_iff₀ hBn).2
    calc
      _ = ∑ _ ∈ B, v x := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun b hb => hv (hx₂ b hb)

theorem end_means_order {L : ℕ} (A B : Row L) (hA : A.Nonempty) (hB : B.Nonempty)
    (v : Fin L → ℝ) (hv : Monotone v) (hAB : ∀ a ∈ A, ∀ b ∈ B, a ≤ b) :
    partMean A v ≤ partMean B v := by
  have hAn : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hBn : (0:ℝ) < B.card := by exact_mod_cast hB.card_pos
  have h (b : Fin L) (hb : b ∈ B) : partMean A v ≤ v b := by
    unfold partMean
    apply (div_le_iff₀ hAn).2
    refine (sum_le_sum (fun a ha => hv (hAB a ha b hb))).trans_eq ?_
    simp [mul_comm]
  conv_rhs => unfold partMean
  apply (le_div_iff₀ hBn).2
  refine le_trans ?_ (sum_le_sum h)
  exact le_of_eq (by simp [mul_comm])

/-- Instantiate the algebraic clip with the two actual end averages
on an ordered population. -/
theorem clip_between_end_means {L b c : ℕ} (hb : 0 < b) (hbc : b ≤ c)
    (hc : c < L) (v : Fin L → ℝ) (hv : Monotone v)
    (hv₀ : ∑ x, v x = 0) (p A B : ℝ) (hp : 0 < p)
    (hv₂ : p*∑ x, v x^2 = 1)
    (hAB : A ≤ B) (hV : ∀ x, |v x| ≤ B)
    (hA : |partMean (initialSegment L b) v| ≤ A)
    (hC : |partMean (initialSegment L c)ᶜ v| ≤ A)
    (hSmall : p*((b+(L-c):ℕ):ℝ)*(2*B)^2 ≤ 1/4) :
    ∃ w : Fin L → ℝ, Monotone w ∧ (∑ x, w x) = 0 ∧ p*∑ x, w x^2 = 1 ∧
      (∀ x, |w x| ≤ 4*A) ∧
      p*∑ x, (w x-v x)^2 ≤ 4*(p*((b+(L-c):ℕ):ℝ)*(2*B)^2) ∧
      (∀ x y, v x = v y → w x = w y) := by
  let I := initialSegment L b
  let J := (initialSegment L c)ᶜ
  have hi : I.card = b := card_initialSegment (hbc.trans hc.le)
  have hj : J.card = L-c := by
    dsimp [J]
    rw [card_compl,Fintype.card_fin,card_initialSegment hc.le]
  have hI : I.Nonempty := card_pos.mp (hi ▸ hb)
  have hJ : J.Nonempty := card_pos.mp (hj ▸ Nat.sub_pos_of_lt hc)
  have hJc (j : Fin L) (hj : j ∈ J) : c ≤ j.val :=
    le_of_not_gt (fun h => mem_compl.mp hj (mem_initialSegment.mpr h))
  have hDis : Disjoint I J := disjoint_left.mpr fun x hx hx' =>
    (not_le_of_gt ((mem_initialSegment.mp hx).trans_le hbc)) (hJc x hx')
  have hE : (I ∪ J).card = b+(L-c) := by rw [card_union_of_disjoint hDis,hi,hj]
  have hOrder : partMean I v ≤ partMean J v :=
    end_means_order I J hI hJ v hv (fun x hx y hy =>
      ((mem_initialSegment.mp hx).trans_le (hbc.trans (hJc y hy))).le)
  have hn : (univ : Row L).Nonempty := by
    exact ⟨⟨0,hb.trans_le (hbc.trans hc.le)⟩,mem_univ _⟩
  obtain ⟨w,hmono,hcenter,hnorm,hmax,hdist,hinv⟩ :=
    _root_.Location.clipped_score_construction univ (I ∪ J) v p (partMean I v)
      (partMean J v) A B hp hn hv₀ hv₂ hv hAB (abs_le.mp hA).1 (abs_le.mp hC).2
      hOrder (fun x _ => hV x)
      (fun x _ h => by
        obtain ⟨hi',hj'⟩ := not_or.mp (fun hh => h (mem_union.mpr hh))
        have hb' : b ≤ x.val := le_of_not_gt (fun hh => hi' (mem_initialSegment.mpr hh))
        have hc' : x.val < c := mem_initialSegment.mp (by simpa [J] using
          (show x ∈ Jᶜ from mem_compl.mpr hj'))
        exact between_end_means I J hI hJ v hv x
          (fun a ha => ((mem_initialSegment.mp ha).trans_le hb').le)
          (fun b hb => (hc'.trans_le (hJc b hb)).le))
      (by rwa [hE])
  rw [hE] at hdist
  exact ⟨w,hmono,hcenter,hnorm,fun x => hmax x (mem_univ _),hdist,hinv⟩

end Window.Location
