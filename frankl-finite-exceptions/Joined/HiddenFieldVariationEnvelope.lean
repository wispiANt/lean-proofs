module

public import Joined.HiddenFieldCentering
public import Joined.HiddenFieldRectangleStability
public import Joined.HiddenTerminalRectangleEnergy

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

set_option maxHeartbeats 650000 in
/-- Every observed pair of a hidden field is close to the smallest
observation in square-root mean. The two growth costs use their
own margins, and the centered input norm appears exactly. -/
theorem hidden_field_variation_envelope {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (F : HiddenField a) (k l N M : ℕ)
    (hd : F.insideSize ≤ b.m) (he : F.outsideSize ≤ b.N)
    (hI : k+N ≤ b.m) (hO : l+M ≤ b.N)
    (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε)
    (hRoomI : HiddenFieldMode.rec (motive := fun _ => Prop)
      (k+N ≤ F.insideSize) (k+N+F.insideSize ≤ b.m) F.mode)
    (hRoomO : HiddenFieldMode.rec (motive := fun _ => Prop)
      (l+M ≤ F.outsideSize) (l+M+F.outsideSize ≤ b.N) F.mode)
    (hMarginI : ∀ i < N, HiddenFieldMode.rec (motive := fun _ => Prop)
      (k+i+2 ≤ F.insideSize ∧ δ ≤ ((F.insideSize-(k+i) : ℕ) : ℝ))
      (k+i+F.insideSize+2 ≤ b.m ∧ δ ≤ ((b.m-(k+i)-F.insideSize : ℕ) : ℝ)) F.mode)
    (hMarginO : ∀ j < M, HiddenFieldMode.rec (motive := fun _ => Prop)
      (l+j+2 ≤ F.outsideSize ∧ ε ≤ ((F.outsideSize-(l+j) : ℕ) : ℝ))
      (l+j+F.outsideSize+2 ≤ b.N ∧ ε ≤ ((b.N-(l+j)-F.outsideSize : ℕ) : ℝ)) F.mode)
    (hF : ∀ X, |F.test X| ≤ 1)
    (hObs : ∀ p : Equiv.Perm (Fin b.m), ∀ q : Equiv.Perm (Fin b.N),
      (F.conditionalRows b (rankPairRow b hm (orderedPrefix p (k+N),orderedPrefix q (l+M)))).Nonempty ∧
      (F.conditionalRows b (rankPairRow b hm (orderedPrefix p k,orderedPrefix q l))).Nonempty) :
    let A i j (p : Equiv.Perm (Fin b.m)) (q : Equiv.Perm (Fin b.N)) :=
      F.value b (rankPairRow b hm (orderedPrefix p (k+i),orderedPrefix q (l+j)))
    Real.sqrt (𝔼 p : Equiv.Perm (Fin b.m), 𝔼 q : Equiv.Perm (Fin b.N),
      ((range (N+1)).sup' nonempty_range_add_one fun i =>
        (range (M+1)).sup' nonempty_range_add_one fun j => |A i j p q-A 0 0 p q|)^2) ≤
      4*Real.sqrt (2*((N : ℝ)/δ+(M : ℝ)/ε))*F.deviation b := by
  classical
  intro A
  have hFit : HiddenFieldMode.rec (motive := fun _ => Prop)
      (k+N ≤ F.insideSize ∧ l+M ≤ F.outsideSize)
      (k+N+F.insideSize ≤ b.m ∧ l+M+F.outsideSize ≤ b.N) F.mode := by
    generalize F.mode = mode at hRoomI hRoomO ⊢
    cases mode <;> exact ⟨hRoomI,hRoomO⟩
  have hB (X : Row a.n) (hX : (F.conditionalRows b X).Nonempty) : |F.value b X| ≤ 1 := by
    unfold HiddenField.value Window.expectation
    rw [← expect_eq_sum_div_card]
    exact (abs_expect_le _ _).trans ((expect_le_expect fun X _ => hF X).trans_eq (expect_const hX _))
  have hDiff (p : Equiv.Perm (Fin b.m)) (q : Equiv.Perm (Fin b.N)) :
      |A N M p q-A 0 0 p q| ≤ 2 := by
    unfold A
    simp only [Nat.add_zero]
    exact (abs_sub _ _).trans ((add_le_add (hB _ (hObs p q).1) (hB _ (hObs p q).2)).trans_eq (by norm_num))
  have hSup := hidden_field_rectangle_stability b hm F k l N M hI hO hFit 2 (by norm_num)
    (fun p q => by simpa only [A,Nat.add_zero] using hDiff p q)
  let G : HiddenField a := {F with test := fun X => F.test X-F.center, center := 0}
  let g (X : Row b.m) (Y : Row b.N) := F.test (rankPairRow b hm (X,Y))-F.center
  let B (X : Row b.m) (Y : Row b.N) := 𝔼 U ∈ hiddenPartRows F.mode F.insideSize X,
    𝔼 V ∈ hiddenPartRows F.mode F.outsideSize Y, g U V
  have hG (X : Row b.m) (Y : Row b.N) (h : (F.conditionalRows b (rankPairRow b hm (X,Y))).Nonempty) :
      B X Y = F.value b (rankPairRow b hm (X,Y))-F.center := by
    have H : G.value b (rankPairRow b hm (X,Y)) = B X Y :=
      hidden_field_value_coordinates b hm G (X,Y)
    exact H.symm.trans (hidden_field_centered_value b F _ h)
  have hBdiff (p : Equiv.Perm (Fin b.m)) (q : Equiv.Perm (Fin b.N)) :
      B (orderedPrefix p (k+N)) (orderedPrefix q (l+M))-
        B (orderedPrefix p k) (orderedPrefix q l) = A N M p q-A 0 0 p q := by
    rw [hG _ _ (hObs p q).1,hG _ _ (hObs p q).2]
    simp only [A,Nat.add_zero]
    ring
  have hEnergy := hidden_terminal_rectangle_energy F.mode hd he hI hO δ ε hδ hε hRoomI hRoomO
    hMarginI hMarginO g
  change (𝔼 p : Equiv.Perm (Fin b.m), 𝔼 q : Equiv.Perm (Fin b.N),
      (B (orderedPrefix p (k+N)) (orderedPrefix q (l+M))-
        B (orderedPrefix p k) (orderedPrefix q l))^2) ≤
    2*((N : ℝ)/δ+(M : ℝ)/ε)*(𝔼 X ∈ slice b.m F.insideSize,
      𝔼 Y ∈ slice b.N F.outsideSize, (g X Y)^2) at hEnergy
  have hDev : (𝔼 X ∈ slice b.m F.insideSize,
      𝔼 Y ∈ slice b.N F.outsideSize, (g X Y)^2) = (F.deviation b)^2 :=
    (hidden_field_deviation_coordinates b hm F).symm
  rw [hDev] at hEnergy
  simp only [hBdiff] at hEnergy
  have hC : 0 ≤ 2*((N : ℝ)/δ+(M : ℝ)/ε) := by positivity
  have H := hSup.trans (mul_le_mul_of_nonneg_left hEnergy (show (0 : ℝ) ≤ 16 by norm_num))
  refine (Real.sqrt_le_sqrt H).trans_eq ?_
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16),Real.sqrt_mul hC,
    Real.sqrt_sq (show 0 ≤ F.deviation b from Real.sqrt_nonneg _),show Real.sqrt 16 = 4 by norm_num,mul_assoc]

end WindowRanks
