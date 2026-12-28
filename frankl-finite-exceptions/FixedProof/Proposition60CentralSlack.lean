module

public import FixedProof.Compose.L60
public import FixedProof.CompositionNearAtCut
public import FixedProof.TerminalScoreVariance

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last

open Last.Sc

set_option maxHeartbeats 1150000 in
/-- Proposition 60 on the actual terminal-row statistic used by
log-free rounding, with the explicit finite errors exposed. -/
theorem proposition60_central_slack_at_cut {r : ℕ} {A C₀ : ℝ} (hr : 3 ≤ r) (C00 : 0 ≤ C₀) :
    ∃ k C M₁ M₂ B₁ B₂ B₃ : ℝ, 0 < k ∧ 0 < C ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
        0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 ≤ B₃ ∧
    ∀ {n m d K L t u : ℕ} {S h η ε U₄ : ℝ} {F : Finset (Finset (Fin n))} {c : Fin n → ℝ}
    (cut : Cut r n t u d m K h η F)
    (U : Long r n t u d m K L c S h A) (f : Test n m d K ((r - 1) * L) L)
    (ht : 2 ≤ t) {rep : Finset ℕ} (repS : rep ⊆ range r) (rep2 : rep.card = 2)
    (hU : avg n m (fun σ => (f.cut σ : ℝ) ^ 4) ≤ U₄)
    (hmom : ∀ i < r, dmean n m t u (fun _ _ => 1)
      (fun σ => (f.rowCut (repN t u rep i) σ : ℝ) ^ 16) ≤ A * S ^ 16)
    (exc : dmean n m t u (fun H R => if f.NoPartition r rep H R then 0 else 1)
      (fun _ => 1) ≤ ε)
    {p₁ : ℝ} {R : ℤ}
    (num : NumO r (IU n m).card (OV n m).card ((r - 1) * L : ℕ) L K ((d : ℤ) - K) p₁ R)
    (fit : (((r - 1) * L : ℕ) : ℝ) ≤ m / (64 * r))
    (m2 : avg n m (fun σ => |(f.cut σ : ℝ)| ^ 2) ≤ C₀ * S ^ 2)
    (m5 : avg n m (fun σ => |(f.cut σ : ℝ)| ^ 5) ≤ C₀ * S ^ 5)
    {D εpart εrow β : ℝ} (D1 : 1 ≤ D) (Dmax : D ≤ (IU n m).card)
    (exc0 : 0 ≤ εpart) (Good : Finset (Fin n) → Finset (Fin n) → Prop) ,
      let I := IU n m
      let O := OV n m
      let B := (r - 1) * L
      let e := (d : ℤ) - K
      let X := XT (U := I) (V := O) f.onOrders K e B L
      let Y := YT (U := I) (V := O) f.onOrders K e B L
      let T := co (U := I) (V := O) f.onOrders K e B L
      let P := √(m : ℝ)
      let Q := normSq c / m
      let a := 2 * lam r n m
      let E := slackLayerError r m L A S h ε U₄ (designationGap m A (A * h) 1 (fun _ => 0) c)
        (scoreEight m c) C C₀ M₁ M₂ k a Q
      let MM₂ := MM I O f.onOrders K e B L (gd (fun x => c x / P) fun y => Real.exp (-a * y ^ 2))
      2 * slackMajorantRate r a * (slackPartnerScale r Q) ^ 2 ≤ 1 →
      m ≤ 2 * (n - m) →
      E2 I O (fun w v => |(T w v : ℝ)| ^ 12) ≤ D ^ 12 →
      E2 I O (fun w v => ii (¬ Good (X w v) (Y w v))) ≤ εrow →
      (∀ (w : Od I) (v : Od O), Good (X w v) (Y w v) →
        ∀ b b' : ℕ, b + b' = r - 3 → ∀ j : ℤ, |j| ≤ (b + 1) * B →
          E2 (I \ X w v) (O \ Y w v)
            (fun u u' => ii (Pre f.onOrders K e b j u u' ∧
              Suf f.onOrders K e b' (-T w v + 1 - j) u u')) ≤ εpart) →
      (∀ j : ℤ, |j| ≤ (B : ℤ) → Near I O r |j| K e (rankDensityError m h j)) →
      0 < β → (∀ j : ℤ, |j| ≤ (B : ℤ) → 1 ≤ β * ((K : ℝ) + j)) →
      (∀ j : ℤ, |j| ≤ (B : ℤ) → 1 ≤ β * (O.card - ((d : ℝ) - K - j))) →
      E2 I O (fun w v => if |lin c (X w v ∪ Y w v) / P| ≤ 1 then
        |(T w v : ℝ) - FF r I O f.onOrders K e B L (X w v) (Y w v)| else 0) ≤
        Real.exp (4 * slackMajorantRate r a) *
          (-MM₂ / k + E / k + 2 * positiveSlackError r I.card B L R p₁ D εpart εrow +
            signedSlackError I O f.onOrders K e B L r D β p₁ B₁ B₂ B₃ (A / P) Q (rankDensityError m h)) := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨k, C, M₁, M₂, B₁, B₂, B₃, k0, C0, M₁0, M₂0, B₁0, B₂0, B₃0, result⟩ :=
    proposition60 (r := r) (A := A) (C₀ := C₀) (A₀ := 1) (lo := 1) (hi := 12 * r)
      one_pos (by linarith)
  refine ⟨k, C, M₁, M₂, B₁, B₂, B₃, k0, C0, M₁0, M₂0, B₁0, B₂0, B₃0, ?_⟩
  intro n m d K L t u S h η ε U₄ F c cut U f ht rep repS rep2 hU hmom exc p₁ R num fit m2 m5
    D εpart εrow β D1 Dmax exc0 Good I O B e X Y T P Q a E MM₂ hQ hUV mD hrow hcross near β0 β1 β2
  have lo : 1 ≤ a := by dsimp [a]; linarith only [cut.lam_ge, r3]
  have hi : a ≤ 12 * (r : ℝ) := by dsimp [a]; linarith only [cut.lam_le]
  let g := fun y : ℝ => if |y| ≤ 1 then (1 : ℝ) else 0
  have gcap : ∀ y, g y ≤ 1 := fun y => by unfold g; split_ifs <;> norm_num
  have gsup : ∀ y, 2 < |y| → g y = 0 := fun y hy => by
    have b : ¬ |y| ≤ 1 := by linarith
    exact ite_eq_right b
  have hv : (IU n m).card ≤ 2 * (OV n m).card := by rwa [card_IU cut.mn, card_OV cut.mn]
  have bound := result lo hi U f ht hQ g (by norm_num) gcap gsup repS rep2 hU hmom exc cut num fit C00
    m2 m5 hv D1 Dmax mD exc0 Good hrow hcross near β0 β1 β2
  refine (E2_mono (H := fun w v => gd (fun x => c x / P) g (X w v) (Y w v) *
    |(T w v : ℝ) - FF r I O f.onOrders K e B L (X w v) (Y w v)|) (fun w v => ?_)).trans ?_
  · have disj : Disjoint (X w v) (Y w v) :=
      disjoint_of_subset_left (Od.im_sub _ _) (disjoint_of_subset_right (Od.im_sub _ _) disjoint_compl_right)
    have linEq : lin c (X w v ∪ Y w v) = lin c (X w v) + lin c (Y w v) := sum_union disj
    have eq : gd (fun x => c x / P) g (X w v) (Y w v) =
        g (lin c (X w v ∪ Y w v) / P) := by
      rw [linEq]
      simp only [gd, lin, ← sum_div, add_div]
    rw [eq]
    dsimp only [g]
    split_ifs <;> simp
  · simpa only [one_mul] using bound

end Last
