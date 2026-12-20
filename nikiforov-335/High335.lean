module

public import Gap335
public import Endpoint335
public import Reduce335

@[expose] public section

noncomputable section
open Classical Matrix SimpleGraph Filter
namespace Trees335.Odd

variable {V : Type} [Fintype V] [DecidableEq V] {C : Set V} {s : ℕ}
    (x : Option (Fin s) ≃ C) {G : SimpleGraph V}

theorem res_nonpos {a : ℝ} (ha : 0 ≤ a) (i j : C) (ne : i ≠ j) :
    residual G C a i j ≤ -a * internal G C i j ∧ residual G C a i j ≤ 0 := by
  simp only [residual, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne ne,
    gram_entry, internal, Matrix.submatrix_apply, adj, adjMatrix_apply, smul_eq_mul]
  have z := Nat.cast_nonneg (α := ℝ) (shared C G i j)
  split <;> constructor <;> linarith

theorem endpoint_bounds (tree : G.IsTree) (cover : G.IsVertexCover C)
    (hs : 1 ≤ s) {y K : ℝ} (kp : 0 < K) (yk : 2*K+1 ≤ y)
    (big : (s:ℝ)*(2*K+10) < Real.sqrt (4*y+K))
    (low : (outside C G (x none) : ℝ) ≤ 5*y/2)
    (upper : ∀ i : ℕ, ((positives G)[i]?.getD 0)^2 ≤ 4*y+K)
    (lower : 4*y-K < ((positives G)[s-1]?.getD 0)^2) :
    (∀ i j, ¬ G.Adj (x (some i)) (x (some j))) ∧
    ∀ i, |(outside C G (x (some i)) : ℝ) - 4*y| ≤ K+10 := by
  let a := Real.sqrt (4*y+K)
  let b := Real.sqrt (4*y-K)
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have sa : a^2 = 4*y+K := Real.sq_sqrt (by linarith)
  have sb : b^2 = 4*y-K := Real.sq_sqrt (by linarith)
  let o := x none
  let f := fun i => x (some i)
  have da : 0 < a^2 - outside C G o := by unfold o; linarith
  have db : 0 < b^2 - outside C G o := by unfold o; linarith
  have up : ¬negDim (pivot x G a) 1 := by
    rw [← pivot_count x G da, residual_getD C cover ha 0]
    intro bad
    nlinarith [upper 0]
  have lo : negDim (pivot x G b) (Fintype.card (Fin s)) := by
    rw [Fintype.card_fin, ← pivot_count x G db]
    have e := (residual_getD C cover hb (s-1)).mpr (by
      have p := positives_nonneg G (s-1)
      nlinarith)
    rwa [Nat.sub_add_cancel hs] at e
  let F := (internal G C).submatrix f f
  let d := fun i => (outside C G (f i) : ℝ)
  let corr (u : ℝ) := diagonal fun i =>
    (residual G C u (f i) o)^2 / (u^2 - outside C G o)
  have diag (u : ℝ) (i : Fin s) :
      pivot x G u i i = u^2 - d i - corr u i i := by
    simp [pivot,res_diag,corr,d,f,o,sq]
  have ne (i : Fin s) : f i ≠ o := fun eq => by cases x.injective eq
  have small (i : Fin s) : corr b i i ≤ 10 := by
    unfold corr
    rw [diagonal_apply_eq, div_le_iff₀ db]
    have h := residual_off C tree hb.le (f i) o (ne i)
    have l := sq_le_sq.mpr (h.trans (le_abs_self _))
    change (outside C G o : ℝ) ≤ _ at low
    nlinarith [sq_nonneg (b-1)]
  have pos (i : Fin s) : 0 ≤ corr a i i := by
    unfold corr
    rw [diagonal_apply_eq]
    exact div_nonneg (sq_nonneg _) da.le
  have off (i j : Fin s) (e : i ≠ j) : pivot x G a i j ≤ -a * F i j := by
    have diff : f i ≠ f j := fun h => e (Option.some.inj (x.injective h))
    exact le_trans (sub_le_self _ (div_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (res_nonpos (G := G) ha.le _ _ (ne i)).2 (res_nonpos (G := G) ha.le _ _ (ne j)).2) da.le))
      (res_nonpos ha.le _ _ diff).1
  have symm : F.IsSymm := by
    ext i j
    exact (G.isSymm_adjMatrix (α := ℝ)).apply _ _
  have bin (i j : Fin s) : F i j = 0 ∨ F i j = 1 := by
    simp [F,internal,adj,adjMatrix_apply]; tauto
  have zero (i : Fin s) : F i i = 0 := by simp [F,internal,adj,adjMatrix_apply]
  obtain ⟨z,h⟩ := high_block_bound (d := d) (y := 4*y) (K := K) (S := corr b) (R := corr a)
    lo up (by simpa only [sb] using diag b) (by simpa only [sa] using diag a)
    small pos off symm bin zero (by simpa only [Fintype.card_fin] using big)
  constructor
  · intro i j e
    have t : F i j = 0 := congrArg (fun M => M i j) z
    simp [F,internal,adj,adjMatrix_apply,f,e] at t
  · intro i
    change |d i - 4*y| ≤ _
    rw [abs_le]
    constructor <;> linarith [h i]

/-- With k fixed, all maximizers have a labeled cover with no high-high edges
and uniformly bounded high offsets. -/
theorem eventual_bounds (s : ℕ) (hs : 1 ≤ s) :
    ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), G.IsTree →
      Maximum n (2*s+1) (ky (2*s+1) G) →
      (positives G).length = s+1 ∧
      ∃ C : Set (Fin n), G.IsVertexCover C ∧ ∃ x : Option (Fin s) ≃ C,
        (∀ i j, ¬ G.Adj (x (some i)) (x (some j))) ∧
        ∀ i, |(outside C G (x (some i)) : ℝ) - 4*(((n-1:ℕ):ℝ)/(4*s+1))| ≤ B := by
  let r : ℝ := 4*(s:ℝ)+1
  let p : ℝ := (s:ℝ)+1
  let K : ℝ := 2 * Real.sqrt (r*p^5) + 1
  let δ := min 1 (invBudget (s+1+1))⁻¹
  have pos : 0 < r := by unfold r; positivity
  have pk : 0 < K := by unfold K; positivity
  have pp : 0 < p := by unfold p; positivity
  have hδ : 0 < δ := lt_min zero_lt_one (inv_pos.mpr (invBudget_pos _))
  refine ⟨K+10, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_mass r pos (p^5/δ),
    eventually_mass r pos (2*K+1), eventually_mass r pos (100*p^2),
    eventually_mass r pos (((s:ℝ)*(2*K+10))^2)] with n hn big yk large high
  intro G tree win
  let y := ((n-1:ℕ):ℝ)/r
  let v := Real.sqrt y
  have vy : v^2 = y := Real.sq_sqrt (by unfold y; positivity)
  have mass : r*v^2 = ((n-1:ℕ):ℝ) := by rw [vy]; exact mul_div_cancel₀ _ pos.ne'
  change 2*K+1 < y at yk
  change 100*p^2 < y at large
  have yp : 1 < y := by linarith
  have small := odd_competitor (by omega) tree win (Real.sqrt_nonneg _) mass
    (show p^2 < v^2 by nlinarith [sq_nonneg p])
  have lt := tiny hδ (show 1 < v^2 by linarith) (by rwa [vy] : p^5/δ < v^2) small
  have tiny' := lt.trans_le (min_le_left _ _)
  obtain ⟨len,⟨C,cov,hc⟩,_⟩ := rigidity_of_small_loss tree s (s+1) (2*v) v
    (.inr ⟨rfl, by linarith⟩) (lt.le.trans (min_le_right _ _)) (by nlinarith)
  rw [← Set.fintypeCard_eq_ncard] at hc
  have sh (i : ℕ) :
      |((positives G)[i]?.getD 0)^2 -
        (if i < s then 2*v else if i = s then v else 0)^2| ≤ K-1 := by
    unfold K
    rw [add_sub_cancel_right]
    apply squared_offsets tree
    · rw [Fintype.card_fin,← mass]
      unfold r; ring
    · rw [Fintype.card_fin,← mass,mul_assoc]
      exact mul_le_mul_of_nonneg_left small pos.le
  have top (i : ℕ) : ((positives G)[i]?.getD 0)^2 ≤ 4*y+K := by
    have hh := (abs_le.mp (sh i)).2
    split_ifs at hh <;> linarith
  have smallLow (i : ℕ) (hi : s ≤ i) : ((positives G)[i]?.getD 0)^2 ≤ 2*y := by
    have hh := (abs_le.mp (sh i)).2
    simp only [not_lt.mpr hi, ite_false] at hh
    split_ifs at hh <;> linarith
  have smallHigh : 4*y-K < ((positives G)[s-1]?.getD 0)^2 := by
    have hh := (abs_le.mp (sh (s-1))).1
    simp only [show s-1 < s by omega, ite_true] at hh
    linarith
  have sz : (Fintype.card C : ℝ) * (Real.sqrt (2*y)+1) ≤ y/2 := by
    rw [hc, Nat.cast_add,Nat.cast_one]
    change p * _ ≤ _
    have eq : Real.sqrt (2*y)^2 = 2*y := Real.sq_sqrt (by linarith)
    nlinarith [sq_nonneg (Real.sqrt (2*y) - 10*p), sq_nonneg (p-1)]
  obtain ⟨o,ho⟩ := exists_low_hub C tree cov hc (by linarith : 0 < y) sz smallLow
  let e : Option (Fin s) ≃ C := Fintype.equivOfCardEq (by simp [hc])
  let x := e.trans (Equiv.swap (e none) o)
  have xo : x none = o := by simp [x]
  rw [← xo] at ho
  have large' : (s:ℝ)*(2*K+10) < Real.sqrt (4*y+K) := by
    apply Real.lt_sqrt_of_sq_lt
    exact high.trans (by change y < _; linarith)
  exact ⟨len,C,cov,x,endpoint_bounds x tree cov hs pk yk.le large' ho top smallHigh⟩
end Trees335.Odd
