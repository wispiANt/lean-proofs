module
public import KSUlocalJoint
@[expose] public section

/-! Uniform exclusion of small sets with nearly as many edges as vertices
and many exceptional external attachments. The scales for the rare labels
and exceptional vertices are chosen before the collision degree bound. -/
namespace ULocal
open KS KSRandom Finset KSAttachment Filter Topology
noncomputable section
variable {n k B : ℕ} {c g δ η κ ζ ε : ℝ}

theorem choose_dense (n : ℕ) (hk : 0 < (k:ℝ)) :
    (n.choose k : ℝ) ≤ Real.exp k * ((n:ℝ)/k)^k := by
  refine (Nat.choose_le_pow_div _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Real.pow_div_factorial_le_exp _ hk.le k) (by positivity))
  apply le_of_eq
  rw [div_pow]
  field_simp

theorem dense_k (P : Finset (Fin n) → Board n → Prop)
    (hc : 0 < c) (hn : 0 < (n:ℝ)) (hp : c/n < 1) (hg : 0 ≤ g) (hd : 0 < δ)
    (margin : 6+3*c+c*Real.exp 1 ≤ δ/4*g)
    (small : B*ε*(c*Real.exp g) ≤ 1)
    (thin : ζ*(c*Real.exp g) ≤ 1) (he : 0 < η) (cut : η * Real.exp g ≤ 1)
    (hκ : 0 < κ) (hex : ε*Real.exp g ≤ 1)
    (plan : ∀ W, κ*n ≤ W.card → (W.card:ℝ) ≤ ε*n → charged (P W) W B δ η ζ κ) :
    mass (c/n) (fun s : Board n => ∃ W, W.card = k ∧ κ*n ≤ W.card ∧
      (W.card : ℝ) ≤ ε*n ∧ P W s) ≤
      (2/κ^2) / (n:ℝ)^2 := by
  classical
  let Q := fun (W : Finset (Fin n)) s => κ*n ≤ W.card ∧ (W.card : ℝ) ≤ ε*n ∧ P W s
  let J := (univ : Finset (Fin n)).powersetCard k
  have hp0 := div_nonneg hc.le hn.le
  refine (KSRect.union_bound hp0 hp.le J Q ?_).trans ?_
  · rintro s ⟨W,hk,h⟩
    exact ⟨W,mem_powersetCard.mpr ⟨subset_univ _,hk⟩,h⟩
  by_cases both : κ*n ≤ k ∧ (k:ℝ) ≤ ε*n
  swap
  · have q : ∑ W ∈ J, mass (c/n) (Q W) = 0 := by
      apply sum_eq_zero
      intro W hw
      have z : Q W = fun _ => False := by
        funext s
        exact propext ⟨fun h => both (by rw [← (mem_powersetCard.mp hw).2]; exact ⟨h.1,h.2.1⟩),False.elim⟩
      simp [z,mass]
    rw [q]
    positivity
  have kp := (mul_pos hκ hn).trans_le both.1
  have per (W) (hw : W ∈ J) :
      ((n:ℝ)/k)^k * mass (c/n) (Q W) ≤ 2*Real.exp (-4*k) := by
    have eq : W.card = k := (mem_powersetCard.mp hw).2
    subst k
    have sc : B*W.card*((c/n)*Real.exp g) ≤ 1 := by
      have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left both.2 (Nat.cast_nonneg B))
        (show 0 ≤ c/n*Real.exp g by positivity)
      refine b.trans (le_trans (le_of_eq ?_) small)
      field_simp
    have tc : ζ*n*((c/n)*Real.exp g) ≤ 1 :=
      le_trans (le_of_eq (by field_simp : ζ*n*((c/n)*Real.exp g) = ζ*(c*Real.exp g))) thin
    have xx : Real.exp g ≤ n/(W.card:ℝ) := by
      rw [le_div_iff₀ kp]
      linarith only [mul_le_mul_of_nonneg_left both.2 (Real.exp_pos g).le,
        mul_le_mul_of_nonneg_right hex hn.le]
    refine le_trans ?_ (joint_bound W (P W) hc hn hp hg hd margin sc tc he cut hκ both.1 xx
      (plan W both.1 both.2))
    exact mul_le_mul_of_nonneg_left (mass_mono hp0 hp.le fun _ h => h.2.2) (by positivity)
  rw [← mul_le_mul_iff_right₀ (show 0 < ((n:ℝ)/k)^k by positivity),mul_sum]
  refine (sum_le_sum per).trans ?_
  unfold J
  rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_right (choose_dense n kp) (by positivity)).trans ?_
  have eb : ((κ*n:ℝ)^2) ≤ Real.exp (3*k) := by
    have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 3*(k:ℝ) by positivity)
    exact (pow_le_pow_left₀ (by positivity) both.1 2).trans (by nlinarith)
  have e : Real.exp k * Real.exp (-4*k) = (Real.exp (3*k))⁻¹ := by
    rw [← Real.exp_add,← Real.exp_neg]
    congr 1
    ring
  have a : Real.exp k * Real.exp (-4*k) ≤ 1/(κ*n)^2 := by
    rw [e,← one_div]
    exact one_div_le_one_div_of_le (by positivity) eb
  have b := mul_le_mul_of_nonneg_left a (show 0 ≤ ((n:ℝ)/k)^k*2 by positivity)
  convert b using 1 <;> ring
theorem dense {c δ : ℝ} (hc : 0 < c) (hd : 0 < δ) :
    ∃ ζ > (0:ℝ), ∃ η > (0:ℝ), ∀ B : ℕ, ∃ ε > (0:ℝ), ∀ κ > (0:ℝ), ∃ ρ > (0:ℝ),
    ∀ P : ∀ n, Finset (Fin n) → Board n → Prop,
    (∀ᶠ n : ℕ in atTop, ∀ W : Finset (Fin n),
      κ*n ≤ W.card → (W.card : ℝ) ≤ ε*n →
      ∀ s, P n W s → (1-ρ)*W.card ≤ ((inside W (U.net s)).card:ℝ) ∧
        (tame δ η W (U.net s) → ∃ T : Finset (Fin n), (T.card:ℝ) ≤ ζ*n ∧
         ∃ N : Slots W W → Finset (Slots W W), (∀ x, (N x).card ≤ B*W.card) ∧
         (∀ x y, y ∈ N x ↔ x ∈ N y) ∧
         ∀ z, P n W z → tame δ η W (U.net z) →
           outside (U.net z) W W = outside (U.net s) W W →
           δ*W.card ≤ ((crude W T N (firstSample (U.net z) W W)).card:ℝ))) →
    Tendsto (fun n : ℕ => mass (c/n) (fun s : Board n =>
      ∃ W, κ*n ≤ W.card ∧ (W.card : ℝ) ≤ ε*n ∧ P n W s)) atTop (𝓝 0) := by
  let g := 4*(6+3*c+c*Real.exp 1)/δ
  have hg : 0 < g := by unfold g; positivity
  have margin : 6+3*c+c*Real.exp 1 ≤ δ/4*g := by unfold g; exact le_of_eq (by field_simp)
  let ζ := 1/(c*Real.exp g)
  let η := 1/Real.exp g
  have thin : ζ*(c*Real.exp g) ≤ 1 := by unfold ζ; exact le_of_eq (by field_simp)
  have cut : η * Real.exp g ≤ 1 := by unfold η; exact le_of_eq (by field_simp)
  have he : 0 < η := by unfold η; positivity
  refine ⟨ζ,by unfold ζ; positivity,η,he,?_⟩
  intro B
  let ε := 1/(((B:ℝ)*c+1)*Real.exp g)
  have small : B*ε*(c*Real.exp g) ≤ 1 := by
    unfold ε
    field_simp
    linarith
  have hex : ε*Real.exp g ≤ 1 := by
    unfold ε
    field_simp
    linarith [mul_nonneg (Nat.cast_nonneg B) hc.le]
  refine ⟨ε,by unfold ε; positivity,?_⟩
  intro κ hκ
  refine ⟨κ,hκ,?_⟩
  intro P plan
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (KSApprox.tendsto_rate (2/κ^2)) ?_ ?_
  · filter_upwards [valid hc.le] with n hn
    exact mass_nonneg' hn.2.1 hn.2.2.le _
  filter_upwards [plan,valid hc.le] with n pn hn
  let F := fun k s => ∃ W, W.card = k ∧ κ*n ≤ W.card ∧ (W.card:ℝ) ≤ ε*n ∧ P n W s
  refine (KSRect.union_bound hn.2.1 hn.2.2.le (Icc 1 n) F ?_).trans ?_
  · rintro s ⟨W,l,h,p⟩
    have kp : 0 < W.card := Nat.cast_pos.mp ((mul_pos hκ hn.1).trans_le l)
    exact ⟨W.card,mem_Icc.mpr ⟨kp,(card_le_univ W).trans_eq (Fintype.card_fin n)⟩,
      W,rfl,l,h,p⟩
  have step (k : ℕ) : mass (c/n) (F k) ≤ (2/κ^2)/(n:ℝ)^2 :=
    dense_k (P n) hc hn.1 hn.2.2 hg.le hd margin small thin he cut hκ hex pn
  refine (sum_le_sum fun k _ => step k).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  have p := hn.1
  exact le_of_eq (by field_simp)
#print axioms dense
end
end ULocal
