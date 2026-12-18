module

public import NearHalf.Deletion
public import NearHalf.Peaks
public import Mathlib.Data.Real.Archimedean

@[expose] public section

/-! A uniform gap on the finite terminal cube and moving-bias stability.
No biased extremal bound above one half is used. -/
open EF Finset
noncomputable section
namespace NearHalf
variable {n r t H a : ℕ} {p : ℝ}

/-- A finite collection of positive tolerances can be met simultaneously. -/
theorem common_tol {α : Type} (s : Finset α) (Q : α → ℝ → Prop)
    (mono : ∀ x u v, 0 < u → u ≤ v → Q x v → Q x u)
    (each : ∀ x ∈ s, ∃ u > 0, Q x u) : ∃ u > 0, ∀ x ∈ s, Q x u := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert x s hx ih =>
    obtain ⟨v,hv,ev⟩ := each x (mem_insert_self _ _)
    obtain ⟨u,hu,eu⟩ := ih fun y hy => each y (mem_insert_of_mem hy)
    have pos := lt_min hu hv
    refine ⟨min u v,pos,fun y hy => ?_⟩
    rcases mem_insert.mp hy with rfl|hy
    · exact mono _ _ _ pos (min_le_right _ _) ev
    · exact mono _ _ _ pos (min_le_left _ _) (eu y hy)

private theorem prod_change {α : Type} (s : Finset α) {f g : α → ℝ} {d : ℝ}
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (h : ∀ i, |f i - g i| ≤ d) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ s.card*d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    have e : 0 ≤ ∏ j ∈ s, g j := prod_nonneg fun j _ => (hg j).1
    have b : (∏ j ∈ s, g j) ≤ 1 := prod_le_one₀ (fun j _ => (hg j).1) (fun j _ => (hg j).2)
    rw [show f i*(∏ j ∈ s, f j) - g i*(∏ j ∈ s, g j) =
      f i*((∏ j ∈ s, f j) - ∏ j ∈ s, g j) + (f i-g i)*(∏ j ∈ s, g j) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (hf i).1,abs_of_nonneg e,add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (hf i).2).trans ih)
      ((mul_le_of_le_one_right (abs_nonneg _) b).trans (h i))

theorem pow_change {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (k : ℕ) : |x^k-y^k| ≤ k*|x-y| := by
  simpa using prod_change (range k) (f := fun _ => x) (g := fun _ => y)
    (fun _ => hx) (fun _ => hy) (fun _ => le_rfl : ∀ _ : ℕ, |x-y| ≤ |x-y|)

theorem mass_change (hp : 0 < p) (hu : p ≤ 11/20) (A : Family n) :
    |μ p A - μ (1/2) A| ≤ 2^n * (n*|p-1/2|) := by
  have hp' : p ≤ 1 := by linarith
  have hq : 0 ≤ 1-p := by linarith
  have half : (0:ℝ) ≤ 1/2 ∧ (1:ℝ)/2 ≤ 1 := by norm_num
  have bound (X : PointSet n) :
      |p^X.card*(1-p)^(n-X.card) - (1/2:ℝ)^X.card*(1-1/2)^(n-X.card)| ≤
        n*|p-1/2| := by
    have hc := card_finset_fin_le X
    have ex := pow_change ⟨hp.le,hp'⟩ half X.card
    have ey := pow_change ⟨hq,sub_le_self 1 hp.le⟩
      (show (0:ℝ) ≤ 1-1/2 ∧ (1:ℝ)-1/2 ≤ 1 by norm_num) (n-X.card)
    rw [show 1-p-(1-1/2) = -(p-1/2) by ring,abs_neg,Nat.cast_sub hc] at ey
    let x := X.card
    rw [show p^X.card*(1-p)^(n-X.card) - (1/2:ℝ)^X.card*(1-1/2)^(n-X.card) =
      (p^x-(1/2)^x)*(1-p)^(n-x) + (1/2)^x*((1-p)^(n-x)-(1-1/2)^(n-x)) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hq _),
      abs_of_nonneg (pow_nonneg half.1 _)]
    have h := add_le_add
      ((mul_le_of_le_one_right (abs_nonneg (p^x-(1/2)^x))
        (show (1-p)^(n-x) ≤ 1 from pow_le_one₀ hq (sub_le_self 1 hp.le))).trans ex)
      ((mul_le_of_le_one_left (abs_nonneg _) (show (1/2:ℝ)^x ≤ 1 from pow_le_one₀ half.1 half.2)).trans ey)
    exact h.trans (by linarith)
  unfold μ
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have h := sum_le_sum (s := A) fun X _ => bound X
  rw [sum_const,nsmul_eq_mul] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have le : A.card ≤ 2^n := by simpa using card_le_univ A
  exact_mod_cast le

theorem product_change (hp : 0 < p) (hu : p ≤ 11/20) (F : Fin r → Family H) :
    |productMass p F - productMass (1/2) F| ≤ r * (2^H * (H*|p-1/2|)) := by
  have e := prod_change univ
    (fun i => And.intro (mass_nn hp hu (F i)) (mass_le hp hu (F i)))
    (fun i => And.intro (mass_nn (by norm_num : (0:ℝ) < 1/2) (by norm_num) (F i))
      (mass_le (by norm_num) (by norm_num) (F i)))
    (fun i => mass_change hp hu (F i))
  simpa [productMass] using e

theorem V_pos (r t a : ℕ) : 0 < V r t a := by
  apply div_pos _ (by positivity)
  exact sum_pos' (fun _ _ => by positivity) ⟨0,by simp,by simp⟩

theorem terminal_dimension {I : Finset ℕ} (hr : 3 ≤ r) (hi : Peaks r t I)
    (P : ℝ) (hp : 0 < P) :
    ∃ H : ℕ, t ≤ H ∧ r ∣ H-t ∧ (∀ b ∈ I, t+r*b ≤ H) ∧
      5 < (H:ℝ) * (P/(10*r))^2 := by
  have rp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  obtain ⟨N,hN⟩ := exists_nat_gt (5/(P/(10*r))^2)
  let L := N + I.max' hi.1
  refine ⟨t+r*L,Nat.le_add_right _ _,by simp,?_,?_⟩
  · intro b hb
    exact Nat.add_le_add_left (Nat.mul_le_mul_left r
      ((le_max' _ _ hb).trans (Nat.le_add_left _ N))) _
  have le : N ≤ t+r*L := by
    have : L ≤ r*L := Nat.le_mul_of_pos_left L (by omega)
    unfold L at *
    omega
  exact (div_lt_iff₀ (by positivity)).mp (hN.trans_le (by exact_mod_cast le))


theorem finite_gap {α : Type} [Fintype α] (f : α → ℝ) (M : ℝ) :
    ∃ δ > 0, ∀ x, f x < M → f x ≤ M-δ := by
  obtain ⟨δ,hδ,h⟩ := common_tol univ (fun x u => f x < M → f x ≤ M-u)
    (fun _ _ _ _ h e h' => by linarith [e h'])
    (fun x _ => by
      by_cases hx : f x < M
      · exact ⟨M-f x,by linarith,fun _ => by linarith⟩
      · exact ⟨1,one_pos,fun h => (hx h).elim⟩)
  exact ⟨δ,hδ,fun x => h x (mem_univ x)⟩

/-- Every row is close to the same maximizing core. The radius is fixed
before n is chosen. -/
theorem stability (hr : 3 ≤ r) (ht : 1 ≤ t) {I : Finset ℕ} (hi : Peaks r t I)
    (ha : a ∈ I) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∃ H : ℕ, ∀ n ≥ H, ∀ p : ℝ, |p-1/2| < δ →
      ∀ F : Fin r → Family n, (∀ i, Up (F i)) → Cross t F →
        V r t a ^ r - δ ≤ productMass p F →
        ∃ b ∈ I, ∃ C : PointSet n, C.card = t+r*b ∧
          ∀ i, distMass p (F i) (omissions C b) < ε := by
  let M := V r t a ^ r
  let P := M/2
  have hM : 0 < M := pow_pos (V_pos ..) _
  have hP : 0 < P := half_pos hM
  obtain ⟨H,hn,hd,fit,large⟩ := terminal_dimension hr hi P hP
  obtain ⟨gap,hgap,sep⟩ := finite_gap
    (fun G : Fin r → Family H => productMass (1/2) G) M
  let η := min P (min (gap/3) (7/50*P*ε/3))
  have hη : 0 < η := by unfold η; positivity
  let K : ℝ := r * (2^H * (H:ℝ))
  have hK : 0 < K := by
    have h1 : 0 < H := by omega
    have h2 : 0 < r := by omega
    unfold K; positivity
  let δ := min (1/20) (min η (η/K))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,H,?_⟩
  intro n hn' p hp F up cross big
  have hp' := abs_lt.mp (hp.trans_le (min_le_left _ _))
  have low : 9/20 ≤ p := by linarith
  have high : p ≤ 11/20 := by linarith
  have e : δ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have eP : η ≤ P := min_le_left _ _
  have eg : η ≤ gap/3 := (min_le_right _ _).trans (min_le_left _ _)
  have ee : η ≤ 7/50*P*ε/3 := (min_le_right _ _).trans (min_le_right _ _)
  change M-δ ≤ productMass p F at big
  have B : P ≤ productMass p F := by unfold P at *; linarith
  obtain ⟨G,f,hG,_,gain,err⟩ := deletion hr low high hP large hn' F up cross B
  have pert : |productMass p G - productMass (1/2) G| < η := by
    have h : |p-1/2| < η/K := hp.trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
    apply lt_of_le_of_lt (product_change (by linarith) high G)
    have b := (lt_div_iff₀ hK).mp h
    unfold K at b
    linarith only [b]
  have maxG := terminal hr ht hn hd hi fit ha G hG
  have exactG : productMass (1/2) G = M := by
    apply maxG.1.eq_or_lt.resolve_right
    intro lt
    have s : productMass (1/2) G ≤ M-gap := sep G lt
    linarith only [s,(abs_lt.mp pert).2,gain,big,e,eg,hgap]
  obtain ⟨b,hb,C,hC,rows⟩ := maxG.2.mp exactG
  refine ⟨b,hb,C.map f,(card_map _).trans hC,fun i => ?_⟩
  have h := err i
  rw [rows i,free_block] at h
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 7/50*P by positivity)
  linarith only [h,exactG,(abs_lt.mp pert).2,big,e,ee,hη]
end NearHalf
