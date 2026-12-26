module
public import KSUlocalCrude
@[expose] public section

/-! Encode a vertex colouring by its monochromatic edges and a single
colour per component. This controls the entropy of near-bipartitions. -/
namespace U
open Finset KS ULocal
noncomputable section
variable {V : Type} [LinearOrder V]

private def Closed (E : V → V → Prop) (W Y : Finset V) : Prop :=
  ∀ i ∈ W, ∀ j ∈ W, E i j → (i ∈ Y ↔ j ∈ Y)

private theorem markers (E : V → V → Prop) (W : Finset V) (L : ℕ)
    (far : ∀ Y ⊆ W, Y.Nonempty → Closed E W Y → L ≤ Y.card) :
    ∃ R ⊆ W, R.card * L ≤ W.card ∧
    ∀ Y ⊆ W, Y.Nonempty → Closed E W Y → ∃ r ∈ R, r ∈ Y := by
  classical
  let hits := fun R : Finset V => ∀ Y ⊆ W, Y.Nonempty → Closed E W Y → ∃ r ∈ R, r ∈ Y
  let F := W.powerset.filter hits
  have mem : W ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,?_⟩
    rintro Y sub ⟨y,hy⟩ _
    exact ⟨y,sub hy,hy⟩
  obtain ⟨R,hr,mi⟩ := exists_min_image F Finset.card ⟨W,mem⟩
  obtain ⟨rs,hit⟩ := mem_filter.mp hr
  have rw' := mem_powerset.mp rs
  let T := fun r => W.filter fun x => ∀ Y, Closed E W Y → (r ∈ Y ↔ x ∈ Y)
  have dis : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint (T r) (T s) := by
    intro r hr s hs ne
    apply disjoint_left.mpr
    intro x rx sx
    have h : hits (R.erase r) := by
      intro Y sub hn cl
      obtain ⟨v,hv,vy⟩ := hit _ sub hn cl
      by_cases eq : v = r
      · subst v
        exact ⟨s,mem_erase.mpr ⟨ne.symm,hs⟩,
          ((mem_filter.mp sx).2 Y cl).mpr (((mem_filter.mp rx).2 Y cl).mp vy)⟩
      exact ⟨v,mem_erase.mpr ⟨eq,hv⟩,vy⟩
    exact Nat.not_le_of_lt (card_erase_lt_of_mem hr)
      (mi _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans rw'),h⟩))
  have large (r : V) (hr : r ∈ R) : L ≤ (T r).card := by
    apply far _ (filter_subset _ _) ⟨r,mem_filter.mpr ⟨rw' hr,fun _ _ => Iff.rfl⟩⟩
    intro i hi j hj e
    simp only [mem_filter,hi,hj,true_and]
    exact ⟨fun h Y c => (h Y c).trans (c i hi j hj e),
      fun h Y c => (h Y c).trans (c i hi j hj e).symm⟩
  have sub : R.biUnion T ⊆ W := by
    intro i hi
    obtain ⟨r,_,h⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp h).1
  refine ⟨R,rw',?_,hit⟩
  have a := card_le_card sub
  rw [card_biUnion (by exact fun _ hr _ hs ne => dis _ hr _ hs ne)] at a
  simpa using (sum_le_sum large).trans a

def monoEdges (W S : Finset V) (E : V → V → Prop) :=
  (ULocal.inside W E).filter fun e => e.1 ∈ S ↔ e.2 ∈ S

private theorem recover (E : V → V → Prop) (sym : rev E = E) (W R : Finset V)
    (hit : ∀ Y ⊆ W, Y.Nonempty → Closed E W Y → ∃ r ∈ R, r ∈ Y)
    {S T : Finset V} (hs : S ⊆ W) (ht : T ⊆ W) (a : monoEdges W S E = monoEdges W T E)
    (b : S ∩ R = T ∩ R) : S = T := by
  classical
  let Y := W.filter fun i => ¬ (i ∈ S ↔ i ∈ T)
  have transfer (i : V) (hi : i ∈ W) (j : V) (hj : j ∈ W) (lt : i < j) (e : E i j) :
      i ∈ Y ↔ j ∈ Y := by
    have q : (i,j) ∈ ULocal.inside W E :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,lt,e⟩
    have eq := Finset.ext_iff.mp a (i,j)
    simp only [monoEdges,mem_filter,q,true_and] at eq
    simp only [Y,mem_filter,hi,hj,true_and]
    tauto
  have cl : Closed E W Y := by
    intro i hi j hj e
    rcases lt_trichotomy i j with lt | eq | gt
    · exact transfer i hi j hj lt e
    · rw [eq]
    exact (transfer j hj i hi gt (by rw [← sym]; exact e)).symm
  ext i
  by_contra no
  have hi : i ∈ W := by
    by_cases h : i ∈ S
    · exact hs h
    by_cases h' : i ∈ T
    · exact ht h'
    exact False.elim (no (iff_of_false h h'))
  obtain ⟨r,hr,hy⟩ := hit Y (filter_subset _ _) ⟨i,mem_filter.mpr ⟨hi,no⟩⟩ cl
  have eq := Finset.ext_iff.mp b r
  exact (mem_filter.mp hy).2 (by simpa [hr] using eq)

theorem power_sum {I : Type} (Q : Finset I) (u : ℝ) :
    ∑ S ∈ Q.powerset, Real.exp (-u * S.card) = (Real.exp (-u) + 1)^Q.card := by
  classical
  have eq := Finset.prod_add (s := Q) (fun _ => Real.exp (-u)) (fun _ => (1:ℝ))
  simp only [prod_const,one_pow,mul_one] at eq
  rw [eq]
  exact sum_congr rfl fun S _ => by rw [mul_comm,Real.exp_natCast_mul]

theorem role_tilt {ε θ : ℝ} (he : 0 < ε) (L : ℕ) (hl : 0 < L)
    (big : 4 ≤ ε * L) (small : L * θ ≤ ε/4)
    {q r m : ℕ} (hq : q ≤ 2*m) (hr : r * L ≤ m) :
    (Real.exp (-(L:ℝ))+1)^q * (2:ℝ)^r ≤
      Real.exp (ε*m) * Real.exp (-(L:ℝ)*(θ*m)) := by
  have lp : (0:ℝ) < L := by exact_mod_cast hl
  have a : Real.exp (-(L:ℝ)) ≤ ε/4 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (L:ℝ)) he.le]
  have b : (r:ℝ) ≤ ε/4*m := by
    have hr' : (r:ℝ) * L ≤ m := by exact_mod_cast hr
    nlinarith [mul_le_mul_of_nonneg_right big (Nat.cast_nonneg r : (0:ℝ) ≤ r),
      mul_le_mul_of_nonneg_left hr' he.le]
  have c : (q:ℝ) ≤ 2*m := by exact_mod_cast hq
  refine le_trans (mul_le_mul
    (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (Real.exp (-(L:ℝ)))) q)
    (pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ Real.exp 1 by
      simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1) r)
    (by positivity) (by positivity)) ?_
  rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul,← Real.exp_add,← Real.exp_add,
    Real.exp_le_exp]
  nlinarith [mul_le_mul c a (Real.exp_pos _).le (by positivity),
    mul_le_mul_of_nonneg_right small (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

theorem role_count {ε : ℝ} (he : 0 < ε) :
    ∃ θ > (0:ℝ), ∃ L : ℕ, 0 < L ∧
    ∀ {V : Type} [Fintype V] [LinearOrder V] (E : V → V → Prop) (_sym : rev E = E)
      (W : Finset V), (ULocal.inside W E).card ≤ 2 * W.card →
      (∀ Y ⊆ W, Y.Nonempty → (∀ i ∈ W, ∀ j ∈ W, E i j → (i ∈ Y ↔ j ∈ Y)) → L ≤ Y.card) →
      ((W.powerset.filter (fun S =>
        ((((ULocal.inside W E).filter (fun e => e.1 ∈ S ↔ e.2 ∈ S)).card:ℝ)) ≤ θ*W.card)).card:ℝ)
        ≤ Real.exp (ε*W.card) := by
  classical
  obtain ⟨L,hl⟩ := exists_nat_gt (4/ε)
  have lp : (0:ℝ) < L := lt_trans (by positivity) hl
  have l : 0 < L := by exact_mod_cast lp
  let θ := ε/4/L
  refine ⟨θ,by unfold θ; positivity,L,l,?_⟩
  intro V _ _ E sym W hq far
  obtain ⟨R,_,hr,hit⟩ := markers E W L far
  let S := W.powerset.filter fun s => (monoEdges W s E).card ≤ θ * W.card
  let Q := ULocal.inside W E
  let f := fun s => (monoEdges W s E,s ∩ R)
  let w := fun p : Finset (V × V) × Finset V => Real.exp (-(L:ℝ)*p.1.card)
  have inj : Set.InjOn f ↑S := by
    intro s hs t ht eq
    exact recover E sym W R hit (mem_powerset.mp (mem_filter.mp hs).1)
      (mem_powerset.mp (mem_filter.mp ht).1) (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  have sub : S.image f ⊆ Q.powerset ×ˢ R.powerset := by
    intro x hx
    obtain ⟨s,_,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨mem_powerset.mpr (filter_subset _ _),mem_powerset.mpr inter_subset_right⟩
  change (S.card:ℝ) ≤ _
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-(L:ℝ)*(θ*W.card)))
  calc
    _ = ∑ _ ∈ S, Real.exp (-(L:ℝ)*(θ*W.card)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ s ∈ S, w (f s) := by
      apply sum_le_sum
      intro s hs
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (mem_filter.mp hs).2 (by linarith))
    _ = ∑ y ∈ S.image f, w y := (sum_image inj).symm
    _ ≤ ∑ y ∈ Q.powerset ×ˢ R.powerset, w y :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => (Real.exp_pos _).le
    _ = (Real.exp (-(L:ℝ))+1)^Q.card * (2:ℝ)^R.card := by
      rw [sum_product,← power_sum]
      simp only [w,sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
      rw [← mul_sum,mul_comm]
    _ ≤ _ := role_tilt he L l (by linarith [(div_lt_iff₀ he).mp hl])
      (by unfold θ; rw [mul_div_cancel₀ _ lp.ne']) hq hr

theorem few_sets {ε : ℝ} (he : 0 < ε) :
    ∃ θ > (0:ℝ), ∀ {I : Type} (W : Finset I),
      ((W.powerset.filter (fun S => (S.card:ℝ) ≤ θ*W.card)).card:ℝ) ≤ Real.exp (ε*W.card) := by
  classical
  obtain ⟨L,hl⟩ := exists_nat_gt (4/ε)
  have lp : (0:ℝ) < L := lt_trans (by positivity) hl
  have l : 0 < L := by exact_mod_cast lp
  let θ := ε/4/L
  refine ⟨θ,by unfold θ; positivity,?_⟩
  intro I W
  let S := W.powerset.filter fun s => (s.card:ℝ) ≤ θ * W.card
  change (S.card:ℝ) ≤ _
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-(L:ℝ)*(θ*W.card)))
  calc
    _ = ∑ _ ∈ S, Real.exp (-(L:ℝ)*(θ*W.card)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ s ∈ S, Real.exp (-(L:ℝ)*s.card) := by
      apply sum_le_sum
      intro s hs
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (mem_filter.mp hs).2 (by linarith))
    _ ≤ ∑ s ∈ W.powerset, Real.exp (-(L:ℝ)*s.card) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
    _ = (Real.exp (-(L:ℝ))+1)^W.card * (2:ℝ)^0 := by rw [power_sum,pow_zero,mul_one]
    _ ≤ _ := role_tilt he L l (by linarith [(div_lt_iff₀ he).mp hl])
      (by unfold θ; rw [mul_div_cancel₀ _ lp.ne']) (by omega) (by simp)

end
end U
