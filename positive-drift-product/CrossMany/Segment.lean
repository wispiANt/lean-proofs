module
public import CrossMany.Calibration
@[expose] public section
noncomputable section
open EF Finset Real
namespace CrossMany.Atom
variable {m a j u v : ℕ} {Y x : PointSet m} {w β l e : ℝ} {D : PointSet m → ℤ}

def segment (Y x : PointSet m) (u v : ℕ) : Family m :=
  univ.filter fun X => X ∩ Y = x ∧ u < X.card ∧ X.card ≤ v

theorem exact_count (hx : x ⊆ Y) (bj : x.card ≤ j) :
    (univ.filter (fun X : PointSet m => X ∩ Y = x ∧ X.card = j)).card =
      (m-Y.card).choose (j-x.card) := by
  rw [show m-Y.card = Yᶜ.card by rw [card_compl,Fintype.card_fin],← card_powersetCard]
  apply card_bij' (fun X _ => X \ Y) (fun Z _ => Z ∪ x)
  · intro X h
    obtain ⟨p,q⟩ := (mem_filter.mp h).2
    refine mem_powersetCard.mpr ⟨fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2,?_⟩
    have f := card_inter_add_card_sdiff X Y
    rw [p] at f
    omega
  · intro Z h
    obtain ⟨u,v⟩ := mem_powersetCard.mp h
    have d : Disjoint Z Y := disjoint_left.mpr fun _ i => mem_compl.mp (u i)
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp d,empty_union,inter_eq_left.mpr hx]
    rw [card_union_of_disjoint (d.mono_right hx),v]; omega
  · intro X h
    rw [← (mem_filter.mp h).2.1]
    ext; simp only [mem_union,mem_sdiff,mem_inter]; tauto
  intro Z h
  have u := (mem_powersetCard.mp h).1
  ext i
  have z : i ∈ Z → i ∉ Y := fun l => mem_compl.mp (u l)
  have y : i ∈ x → i ∈ Y := fun l => hx l
  simp only [mem_union,mem_sdiff]
  tauto

theorem segment_sum (hx : x ⊆ Y) (fit : ∀ j : ℕ, u < j → j ≤ v → x.card ≤ j) :
    weight w (segment Y x u v)/S w m a =
      ∑ i ∈ Ico u v, cell m Y.card (i+1) x.card w (S w m a) := by
  have mem (X) (h : X ∈ segment Y x u v) : X.card-1 ∈ Ico u v := by
    obtain ⟨_,l,r⟩ := (mem_filter.mp h).2
    rw [mem_Ico]; omega
  rw [weight,← sum_fiberwise_of_maps_to mem,sum_div]
  apply sum_congr rfl
  intro i hi
  obtain ⟨l,r⟩ := mem_Ico.mp hi
  have eq : (segment Y x u v).filter (fun X => X.card-1 = i) =
      univ.filter (fun X : PointSet m => X ∩ Y = x ∧ X.card = i+1) := by
    ext X
    simp only [segment,mem_filter,mem_univ,true_and]
    grind
  rw [eq]
  unfold cell ThreeWise.bin
  congr 1
  rw [sum_congr rfl (fun X h => congrArg (w^·) (mem_filter.mp h).2.2),sum_const,
    nsmul_eq_mul,exact_count hx (fit (i+1) (by omega) r)]

theorem model_sum (h : u ≤ v) (Y x : PointSet m) (a : ℕ) (β l : ℝ) :
    ∑ i ∈ Ico u v, model a Y.card (i+1) x.card β l =
      Heights.mass Y β x*(exp (l*((v:ℝ)-a))-exp (l*((u:ℝ)-a))) := by
  let f := fun i : ℕ => exp (l*((i:ℝ)-a))
  rw [← show ∑ i ∈ Ico u v, (f (i+1)-f i) = _ from sum_Ico_sub f h,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold model f Heights.mass
  have e : exp (-l)*exp (l*(((i+1:ℕ):ℝ)-a)) = exp (l*((i:ℝ)-a)) := by
    rw [← exp_add]; congr 1; push_cast; ring
  linear_combination -(β^x.card*(1-β)^(Y.card-x.card))*e

def added (Y : PointSet m) (a : ℕ) (D : PointSet m → ℤ) : Family m :=
  univ.filter fun X => a < X.card ∧ (X.card:ℤ)-a ≤ D (X ∩ Y)
def removed (Y : PointSet m) (a : ℕ) (D : PointSet m → ℤ) : Family m :=
  univ.filter fun X => X.card ≤ a ∧ D (X ∩ Y) < (X.card:ℤ)-a

def plus (Y : PointSet m) (β l : ℝ) (D : PointSet m → ℤ) :=
  Heights.avg Y β fun x => max (exp (l*D x)-1) 0
def minus (Y : PointSet m) (β l : ℝ) (D : PointSet m → ℤ) :=
  Heights.avg Y β fun x => max (1-exp (l*D x)) 0

theorem gain_bound (h : Calibrated Y a w β l e D) (ep : 0 ≤ e) (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    weight w (added Y a D)/S w m a ≤ (1+e)*plus Y β l D := by
  have mem (X) (_ : X ∈ added Y a D) : X ∩ Y ∈ Y.powerset := mem_powerset.mpr inter_subset_right
  rw [weight,← sum_fiberwise_of_maps_to mem,sum_div,plus,Heights.avg,mul_sum]
  apply sum_le_sum
  intro x hx
  have sub := mem_powerset.mp hx
  obtain ⟨u,f,g⟩ := h x sub
  have eq : (added Y a D).filter (fun X => X ∩ Y = x) = segment Y x a u := by
    ext X
    simp only [added,segment,mem_filter,mem_univ,true_and]
    grind
  rw [eq]
  have nn := Heights.mass_nn b0 b1 Y x
  by_cases hu : a ≤ u
  · change weight w (segment Y x a u)/S w m a ≤ _
    rw [segment_sum (a := a) (w := w) sub (fun j hj ju =>
      (g j ((min_le_left _ _).trans_lt hj) (ju.trans (le_max_right _ _))).1)]
    trans ∑ i ∈ Ico a u, (1+e)*model a Y.card (i+1) x.card β l
    · apply sum_le_sum
      intro i hi
      obtain ⟨z,v⟩ := mem_Ico.mp hi
      exact (g _ ((min_le_left _ _).trans_lt (Nat.lt_succ_of_le z))
        (Nat.le_trans v (le_max_right _ _))).2.2
    rw [← mul_sum,model_sum hu,sub_self,mul_zero,exp_zero,← f,Int.cast_sub,Int.cast_natCast,
      Int.cast_natCast]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_left _ _) nn) (by positivity)
  have emp : segment Y x a u = ∅ := by ext; simp [segment]; omega
  rw [emp,sum_empty,zero_div]
  exact mul_nonneg (by positivity) (mul_nonneg nn (le_max_right _ _))

theorem loss_bound (h : Calibrated Y a w β l e D) (lp : 0 ≤ l)
    (wp : 0 < w) :
    (1-e)*minus Y β l D ≤ weight w (removed Y a D)/S w m a := by
  have mem (X) (_ : X ∈ removed Y a D) : X ∩ Y ∈ Y.powerset := mem_powerset.mpr inter_subset_right
  rw [weight,← sum_fiberwise_of_maps_to mem,sum_div,minus,Heights.avg,mul_sum]
  apply sum_le_sum
  intro x hx
  have sub := mem_powerset.mp hx
  obtain ⟨u,f,g⟩ := h x sub
  have eq : (removed Y a D).filter (fun X => X ∩ Y = x) = segment Y x u a := by
    ext X
    simp only [removed,segment,mem_filter,mem_univ,true_and]
    grind
  rw [eq,← f,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  rcases le_total u a with hu|hu
  · change _ ≤ weight w (segment Y x u a)/S w m a
    rw [segment_sum (a := a) (w := w) sub (fun j hj ju =>
      (g j ((min_le_right _ _).trans_lt hj) (ju.trans (le_max_left _ _))).1)]
    trans ∑ i ∈ Ico u a, (1-e)*model a Y.card (i+1) x.card β l
    · have t : exp (l*((u:ℝ)-a)) ≤ 1 := exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos lp (sub_nonpos.mpr (by exact_mod_cast hu)))
      rw [← mul_sum,model_sum hu,sub_self,mul_zero,exp_zero,max_eq_left (sub_nonneg.mpr t)]
    apply sum_le_sum
    intro i hi
    obtain ⟨z,v⟩ := mem_Ico.mp hi
    exact (g _ ((min_le_right _ _).trans_lt (Nat.lt_succ_of_le z))
      (Nat.le_trans v (le_max_left _ _))).2.1
  have t : 1 ≤ exp (l*((u:ℝ)-a)) := one_le_exp_iff.mpr
    (mul_nonneg lp (sub_nonneg.mpr (by exact_mod_cast hu)))
  rw [max_eq_right (sub_nonpos.mpr t),mul_zero,mul_zero]
  exact div_nonneg (sum_nonneg fun _ _ => by positivity) (Weighted.S_pos wp _ _).le
end CrossMany.Atom
