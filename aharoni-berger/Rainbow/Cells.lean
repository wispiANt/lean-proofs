module
public import Rainbow.Stage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Rainbow
open Classical Finset Real
variable {I X Y : Type} {E : Board I X Y} {R S : Finset I}
  {P M : Finset X} {D Z : Finset Y} {f : ℕ}

noncomputable def weight (E : Board I X Y) (R : Finset I) (P : Finset X) (y : Y) :=
  (R.filter (Hit E P {y})).card

theorem weight_eq (E : Board I X Y) (R : Finset I) (P : Finset X) (y : Y) :
    weight E R P y = freq R (outside E P) y := by
  unfold weight freq
  congr 1
  ext i
  simp [hit_iff,Finset.Nonempty]

theorem cell_bound {μ : ℝ} (hb : Bounded E R μ) (ss : S ⊆ R) (sm : M ⊆ P)
    (hm : M.card+f = P.card) (y : Y) :
    (weight (trim E D) S M y : ℝ) ≤ weight E R P y + f*μ := by
  let B := fun x => R.filter fun i => (x,y) ∈ E i
  have sub : S.filter (Hit (trim E D) M {y}) ⊆
      R.filter (Hit E P {y}) ∪ (P \ M).biUnion B := by
    intro i hi
    obtain ⟨his,b,he,hx,hy⟩ := mem_filter.mp hi
    have hi' := ss his
    have be := (mem_filter.mp he).1
    by_cases h : b.1 ∈ P
    · apply mem_union_right
      refine mem_biUnion.mpr ⟨b.1,mem_sdiff.mpr ⟨h,hx⟩,mem_filter.mpr ⟨hi',?_⟩⟩
      rw [← mem_singleton.mp hy]
      exact be
    · exact mem_union_left _ (mem_filter.mpr ⟨hi',b,be,h,hy⟩)
  have h := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le (s:=P \ M) (t:=B)) _))
  have c : (P \ M).card = f := by rw [card_sdiff_of_subset sm];omega
  have ht : (∑ x ∈ P \ M, ((B x).card:ℝ)) ≤ f*μ := by
    apply (sum_le_sum (g:=fun _ => μ) (fun x _ => hb (x,y))).trans
    rw [sum_const,nsmul_eq_mul,c]
  unfold weight
  exact le_trans (Nat.cast_le.mpr h) (by rw [Nat.cast_add,Nat.cast_sum]; exact add_le_add le_rfl ht)

theorem total_weight [Fintype Y] (E : Board I X Y) (R : Finset I) (P : Finset X)
    {d : ℕ} (hr : Rows E R (P.card+d)) :
    R.card*d ≤ ∑ y, weight E R P y := by
  simp_rw [weight_eq]
  rw [freq_sum,← sum_const_nat (s:=R) (m:=d) (f:=fun _ => d) (by simp)]
  apply sum_le_sum
  intro i hi
  rw [univ_inter]
  exact outside_size hr i hi

theorem weight_trim (E : Board I X Y) (R : Finset I) (P : Finset X) (Z : Finset Y) (y : Y) :
    weight (trim E Z) R P y = if y ∈ Z then 0 else weight E R P y := by
  unfold weight
  by_cases hy : y ∈ Z
  · rw [ite_eq_left hy,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨_,b,hb,_,eq⟩ := mem_filter.mp hi
    exact (mem_filter.mp hb).2 ((mem_singleton.mp eq).symm ▸ hy)
  · rw [ite_eq_right hy]
    congr 1
    ext i
    simp only [mem_filter]
    apply and_congr_right
    intro _
    exact ⟨fun ⟨b,hb,hx,h⟩ => ⟨b,(mem_filter.mp hb).1,hx,h⟩,
      fun ⟨b,hb,hx,h⟩ => ⟨b,mem_filter.mpr ⟨hb,by rw [mem_singleton.mp h];exact hy⟩,hx,h⟩⟩

theorem block_mass [Fintype Y] {μ : ℝ} {d L : ℕ} (hu : 1 ≤ μ) (hb : Bounded E R μ)
    (light : ∀ y, 16*(weight E R P y : ℝ) ≤ P.card)
    (ss : S ⊆ R) (sm : M ⊆ P) (hz : Z.card ≤ f) (hm : M.card+f = P.card)
    (cs : S.card = M.card+1) (hl : 2*L ≤ d)
    (rows : Rows (trim E D) R (P.card+(d-L))) (small : 16*μ*f ≤ (P.card:ℝ)) :
    (P.card:ℝ)*(d+(f:ℝ))/3 ≤
      ∑ y ∈ univ \ D, (weight (trim (trim E D) Z) S M y : ℝ) := by
  let w := weight (trim E D) S M
  have upper : (∑ y ∈ Z, (w y:ℝ)) ≤ f*((P.card:ℝ)/8) := by
    apply (sum_le_sum (g:=fun _ => (P.card:ℝ)/8) (fun y _ => show (w y:ℝ) ≤ _ by
      unfold w
      linarith [cell_bound (D:=D) hb ss sm hm y,light y])).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hz) (by positivity)
  have r : Rows (trim E D) S (M.card+(f+(d-L))) := by
    rw [← Nat.add_assoc,hm]
    exact fun i hi => rows i (ss hi)
  have low : (S.card:ℝ)*(f+((d-L:ℕ):ℝ)) ≤ ∑ y, (w y:ℝ) := by
    exact_mod_cast total_weight (trim E D) S M r
  have split : (∑ y, (w y:ℝ)) =
      (∑ y ∈ univ \ D, (weight (trim (trim E D) Z) S M y:ℝ)) + ∑ y ∈ Z, (w y:ℝ) := by
    rw [← sum_sdiff (subset_univ Z)]
    congr 1
    rw [← sum_filter_of_ne (s:=univ \ D) (p:=fun y => y ∉ Z)
      (by intro y _ h;by_contra h';simp [weight_trim,h'] at h)]
    have eq : (univ \ D).filter (fun y => y ∉ Z) = (univ \ Z) \ D := by ext; simp [and_comm]
    rw [eq]
    symm
    apply sum_subset_zero_on_sdiff sdiff_subset
    · intro y hy
      have hy' : y ∈ D := by
        by_contra h
        exact (mem_sdiff.mp hy).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,h⟩)
      simp [w,weight_trim,hy']
    · intro y hy
      rw [weight_trim,ite_eq_right (mem_sdiff.mp (mem_sdiff.mp hy).1).2]
  rw [split,Nat.cast_sub (by omega : L ≤ d)] at low
  have hl' : 2*(L:ℝ) ≤ d := by exact_mod_cast hl
  have sf : (S.card:ℝ)+f = P.card+1 := by exact_mod_cast (show S.card+f = P.card+1 by omega)
  have fs : 16*(f:ℝ) ≤ P.card := by nlinarith [Nat.cast_nonneg (α:=ℝ) f]
  have g : 15*(P.card:ℝ) ≤ 16*S.card := by linarith
  have b := mul_le_mul g (show (d:ℝ)/2+f ≤ f+(d-L:ℝ) by linarith) (by positivity) (by positivity)
  linarith [show 0 ≤ (P.card:ℝ)*d by positivity,show 0 ≤ (P.card:ℝ)*f by positivity]

end Rainbow
