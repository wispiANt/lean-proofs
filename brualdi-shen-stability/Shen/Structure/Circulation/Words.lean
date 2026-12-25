module

public import Shen.Structure.Interface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace BrualdiShen.Crossing
open Finset
open scoped Classical
variable {s d : ℕ}

theorem Near.symm {U V : Word s d} (h : Near U V) : Near V U := by
  obtain ⟨t,ht⟩ := h
  exact ⟨t,fun u hu => (ht u hu).symm⟩

theorem near_comm {U V : Word s d} : Near U V ↔ Near V U := ⟨Near.symm,Near.symm⟩

theorem near_self (hs : 0 < s) (U : Word s d) : Near U U := ⟨⟨0,hs⟩,fun _ _ => rfl⟩

theorem near_update (U : Word s d) (t : Fin s) (v : Fin d) : Near U (Function.update U t v) :=
  ⟨t,fun _ hu => (Function.update_of_ne hu _ _).symm⟩

/-- The proper one-letter changes of U. -/
def moves (U : Word s d) : Finset (Fin s × Fin d) := univ.filter fun p => p.2 ≠ U p.1

def change (U : Word s d) (p : Fin s × Fin d) : Word s d := Function.update U p.1 p.2

theorem change_inj (U : Word s d) : Set.InjOn (change U) (moves U : Set (Fin s × Fin d)) := by
  rintro ⟨t,v⟩ hp ⟨t',v'⟩ hq h
  have hp : v ≠ U t := (mem_filter.mp hp).2
  have hq : v' ≠ U t' := (mem_filter.mp hq).2
  have e : t = t' := by
    by_contra hn
    have := congrFun h t
    simp only [change,Function.update_self,Function.update_of_ne hn] at this
    exact hp this
  subst e
  have := congrFun h t
  simp only [change,Function.update_self] at this
  rw [this]

theorem near_eq (hs : 0 < s) (U : Word s d) :
    (univ.filter fun V => Near U V) = insert U ((moves U).image (change U)) := by
  ext V
  simp only [mem_filter,mem_univ,true_and,mem_insert,mem_image]
  constructor
  · rintro ⟨t,ht⟩
    by_cases h : V t = U t
    · left
      funext u
      by_cases e : u = t
      · rw [e,h]
      · exact (ht u e).symm
    · refine .inr ⟨(t,V t),mem_filter.mpr ⟨mem_univ _,h⟩,?_⟩
      funext u
      by_cases e : u = t
      · subst e; simp [change]
      · simp [change,e,ht u e]
  · rintro (rfl|⟨p,_,rfl⟩)
    · exact near_self hs _
    · exact near_update _ _ _

theorem not_mem_moves (U : Word s d) : U ∉ (moves U).image (change U) := by
  intro h
  obtain ⟨p,hp,h⟩ := mem_image.mp h
  have := congrFun h p.1
  simp only [change,Function.update_self] at this
  exact (mem_filter.mp hp).2 this

theorem near_card (hs : 0 < s) (U : Word s d) :
    (univ.filter fun V => Near U V).card = 1 + s * (d-1) := by
  rw [near_eq hs,card_insert_of_notMem (not_mem_moves U),card_image_of_injOn (change_inj U)]
  have : (moves U).card = s * (d-1) := by
    have h (t : Fin s) : (univ.filter fun v : Fin d => v ≠ U t).card = d-1 := by
      rw [filter_ne',card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    rw [moves,card_filter,Fintype.sum_prod_type]
    simp only [← card_filter]
    simp only [h,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  omega

/-- Total variation of h over all one-letter changes. -/
def variation (h : Word s d → ℝ) : ℝ :=
  ∑ U, ∑ t, ∑ v, |h U - h (Function.update U t v)|

theorem variation_le (hs : 0 < s) (h : Word s d → ℝ) :
    variation h ≤ ∑ U, ∑ V ∈ univ.filter (fun V => Near U V), |h U - h V| := by
  refine sum_le_sum fun U _ => ?_
  rw [near_eq hs,sum_insert (not_mem_moves U),sub_self,abs_zero,zero_add,
    sum_image (change_inj U),← Fintype.sum_prod_type (f := fun p : Fin s × Fin d =>
      |h U - h (Function.update U p.1 p.2)|)]
  refine le_of_eq (sum_subset (subset_univ _) fun p _ hp => ?_).symm
  have : p.2 = U p.1 := by simpa [moves] using hp
  rw [this,Function.update_eq_self,sub_self,abs_zero]

/-- L¹ Poincaré inequality on words, by averaging one letter at a time. -/
theorem poincare (hd : 0 < d) : ∀ {s : ℕ} (h : Word s d → ℝ),
    ∃ H : ℝ, ∑ U, |h U - H| ≤ variation h := by
  intro s
  induction s with
  | zero =>
    intro h
    refine ⟨h Fin.elim0,le_of_eq ?_⟩
    have (U : Word 0 d) : U = Fin.elim0 := Subsingleton.elim _ _
    simp [variation,this]
  | succ s ih =>
    intro h
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    let e : Fin d × Word s d ≃ Word (s+1) d := Fin.consEquiv (fun _ => Fin d)
    let m : Word s d → ℝ := fun U => (∑ a, h (Fin.cons a U)) / d
    obtain ⟨H,hH⟩ := ih m
    refine ⟨H,?_⟩
    have split (F : Word (s+1) d → ℝ) : ∑ U, F U = ∑ U : Word s d, ∑ a, F (Fin.cons a U) := by
      rw [← Equiv.sum_comp e,Fintype.sum_prod_type,sum_comm]
      rfl
    have near (U : Word s d) (a : Fin d) :
        |h (Fin.cons a U) - m U| ≤ ∑ v, |h (Fin.cons a U) - h (Fin.cons v U)| := by
      have : h (Fin.cons a U) - m U = (∑ v, (h (Fin.cons a U) - h (Fin.cons v U))) / d := by
        simp only [m,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        field_simp
      rw [this,abs_div,abs_of_pos hd']
      exact (div_le_self (abs_nonneg _) hd1).trans (abs_sum_le_sum_abs _ _)
    have far : (d:ℝ) * variation m ≤
        ∑ U : Word s d, ∑ a, ∑ t, ∑ v, |h (Fin.cons a U) - h (Fin.cons a (Function.update U t v))| := by
      unfold variation
      rw [mul_sum]
      refine sum_le_sum fun U _ => ?_
      rw [mul_sum,sum_comm]
      refine sum_le_sum fun t _ => ?_
      rw [mul_sum,sum_comm]
      refine sum_le_sum fun v _ => ?_
      have : m U - m (Function.update U t v) =
          (∑ a, (h (Fin.cons a U) - h (Fin.cons a (Function.update U t v)))) / d := by
        simp only [m,sum_sub_distrib,sub_div]
      rw [this,abs_div,abs_of_pos hd',mul_div_cancel₀ _ hd'.ne']
      exact abs_sum_le_sum_abs _ _
    have vs : variation h = (∑ U : Word s d, ∑ a, ∑ v, |h (Fin.cons a U) - h (Fin.cons v U)|) +
        ∑ U : Word s d, ∑ a, ∑ t, ∑ v,
          |h (Fin.cons a U) - h (Fin.cons a (Function.update U t v))| := by
      unfold variation
      rw [split]
      simp only [Fin.sum_univ_succ,Fin.update_cons_zero,← Fin.cons_update,sum_add_distrib]
    rw [split,vs]
    calc
      _ ≤ ∑ U : Word s d, ∑ a, (|h (Fin.cons a U) - m U| + |m U - H|) :=
        sum_le_sum fun U _ => sum_le_sum fun a _ => abs_sub_le _ _ _
      _ = (∑ U : Word s d, ∑ a, |h (Fin.cons a U) - m U|) + d * ∑ U, |m U - H| := by
        simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_sum]
      _ ≤ _ := add_le_add (sum_le_sum fun U _ => sum_le_sum fun a _ => near U a)
        ((mul_le_mul_of_nonneg_left hH hd'.le).trans far)

/-- Greedy choice of one representative per population, with all pairwise
costs controlled at the quadratic averaging scale. -/
theorem choose_reps {R T : Type*} (U : Finset R) (J : Finset T) (S : T → Finset R)
    (f : R → ℝ) (q : R → R → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hf : ∀ l, 0 ≤ f l)
    (hq : ∀ l m, 0 ≤ q l m) (hsym : ∀ l m, q l m = q m l) (hz : ∀ l, q l l = 0)
    (hS : ∀ t ∈ J, S t ⊆ U ∧ ρ ≤ (S t).card) :
    let a := fun l => f l + (∑ m ∈ U, q l m) / ρ
    ∃ Z ⊆ U, (∀ t ∈ J, ∃ l ∈ Z, l ∈ S t) ∧
      ∑ l ∈ Z, a l ≤ (2^J.card - 1) * ((∑ l ∈ U, a l) / ρ) ∧
      ∀ l ∈ Z, ∀ m ∈ Z, q l m ≤ 2^J.card * ((∑ l ∈ U, a l) / ρ) := by
  intro a
  have ha (l) : 0 ≤ a l := add_nonneg (hf l) (div_nonneg (sum_nonneg fun m _ => hq l m) hρ.le)
  set W := (∑ l ∈ U, a l) / ρ with hW
  have nW : 0 ≤ W := div_nonneg (sum_nonneg fun l _ => ha l) hρ.le
  induction J using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,by simp,by simp,by simp⟩
  | insert t J ht ih =>
    obtain ⟨Z,hZ,h1,h2,h3⟩ := ih fun t h => hS t (mem_insert_of_mem h)
    obtain ⟨hU,hc⟩ := hS t (mem_insert_self _ _)
    have hne : (S t).Nonempty := by
      rw [← card_pos]
      have := hρ.trans_le hc
      exact_mod_cast this
    let b := fun l => a l + ∑ m ∈ Z, q l m
    have hb (l) : 0 ≤ b l := add_nonneg (ha l) (sum_nonneg fun m _ => hq l m)
    obtain ⟨l,hl,hmin⟩ := exists_min_image (S t) b hne
    have total : ∑ m ∈ U, b m ≤ ρ * W + ρ * ∑ m ∈ Z, a m := by
      simp only [b,sum_add_distrib]
      refine add_le_add (by rw [hW,mul_div_cancel₀ _ hρ.ne']) ?_
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun m _ => ?_
      simp only [a,mul_add,mul_div_cancel₀ _ hρ.ne']
      simp only [hsym _ m]
      linarith [mul_nonneg hρ.le (hf m)]
    have bl : b l ≤ 2^J.card * W := by
      have h4 : ρ * b l ≤ ∑ m ∈ U, b m := calc
        ρ * b l ≤ (S t).card * b l := mul_le_mul_of_nonneg_right hc (hb l)
        _ = ∑ _m ∈ S t, b l := by simp
        _ ≤ ∑ m ∈ S t, b m := sum_le_sum hmin
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hU fun m _ _ => hb m
      have h5 : ρ * b l ≤ ρ * (W + ∑ m ∈ Z, a m) := by linarith
      have h6 := le_of_mul_le_mul_left h5 hρ
      linarith
    have pw : (2:ℝ)^(insert t J).card = 2 * 2^J.card := by
      rw [card_insert_of_notMem ht,pow_succ]; ring
    have p1 : (1:ℝ) ≤ 2^J.card := one_le_pow₀ (by norm_num)
    have al : a l ≤ 2^J.card * W := (le_add_of_nonneg_right
      (sum_nonneg fun m _ => hq l m)).trans bl
    have ql (m) (hm : m ∈ Z) : q l m ≤ 2^J.card * W :=
      ((single_le_sum (f := fun m => q l m) (fun m _ => hq l m) hm).trans
        (le_add_of_nonneg_left (ha l))).trans bl
    have up : 2^J.card * W ≤ 2^(insert t J).card * W := by
      rw [pw]
      exact mul_le_mul_of_nonneg_right (by linarith) nW
    refine ⟨insert l Z,insert_subset (hU hl) hZ,?_,?_,?_⟩
    · intro t' ht'
      rcases mem_insert.mp ht' with rfl|ht'
      · exact ⟨l,mem_insert_self _ _,hl⟩
      · obtain ⟨m,hm,h⟩ := h1 t' ht'
        exact ⟨m,mem_insert_of_mem hm,h⟩
    · rw [pw]
      by_cases hlZ : l ∈ Z
      · rw [insert_eq_of_mem hlZ]
        refine h2.trans (mul_le_mul_of_nonneg_right (by linarith) nW)
      · rw [sum_insert hlZ]
        linarith
    · have nn : 0 ≤ 2^(insert t J).card * W := mul_nonneg (by positivity) nW
      intro p hp m hm
      rcases mem_insert.mp hp with e|hp' <;> rcases mem_insert.mp hm with e'|hm'
      · rw [e,e',hz]; exact nn
      · rw [e]; exact (ql m hm').trans up
      · rw [e',hsym]; exact (ql p hp').trans up
      · exact (h3 p hp' m hm').trans up

end BrualdiShen.Crossing
