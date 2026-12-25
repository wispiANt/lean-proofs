module

public import Shen.Structure.Sampling.Law
public import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

namespace BrualdiShen.Sampling
open Finset Equiv
open scoped Classical

/-- Indicator. -/
def ind (p : Prop) : ℝ := if p then 1 else 0

@[simp] theorem ind_true {p : Prop} (h : p) : ind p = 1 := ite_eq_left h
@[simp] theorem ind_false {p : Prop} (h : ¬ p) : ind p = 0 := ite_eq_right h
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> norm_num
theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> norm_num
theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases h : p <;> by_cases k : q <;> simp [ind,h,k]
theorem ind_le {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases k : p
  · simp [k,h k]
  · rw [ind_false k]; exact ind_nonneg _

theorem ind_card {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    ∑ i ∈ s, ind (p i) = ((s.filter p).card : ℝ) := by
  rw [card_filter,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold ind
  by_cases h : p i <;> simp [h]

namespace Law
variable {α : Type*} [Fintype α]

theorem perm_left (g : Perm α) (f : Perm α → ℝ) :
    (unif (Perm α)).E (fun σ => f (g * σ)) = (unif (Perm α)).E f :=
  unif_equiv (Equiv.mulLeft g) f

theorem perm_one (b i : α) :
    (unif (Perm α)).E (fun σ => ind (σ b = i)) = 1 / (Fintype.card α : ℝ) := by
  let F := fun i => (unif (Perm α)).E (fun σ => ind (σ b = i))
  have eq (j) : F j = F i := by
    simp only [F]
    rw [← perm_left (swap i j)]
    congr 1
    funext σ
    congr 1
    rw [Perm.mul_apply,swap_apply_eq_iff,swap_apply_right]
  have tot : ∑ j, F j = 1 := by
    simp only [F]
    rw [← E_sum]
    simp only [ind,sum_ite_eq,mem_univ,↓reduceIte,E_const]
  have : Nonempty α := ⟨i⟩
  have hc : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sum_congr rfl fun j _ => eq j,sum_const,card_univ,nsmul_eq_mul] at tot
  exact eq_div_of_mul_eq hc (by rw [mul_comm]; exact tot)

theorem perm_two {b b' i i' : α} (hb : b ≠ b') (hi : i ≠ i') :
    (unif (Perm α)).E (fun σ => ind (σ b = i) * ind (σ b' = i')) =
      1 / ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1)) := by
  let F := fun j => (unif (Perm α)).E (fun σ => ind (σ b = i) * ind (σ b' = j))
  have eq (j) (hj : j ≠ i) : F j = F i' := by
    simp only [F]
    rw [← perm_left (swap i' j)]
    congr 1
    funext σ
    congr 2
    · rw [Perm.mul_apply,swap_apply_eq_iff,swap_apply_of_ne_of_ne hi hj.symm]
    · rw [Perm.mul_apply,swap_apply_eq_iff,swap_apply_right]
  have zero : F i = 0 := by
    simp only [F]
    rw [← (unif (Perm α)).E_const 0]
    congr 1
    funext σ
    by_cases h : σ b = i
    · have : σ b' ≠ i := fun h' => hb (σ.injective (h.trans h'.symm))
      simp [this]
    · simp [h]
  have tot : ∑ j, F j = 1 / (Fintype.card α : ℝ) := by
    simp only [F]
    rw [← E_sum,← perm_one b i]
    congr 1
    funext σ
    rw [← mul_sum]
    simp [ind]
  have hc : (1:ℝ) < Fintype.card α := by
    exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨b,b',hb⟩
  rw [← add_sum_erase _ _ (mem_univ i),zero,zero_add,
    sum_congr rfl fun j hj => eq j (ne_of_mem_erase hj),sum_const,card_erase_of_mem (mem_univ _),
    card_univ,nsmul_eq_mul,Nat.cast_sub (by exact_mod_cast hc.le),Nat.cast_one] at tot
  rw [eq_div_iff (by nlinarith)]
  change F i' * _ = 1
  have : ((Fintype.card α : ℝ) - 1) * F i' * Fintype.card α = 1 := by
    rw [tot]; field_simp
  linarith

theorem perm_two_le {b b' i i' : α} (hb : b ≠ b') (hi : i ≠ i') :
    1 / ((Fintype.card α : ℝ) * Fintype.card α) ≤
      (unif (Perm α)).E (fun σ => ind (σ b = i) * ind (σ b' = i')) := by
  rw [perm_two hb hi]
  have hc : (1:ℝ) < Fintype.card α := by
    exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨b,b',hb⟩
  apply one_div_le_one_div_of_le
  · nlinarith
  · nlinarith

end Law

/-- Rescaled restriction to a random set S. It preserves sums, is supported
on S, and averages to the identity. -/
def ker {α : Type*} [Fintype α] (S : Finset α) (i j : α) : ℝ :=
  ind (i ∈ S) * (1 / (S.card : ℝ) + (((Fintype.card α : ℝ) - 1) / ((S.card : ℝ) - 1)) *
    (ind (i = j) - ind (j ∈ S) / S.card))

section ker
variable {α : Type*} [Fintype α] (S : Finset α)

theorem sum_ind (S : Finset α) : ∑ j, ind (j ∈ S) = S.card := by
  rw [ind_card]
  congr 2
  ext j; simp

theorem ker_col (hs : 0 < S.card) (j : α) : ∑ i, ker S i j = 1 := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have h : ∀ i, ker S i j = ind (i ∈ S) * (1 / (S.card : ℝ)) +
      (((Fintype.card α : ℝ) - 1) / ((S.card : ℝ) - 1)) *
      (ind (i ∈ S) * ind (i = j) - ind (i ∈ S) * (ind (j ∈ S) / S.card)) := by
    intro i; unfold ker; ring
  have e : ∑ i, ind (i ∈ S) * ind (i = j) = ind (j ∈ S) := by
    rw [sum_eq_single j]
    · simp
    · intro i _ h; simp [h]
    · simp
  simp only [h,sum_add_distrib,← mul_sum,sum_sub_distrib,← sum_mul,e,sum_ind]
  field_simp
  simp

theorem ker_row (i : α) (hs : 0 < S.card) :
    ∑ j, ker S i j = ind (i ∈ S) * ((Fintype.card α : ℝ) / S.card) := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  unfold ker
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_sub_distrib]
  simp only [← sum_div]
  rw [sum_ind,sum_const,card_univ,nsmul_eq_mul]
  have e : ∑ j, ind (i = j) = 1 := by simp [ind]
  rw [e]
  field_simp
  simp

theorem ker_abs (hs : 2 ≤ S.card) (i : α) :
    ∑ j, |ker S i j| ≤ 5 * ((Fintype.card α : ℝ) / S.card) := by
  have h2 : (2:ℝ) ≤ S.card := by exact_mod_cast hs
  have hK : (S.card:ℝ) ≤ Fintype.card α := by exact_mod_cast card_le_univ S
  have hs0 : (0:ℝ) < S.card := by linarith
  set κ := ((Fintype.card α : ℝ) - 1) / ((S.card : ℝ) - 1) with hκ
  have h0 : 0 ≤ κ := div_nonneg (by linarith) (by linarith)
  have hk : κ ≤ 2 * ((Fintype.card α : ℝ) / S.card) := by
    rw [hκ,← mul_div_assoc,div_le_div_iff₀ (by linarith) hs0]
    nlinarith
  have step (j) : |ker S i j| ≤ 1 / (S.card:ℝ) + κ * (ind (i = j) + ind (j ∈ S) / S.card) := by
    unfold ker
    rw [abs_mul,abs_of_nonneg (ind_nonneg _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (ind_le_one _)).trans ?_
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / S.card),abs_mul,abs_of_nonneg h0]
    refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ h0) _
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (ind_nonneg _),abs_of_nonneg (div_nonneg (ind_nonneg _) hs0.le)]
  refine (sum_le_sum fun j _ => step j).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_add_distrib]
  simp only [← sum_div]
  rw [sum_ind,sum_const,card_univ,nsmul_eq_mul]
  have e : ∑ j, ind (i = j) = 1 := by simp [ind]
  rw [e,div_self hs0.ne',mul_one]
  linarith

/-- The image of a fixed set under a random permutation. -/
def shift (S : Finset α) (σ : Perm α) : Finset α := S.map σ.toEmbedding

omit [Fintype α] in
@[simp] theorem shift_card (σ : Perm α) : (shift S σ).card = S.card := card_map _

omit [Fintype α] in
theorem ind_shift (σ : Perm α) (i : α) : ind (i ∈ shift S σ) = ∑ b ∈ S, ind (σ b = i) := by
  by_cases h : i ∈ shift S σ
  · obtain ⟨b,hb,rfl⟩ := mem_map.mp h
    rw [ind_true h,sum_eq_single b]
    · exact (ind_true rfl).symm
    · intro a _ ha
      exact ind_false fun e => ha (σ.injective e)
    · exact fun h => absurd hb h
  · rw [ind_false h,sum_eq_zero]
    intro b hb
    exact ind_false fun e => h (mem_map.mpr ⟨b,hb,e⟩)

theorem ker_mean (hs : 2 ≤ S.card) (i j : α) :
    (Law.unif (Perm α)).E (fun σ => ker (shift S σ) i j) = ind (i = j) := by
  have h2 : (2:ℝ) ≤ S.card := by exact_mod_cast hs
  have hK : (S.card:ℝ) ≤ Fintype.card α := by exact_mod_cast card_le_univ S
  have hs0 : (S.card:ℝ) ≠ 0 := by linarith
  have hs1 : (S.card:ℝ) - 1 ≠ 0 := by linarith
  have hK0 : (Fintype.card α:ℝ) ≠ 0 := by linarith
  have hK1 : (Fintype.card α:ℝ) - 1 ≠ 0 := by linarith
  have e1 : (Law.unif (Perm α)).E (fun σ => ind (i ∈ shift S σ)) =
      S.card / (Fintype.card α : ℝ) := by
    simp only [ind_shift,Law.E_sum,Law.perm_one,sum_const,nsmul_eq_mul,mul_one_div]
  have e2 : (Law.unif (Perm α)).E (fun σ => ind (i ∈ shift S σ) * ind (j ∈ shift S σ)) =
      if i = j then S.card / (Fintype.card α : ℝ) else
        S.card * (S.card - 1) / ((Fintype.card α : ℝ) * (Fintype.card α - 1)) := by
    split
    · rename_i h
      subst h
      rw [← e1]
      congr 1
      funext σ
      by_cases h : i ∈ shift S σ <;> simp [h]
    · rename_i h
      simp only [ind_shift,sum_mul_sum,Law.E_sum]
      have inner (b) (hb : b ∈ S) : ∑ b' ∈ S, (Law.unif (Perm α)).E
          (fun σ => ind (σ b = i) * ind (σ b' = j)) =
          (S.card - 1) * (1 / ((Fintype.card α : ℝ) * (Fintype.card α - 1))) := by
        rw [← add_sum_erase _ _ hb]
        have z : (Law.unif (Perm α)).E (fun σ => ind (σ b = i) * ind (σ b = j)) = 0 := by
          rw [← (Law.unif (Perm α)).E_const 0]
          congr 1
          funext σ
          by_cases k : σ b = i
          · rw [k,ind_false h,mul_zero]
          · rw [ind_false k,zero_mul]
        rw [z,zero_add,sum_congr rfl fun b' hb' => Law.perm_two (ne_of_mem_erase hb').symm h,
          sum_const,card_erase_of_mem hb,nsmul_eq_mul,Nat.cast_sub (by omega),Nat.cast_one]
      rw [sum_congr rfl inner,sum_const,nsmul_eq_mul]
      ring
  have form (σ : Perm α) : ker (shift S σ) i j =
      (1 / (S.card:ℝ) + ((Fintype.card α : ℝ) - 1) / (S.card - 1) * ind (i = j)) *
        ind (i ∈ shift S σ) -
      (((Fintype.card α : ℝ) - 1) / (S.card - 1) / S.card) *
        (ind (i ∈ shift S σ) * ind (j ∈ shift S σ)) := by
    unfold ker
    rw [shift_card]
    ring
  simp only [form]
  rw [Law.E_sub,Law.E_mul,Law.E_mul,e1,e2]
  by_cases h : i = j
  · simp only [h,↓reduceIte,ind_true]
    field_simp
    ring
  · simp only [h,↓reduceIte,ind_false,not_false_eq_true]
    field_simp
    ring

end ker

/-- Birkhoff between two different index types. -/
theorem birkhoff {P N : Type*} [Fintype P] [Fintype N] [DecidableEq P] [DecidableEq N] (M : P → N → ℝ)
    (h0 : ∀ i j, 0 ≤ M i j) (hr : ∀ i, ∑ j, M i j = 1) (hc : ∀ j, ∑ i, M i j = 1) :
    ∃ ν : Law (P ≃ N), ∀ i j, ν.E (fun e => ind (e i = j)) = M i j := by
  have card : Fintype.card P = Fintype.card N := by
    have h : ∑ i, ∑ j, M i j = ∑ j, ∑ i, M i j := sum_comm
    simp only [hr,hc,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
    exact_mod_cast h
  let u := Fintype.equivOfCardEq card
  obtain ⟨w,w0,w1,hw⟩ := exists_eq_sum_perm_of_mem_doublyStochastic
    (M := Matrix.of fun i j : P => M i (u j)) (by
      rw [mem_doublyStochastic_iff_sum]
      refine ⟨fun i j => h0 _ _,fun i => ?_,fun j => hc _⟩
      simp only [Matrix.of_apply]
      rw [u.sum_comp (fun j => M i j),hr])
  let t : (P ≃ N) ≃ Perm P := Equiv.equivCongr (Equiv.refl P) u.symm
  have ts (e i) : u (t e i) = e i := by simp [t]
  refine ⟨⟨fun e => w (t e),fun e => w0 _,by rw [t.sum_comp]; exact w1⟩,fun i j => ?_⟩
  have h := congrFun (congrFun hw i) (u.symm j)
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.of_apply,u.apply_symm_apply,smul_eq_mul] at h
  rw [← h]
  refine Eq.trans ?_ (t.sum_comp (fun σ => w σ * (σ.permMatrix ℝ : Matrix P P ℝ) i (u.symm j)))
  apply sum_congr rfl
  intro e _
  dsimp only
  congr 1
  simp only [Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,Option.mem_some_iff,ind]
  congr 1
  rw [eq_iff_iff,Equiv.eq_symm_apply,ts]

end BrualdiShen.Sampling
