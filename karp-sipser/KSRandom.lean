module

public import KSAttachment

@[expose] public section
open Finset KSAttachment
namespace KSRandom
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def avg (p : ℝ) (f : Finset V → ℝ) : ℝ := ∑ s, weight p s * f s

open scoped Classical in
def ind (P : Prop) : ℝ := if P then 1 else 0

theorem ind_yes {P : Prop} (h : P) : ind P = 1 := by simp [ind,h]
theorem ind_no {P : Prop} (h : ¬P) : ind P = 0 := by simp [ind,h]
theorem ind_bounds (P : Prop) : 0 ≤ ind P ∧ ind P ≤ 1 := by
  by_cases h : P <;> simp [h,ind]

variable (p : ℝ)
theorem avg_ind (P : Finset V → Prop) : avg p (fun s => ind (P s)) = mass p P := by
  classical
  simp [avg, mass, ind, mul_ite]

theorem avg_cyl (S T : Finset V) (h : Disjoint S T) :
    avg p (fun s => ind (cylinder S T s)) = p^S.card * (1-p)^T.card := by
  rw [avg_ind, cyl S T h]

@[simp] theorem avg_const (x : ℝ) : avg p (fun _ : Finset V => x) = x := by
  have h := avg_cyl p (∅ : Finset V) ∅ (by simp)
  simp [avg, cylinder, ind] at h
  rw [avg, ← sum_mul, h, one_mul]

theorem avg_add (f g : Finset V → ℝ) :
    avg p (fun s => f s + g s) = avg p f + avg p g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sub (f g : Finset V → ℝ) :
    avg p (fun s => f s - g s) = avg p f - avg p g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_mul (x : ℝ) (f : Finset V → ℝ) :
    avg p (fun s => x * f s) = x * avg p f := by
  simp only [avg,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_mul_right (f : Finset V → ℝ) (x : ℝ) :
    avg p (fun s => f s * x) = avg p f * x := by simp [avg,sum_mul,mul_assoc]

theorem avg_sum {I : Type} (U : Finset I) (f : I → Finset V → ℝ) :
    avg p (fun s => ∑ i ∈ U, f i s) = ∑ i ∈ U, avg p (f i) := by
  simp only [avg,mul_sum]
  exact sum_comm

theorem avg_congr {f g : Finset V → ℝ} (h : ∀ s, f s = g s) :
    avg p f = avg p g := congrArg (avg p) (funext h)

variable {p}
theorem avg_mono (hp : 0 ≤ p) (hq : p ≤ 1) {f g : Finset V → ℝ} (h : ∀ s, f s ≤ g s) :
    avg p f ≤ avg p g := by
  have := sub_nonneg.mpr hq
  exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (by unfold weight; positivity)

theorem abs_avg (hp : 0 ≤ p) (hq : p ≤ 1) (f : Finset V → ℝ) :
    |avg p f| ≤ avg p (fun s => |f s|) := by
  have := sub_nonneg.mpr hq
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  rw [abs_mul,abs_of_nonneg (show 0 ≤ weight p s by unfold weight; positivity)]

theorem avg_sq (hp : 0 ≤ p) (hq : p ≤ 1) (f : Finset V → ℝ) :
    (avg p f)^2 ≤ avg p (fun s => (f s)^2) := by
  have h := avg_mono (V := V) hp hq (f := fun _ => 0)
    (g := fun s => (f s)^2 - 2 * avg p f * f s + (avg p f)^2)
    (fun s => by nlinarith [sq_nonneg (f s - avg p f)])
  rw [avg_const,avg_add,avg_sub,avg_mul,avg_const] at h
  linarith

def mix (T s t : Finset V) := (s \ T) ∪ (t ∩ T)

omit [Fintype V] in
@[simp] theorem mem_mix {x : V} {T s t : Finset V} :
    x ∈ mix T s t ↔ if x ∈ T then x ∈ t else x ∈ s := by
  by_cases h : x ∈ T <;> simp [mix,h]

def swapMask (T : Finset V) (z : Finset V × Finset V) :=
  (mix T z.1 z.2, mix T z.2 z.1)

omit [Fintype V] in
theorem swap_inv (T : Finset V) : Function.Involutive (swapMask T) := by
  rintro ⟨s,t⟩
  ext x <;> by_cases h : x ∈ T <;> simp [swapMask,h]

theorem weight_prod (p : ℝ) (s : Finset V) :
    weight p s = ∏ i, if i ∈ s then p else 1-p := by
  rw [prod_ite]
  have ht : univ.filter (fun i => i ∉ s) = univ \ s := by ext; simp
  simp [weight,ht]

theorem swap_weight (p : ℝ) (T s t : Finset V) :
    weight p (mix T s t) * weight p (mix T t s) = weight p s * weight p t := by
  simp only [weight_prod, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : i ∈ T <;> simp [h,mul_comm]

theorem resample (p : ℝ) (T : Finset V) (f : Finset V → ℝ) :
    avg p (fun s => avg p (fun t => f (mix T s t))) = avg p f := by
  let e := (swap_inv T).toPerm
  let g := fun z : Finset V × Finset V => weight p z.1 * (weight p z.2 * f z.1)
  have h := Equiv.sum_comp e g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  calc
    _ = ∑ s, ∑ t, g (e (s,t)) := by
      simp only [avg,mul_sum]
      apply sum_congr rfl
      intro s _
      apply sum_congr rfl
      intro t _
      change weight p s * (weight p t * f (mix T s t)) =
        weight p (mix T s t) * (weight p (mix T t s) * f (mix T s t))
      rw [← mul_assoc, ← mul_assoc, swap_weight]
    _ = _ := by
      rw [h]
      change (∑ s, ∑ t : Finset V, weight p s * (weight p t * f s)) = _
      simp only [← mul_sum]
      change avg p (fun s => avg p (fun _ : Finset V => f s)) = _
      simp

theorem avg_zero (p : ℝ) (T : Finset V) :
    avg p (fun s => ind (Disjoint T s)) = (1-p)^T.card := by
  simpa [cylinder] using avg_cyl p ∅ T (by simp)


omit [Fintype V] in
theorem exactly_one (T s : Finset V) :
    (∑ i ∈ T, ind (cylinder {i} (T.erase i) s)) = ind ((T ∩ s).card = 1) := by
  classical
  have iff1 (i : V) (hi : i ∈ T) :
      cylinder {i} (T.erase i) s ↔ T ∩ s = {i} := by
    simp only [cylinder,singleton_subset_iff,disjoint_left]
    constructor
    · rintro ⟨h,hh⟩
      ext j
      simp only [mem_inter,mem_singleton]
      exact ⟨fun ⟨a,b⟩ => by_contra fun ne => hh (mem_erase.mpr ⟨ne,a⟩) b,
        fun e => e.symm ▸ ⟨hi,h⟩⟩
    · intro he
      have H (j : V) : j ∈ T ∧ j ∈ s ↔ j = i := by
        rw [← mem_inter,he,mem_singleton]
      exact ⟨((H i).mpr rfl).2, fun j hj h => (mem_erase.mp hj).1
        ((H j).mp ⟨(mem_erase.mp hj).2,h⟩)⟩
  by_cases hc : (T ∩ s).card = 1
  · obtain ⟨j,hj⟩ := card_eq_one.mp hc
    have jt := (mem_inter.mp (show j ∈ T ∩ s by rw [hj]; simp)).1
    rw [sum_eq_single_of_mem j jt, ind_yes hc, ind_yes ((iff1 j jt).mpr hj)]
    intro i hi ne
    exact ind_no fun he => ne (singleton_injective (((iff1 i hi).mp he).symm.trans hj))
  · rw [ind_no hc]
    exact sum_eq_zero fun i hi => ind_no fun h => hc (card_eq_one.mpr ⟨i,(iff1 i hi).mp h⟩)

theorem avg_one (p : ℝ) (T : Finset V) :
    avg p (fun s => ind ((T ∩ s).card = 1)) = T.card * p * (1-p)^(T.card-1) := by
  simp_rw [← exactly_one]
  rw [avg_sum]
  calc
    _ = ∑ _i ∈ T, p * (1-p)^(T.card-1) := by
      apply sum_congr rfl
      intro i hi
      rw [avg_cyl p _ _ (by simp), card_singleton, pow_one, card_erase_of_mem hi]
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_assoc]

theorem avg_two (p : ℝ) (T : Finset V) :
    avg p (fun s => ind (2 ≤ (T ∩ s).card)) =
    1 - (1-p)^T.card - T.card * p * (1-p)^(T.card-1) := by
  have hh (s : Finset V) : ind (2 ≤ (T ∩ s).card) =
      1 - ind (Disjoint T s) - ind ((T ∩ s).card = 1) := by
    have eq : Disjoint T s ↔ (T ∩ s).card = 0 := by
      rw [card_eq_zero,disjoint_iff_inter_eq_empty]
    rw [eq]
    unfold ind
    split_ifs <;> first | omega | norm_num
  simp_rw [hh]
  rw [avg_sub,avg_sub,avg_const,avg_zero,avg_one]

#print axioms resample
#print axioms avg_two
end
end KSRandom
