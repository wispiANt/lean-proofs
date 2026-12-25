module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace BrualdiShen.Circulation
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

def Anti (F : V → V → ℤ) : Prop := ∀ i j, F j i = -F i j

def div (F : V → V → ℤ) (i : V) : ℤ := ∑ j, F i j

structure Flow (F : V → V → ℤ) : Prop where
  anti : Anti F
  zero : ∀ i, div F i = 0

/-- Strict error below one unit after scaling is equivalent to the
closed interval between floor and ceiling. -/
structure Approx (m : ℤ) (F f : V → V → ℤ) : Prop where
  anti : Anti f
  small : ∀ i j, -m < F i j - m * f i j ∧ F i j - m * f i j < m

variable {m : ℤ} {F f : V → V → ℤ}

omit [Fintype V] [DecidableEq V] in
theorem sum_anti (ha : Anti f) (s : Finset V) : ∑ i ∈ s, ∑ j ∈ s, f i j = 0 := by
  have h : ∑ i ∈ s, ∑ j ∈ s, f i j = -(∑ i ∈ s, ∑ j ∈ s, f i j) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => ha i j
  omega

theorem outgoing (ha : Anti f) (s : Finset V) (hp : (∑ i ∈ s, div f i) < 0) :
    ∃ i ∈ s, ∃ j ∉ s, f i j < 0 := by
  by_contra! h
  have he : (∑ i ∈ s, ∑ j ∈ s, f i j) ≤ ∑ i ∈ s, div f i := by
    apply sum_le_sum
    intro i hi
    exact sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun j _ hj => h i hi j hj)
  rw [sum_anti ha] at he
  omega

def pulse (a i : V) : ℤ := if i = a then 1 else 0

def step (f : V → V → ℤ) (a b i j : V) : ℤ :=
  f i j - (if i = a ∧ j = b then 1 else 0) + (if i = b ∧ j = a then 1 else 0)

theorem div_step (f : V → V → ℤ) (a b i : V) :
    div (step f a b) i = div f i - pulse a i + pulse b i := by
  simp only [div,step,sum_add_distrib,sum_sub_distrib]
  by_cases ha : i = a <;> by_cases hb : i = b <;> simp_all [pulse]

theorem step_ok (h : Flow F) (hf : Approx m F f) (a b : V) (hab : a ≠ b)
    (he : F a b < m * f a b) : Approx m F (step f a b) := by
  constructor
  · intro i j
    unfold step
    rw [hf.anti i j]
    simp only [and_comm]
    omega
  intro i j
  have e := hf.small a b
  by_cases hp : i = a ∧ j = b
  · obtain ⟨rfl,rfl⟩ := hp
    simp only [step, and_self,ite_true,hab, false_and,ite_false,add_zero,mul_sub,mul_one]
    omega
  by_cases hq : i = b ∧ j = a
  · obtain ⟨rfl,rfl⟩ := hq
    simp only [step,hp,ite_false,sub_zero,and_self,ite_true,mul_add,mul_one,
      h.anti j i,hf.anti j i,mul_neg]
    omega
  simpa [step,hp,hq] using hf.small i j

/-- Reachability witnesses only change entries with both endpoints
already reached, so any new outgoing edge keeps its original residual. -/
def Reach (m : ℤ) (F f : V → V → ℤ) (x : V) (s : Finset V) : Prop :=
  x ∈ s ∧ ∀ y ∈ s, ∃ g, Approx m F g ∧
    (∀ i, div g i = div f i - pulse x i + pulse y i) ∧
    (∀ i j, j ∉ s → g i j = f i j)

theorem augment (hm : 0 < m) (h : Flow F) (hf : Approx m F f)
    (x : V) (hx : 0 < div f x) :
    ∃ y, div f y < 0 ∧ ∃ g, Approx m F g ∧
      ∀ i, div g i = div f i - pulse x i + pulse y i := by
  classical
  let sets := univ.powerset.filter (Reach m F f x)
  have base : {x} ∈ sets := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),mem_singleton_self _,?_⟩
    intro y hy
    obtain rfl := mem_singleton.mp hy
    exact ⟨f,hf,fun i => by omega,fun _ _ _ => rfl⟩
  obtain ⟨s,hs,hmax⟩ := sets.exists_max_image card ⟨_,base⟩
  obtain ⟨hxs,paths⟩ := (mem_filter.mp hs).2
  by_cases neg : ∃ y ∈ s, div f y < 0
  · obtain ⟨y,hy,hn⟩ := neg
    obtain ⟨g,hg,hd,_⟩ := paths y hy
    exact ⟨y,hn,g,hg,hd⟩
  push Not at neg
  have pos : 0 < ∑ i ∈ s, div f i :=
    hx.trans_le (single_le_sum neg hxs)
  let R := fun i j => F i j - m * f i j
  have anti : Anti R := by
    intro i j
    unfold R
    rw [h.anti i j,hf.anti i j,mul_neg]
    omega
  have eq (i) : div R i = -(m * div f i) := by
    change (∑ j, (F i j - m * f i j)) = _
    rw [sum_sub_distrib,← mul_sum,show ∑ j, F i j = 0 from h.zero i,zero_sub]
    rfl
  have cut : ∑ i ∈ s, div R i < 0 := by
    simp only [eq,sum_neg_distrib,← mul_sum]
    exact neg_neg_of_pos (mul_pos hm pos)
  obtain ⟨a,ha,b,hb,he⟩ := outgoing anti s cut
  have ext : insert b s ∈ sets := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),mem_insert_of_mem hxs,?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · obtain ⟨g,hg,hd,hfixed⟩ := paths a ha
      have ne : a ≠ y := fun e => hb (e ▸ ha)
      refine ⟨step g a y,step_ok h hg a y ne ?_,?_,?_⟩
      · rw [hfixed a y hb]
        exact sub_neg.mp he
      · intro i; rw [div_step,hd]; omega
      · intro i j hj
        have hn : j ≠ y ∧ j ∉ s := by simpa using hj
        have hja : j ≠ a := fun e => hn.2 (e.symm ▸ ha)
        simp [step,hn.1,hja,hfixed i j hn.2]
    obtain ⟨g,hg,hd,hfixed⟩ := paths y hy
    exact ⟨g,hg,hd,fun i j hj => hfixed i j (fun h => hj (mem_insert_of_mem h))⟩
  have hc := hmax _ ext
  rw [card_insert_of_notMem hb] at hc
  omega

def cost (f : V → V → ℤ) := ∑ i, (div f i).toNat

omit [DecidableEq V] in
theorem positive (hf : Anti f) (hn : ¬ ∀ i, div f i = 0) :
    ∃ x, 0 < div f x := by
  by_contra! neg
  apply hn
  intro i
  have hz : ∑ j, div f j = 0 := sum_anti hf univ
  have ht : ∑ j, -div f j = 0 := by rw [sum_neg_distrib,hz,neg_zero]
  have hle := single_le_sum (s := univ) (f := fun j => -div f j)
    (fun j _ => neg_nonneg.mpr (neg j)) (mem_univ i)
  rw [ht] at hle
  have := neg i
  omega

theorem balance {f : V → V → ℤ} (hm : 0 < m) (h : Flow F) (hf : Approx m F f) :
    ∃ g, Approx m F g ∧ Flow g := by
  by_cases done : ∀ i, div f i = 0
  · exact ⟨f,hf,hf.anti,done⟩
  obtain ⟨x,hx⟩ := positive hf.anti done
  obtain ⟨y,hy,g,hg,hd⟩ := augment hm h hf x hx
  have hxy : x ≠ y := by rintro rfl; omega
  have smaller : cost g < cost f := by
    apply sum_lt_sum
    · intro i _
      rw [hd]
      by_cases a : i = x
      · subst i; simp [pulse,hxy]
      by_cases b : i = y
      · subst i; simp [pulse,a]; omega
      simp [pulse,a,b]
    · refine ⟨x,mem_univ _,?_⟩
      rw [hd]
      simp [pulse,hxy]
      omega
  exact balance hm h hg
termination_by cost f

omit [DecidableEq V] in
/-- Integral rounding of the mean of m layers, by cut augmentation.
No positivity assumption on individual directed coefficients is needed. -/
theorem round_mean (hm : 0 < m) (h : Flow F) : ∃ g, Approx m F g ∧ Flow g := by
  classical
  apply balance (f := fun i j => (F i j).tdiv m) hm h
  constructor
  · intro i j
    simp only [h.anti i j,Int.neg_tdiv]
  intro i j
  rw [← Int.tmod_def]
  have h₁ := Int.tmod_lt_of_pos (F i j) hm
  have h₂ := Int.tmod_lt_of_pos (-F i j) hm
  rw [Int.neg_tmod] at h₂
  omega

end BrualdiShen.Circulation
