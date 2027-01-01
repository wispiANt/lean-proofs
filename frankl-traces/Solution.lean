module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Order.Antichain

@[expose] public section

open Finset Polynomial Module
noncomputable section
namespace Frankl

abbrev Vertex (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (Vertex n)

variable {n d : ℕ}

abbrev weight (n d k : ℕ) := max (n - d) (max k (n - k))
abbrev P (k : ℕ) := ↥(degreeLT ℚ k)
abbrev Cube (n d : ℕ) := (A : Vertex n) → P (weight n d A.card)
abbrev Edges (n : ℕ) := (A : Vertex n) → A → ℚ
abbrev Data (F : Family n) (d : ℕ) := (A : F) → P (weight n d A.val.card)

def label (i : Fin n) : ℚ := i.val

lemma injLabel : Function.Injective (@label n) := by
  intro i j h
  exact Fin.ext (Nat.cast_injective (R := ℚ) h)

def fit (s : Vertex n) (r : Fin n → ℚ) {k : ℕ} (h : s.card ≤ k) : P k :=
  ⟨Lagrange.interpolate s label r, degreeLT_mono h
    (mem_degreeLT.mpr (Lagrange.degree_interpolate_lt r injLabel.injOn))⟩

lemma fit_eval (s : Vertex n) (r : Fin n → ℚ) {k : ℕ} (h : s.card ≤ k)
    (i : Fin n) (hi : i ∈ s) : eval (label i) (fit s r h).val = r i :=
  Lagrange.eval_interpolate_at_node r injLabel.injOn hi

def observe (F : Family n) (d : ℕ) : Cube n d →ₗ[ℚ] Edges n × Data F d where
  toFun p := (fun A i => eval (label i.val) (p A).val -
    eval (label i.val) (p (A.erase i.val)).val, fun A => p A.val)
  map_add' p q := by
    apply Prod.ext
    · funext A i
      simp [add_sub_add_comm]
    · rfl
  map_smul' a p := by
    apply Prod.ext
    · funext A i
      simp [mul_sub]
    · rfl

variable (F : Family n) (e : Edges n) (b : Data F d)

/-- Prescribe F first. Only values inside its lower closure will be used. -/
def descend (A : Vertex n) : P (weight n d A.card) :=
  if h : A ∈ F then b ⟨A,h⟩ else
    fit Aᶜ (fun i => if hi : i ∉ A then
      eval (label i) (descend (insert i A)).val - e (insert i A) ⟨i,mem_insert_self ..⟩
      else 0) (by rw [card_compl,Fintype.card_fin]; unfold weight; omega)
termination_by n - A.card
decreasing_by
  have := card_le_univ (insert i A)
  rw [card_insert_of_notMem hi, Fintype.card_fin] at this
  rw [card_insert_of_notMem hi]
  omega

def lower (A : Vertex n) : Prop := ∃ B ∈ F, A ⊆ B

open scoped Classical in
def ascend (A : Vertex n) : P (weight n d A.card) :=
  if lower F A then descend F e b A else
    fit A (fun i => if hi : i ∈ A then
      e A ⟨i,hi⟩ + eval (label i) (ascend (A.erase i)).val
      else 0) (by simp [weight])
termination_by A.card
decreasing_by exact card_erase_lt_of_mem hi

theorem onto (ha : IsAntichain (· ⊆ ·) (F : Set (Vertex n))) :
    Function.Surjective (observe F d) := by
  rintro ⟨u,v⟩
  refine ⟨ascend F u v, Prod.ext ?_ ?_⟩
  · funext A i
    change eval (label i.val) (ascend F u v A).val -
      eval (label i.val) (ascend F u v (A.erase i.val)).val = u A i
    rw [ascend]
    by_cases h : lower F A
    · obtain ⟨B,hB,hAB⟩ := h
      have h' : lower F (A.erase i.val) := ⟨B,hB,(erase_subset ..).trans hAB⟩
      have hn : A.erase i.val ∉ F := by
        intro hx
        exact ha hx hB (by
          intro he
          exact notMem_erase i.val A (he.symm ▸ hAB i.property)) ((erase_subset ..).trans hAB)
      rw [ite_eq_left (show lower F A from ⟨B,hB,hAB⟩), ascend,
        ite_eq_left h', descend.eq_1 F u v (A.erase i.val), dite_eq_right hn,
        fit_eval _ _ _ _ (mem_compl.mpr (notMem_erase i.val A)), dite_eq_left (notMem_erase i.val A)]
      have aux (C : Vertex n) (hi : i.val ∈ C) (hc : C = A) :
          eval (label i.val) (descend F u v C).val - u C ⟨i.val,hi⟩ =
          eval (label i.val) (descend F u v A).val - u A i := by subst C; rfl
      rw [aux _ _ (insert_erase i.property), sub_sub_cancel]
    · rw [ite_eq_right h, fit_eval _ _ _ _ i.property, dite_eq_left i.property, add_sub_cancel_right]
  · funext A
    change ascend F u v A.val = v A
    rw [ascend, ite_eq_left (show lower F A.val from ⟨_,A.property,Subset.rfl⟩),
      descend, dite_eq_left A.property]

def gap (n d k : ℕ) := if d < k then n - d - k else 0
abbrev Coeff (n d : ℕ) := (S : Vertex n) → P (gap n d S.card)

lemma zeroGap {k : ℕ} (p : P k) (hk : k = 0) : p.val = 0 := by
  subst k
  have h := mem_degreeLT.mp p.property
  rw [Nat.cast_zero] at h
  by_contra hn
  exact h.not_ge (by rw [degree_eq_natDegree hn]; simp)

lemma large {S : Vertex n} (c : Coeff n d) (hc : (c S).val ≠ 0) :
    d < S.card ∧ S.card < n - d := by
  have h : gap n d S.card ≠ 0 := fun he => hc (zeroGap _ he)
  unfold gap at h
  split at h <;> omega

variable (T : Vertex n → Vertex n)

def term (c : Coeff n d) (A S : Vertex n) : ℚ[X] :=
  if S ∩ A = T S then (c S).val * Lagrange.nodal S label else 0

lemma allowed (c : Coeff n d) (A S : Vertex n) :
    term T c A S ∈ degreeLT ℚ (weight n d A.card) := by
  unfold term
  split
  · by_cases h : (c S).val = 0
    · simp [h]
    obtain ⟨hs,ht⟩ := large c h
    apply degreeLT_mono (show n - d ≤ weight n d A.card from le_max_left ..)
    apply mem_degreeLT.mpr
    rw [degree_mul,Lagrange.degree_nodal]
    have hc := mem_degreeLT.mp (c S).property
    simp only [gap,ite_eq_left hs] at hc
    exact (WithBot.add_lt_add_of_lt_of_le (by simp) hc (le_refl (S.card : WithBot ℕ))).trans_le (by
      rw [← Nat.cast_add, Nat.sub_add_cancel ht.le])
  · exact zero_mem _

def columns : Coeff n d →ₗ[ℚ] Cube n d where
  toFun c A := ⟨∑ S, term T c A S, Submodule.sum_mem _ fun S _ => allowed T c A S⟩
  map_add' c g := by
    funext A
    apply Subtype.ext
    change ∑ S, term T (c + g) A S = (∑ S, term T c A S) + ∑ S, term T g A S
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro S _
    simp [term,add_mul,ite_add_ite]
  map_smul' a c := by
    funext A
    apply Subtype.ext
    change ∑ S, term T (a • c) A S = a • ∑ S, term T c A S
    rw [smul_sum]
    apply sum_congr rfl
    intro S _
    unfold term
    split <;> simp

def Missing (d : ℕ) := ∀ S : Vertex n, d < S.card →
  T S ⊆ S ∧ ∀ A ∈ F, S ∩ A ≠ T S

lemma inKernel (hm : Missing F T d) (c : Coeff n d) :
    columns T c ∈ LinearMap.ker (observe F d) := by
  apply LinearMap.mem_ker.mpr
  apply Prod.ext
  · funext A i
    change eval (label i.val) (∑ S, term T c A S) -
      eval (label i.val) (∑ S, term T c (A.erase i.val) S) = 0
    rw [sub_eq_zero,eval_finsetSum,eval_finsetSum]
    apply sum_congr rfl
    intro S _
    by_cases hi : i.val ∈ S
    · unfold term
      split <;> split <;> simp [Lagrange.eval_nodal_at_node hi]
    · rw [term,term,inter_erase,erase_eq_of_notMem (show i.val ∉ S ∩ A by simp [hi])]
  · funext A
    apply Subtype.ext
    change ∑ S, term T c A.val S = 0
    apply sum_eq_zero
    intro S _
    by_cases hc : (c S).val = 0
    · simp [term,hc]
    exact ite_eq_right ((hm S (large c hc).1).2 _ A.property)

/-- An alternating sum extracts a multilinear coefficient up to sign.
Pairing vertices that differ at i cancels every term independent of i. -/
lemma cancel (c : Coeff n d) (S R : Vertex n) (h : ¬ S ⊆ R) :
    ∑ A ∈ S.powerset, (-1 : ℚ[X]) ^ A.card * term T c A R = 0 := by
  obtain ⟨i,hi,hr⟩ := not_subset.mp h
  conv_lhs => arg 1; rw [← insert_erase hi]
  rw [sum_powerset_insert (notMem_erase i S), ← sum_add_distrib]
  apply sum_eq_zero
  intro A hA
  have hn : i ∉ A := notMem_mono (mem_powerset.mp hA) (notMem_erase i S)
  rw [card_insert_of_notMem hn,pow_succ]
  by_cases ht : R ∩ A = T R <;> simp [term,inter_insert_of_notMem hr,ht]

theorem independent (hm : Missing F T d) : Function.Injective (columns (n:=n) (d:=d) T) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  by_contra h
  have hn : (univ.filter fun S : Vertex n => (c S).val ≠ 0).Nonempty := by
    by_contra he
    apply h
    funext S
    apply Subtype.ext
    by_contra hs
    exact he ⟨S,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image _ card hn
  have hs := (mem_filter.mp hS).2
  have ht := (hm S (large c hs).1).1
  have hz (A : Vertex n) : ∑ R, term T c A R = 0 :=
    congrArg (fun p : Cube n d => (p A).val) hc
  have he : ∑ A ∈ S.powerset, (-1 : ℚ[X]) ^ A.card * (∑ R, term T c A R) = 0 := by
    simp [hz]
  simp_rw [mul_sum] at he
  rw [sum_comm, sum_eq_single S] at he
  · rw [sum_eq_single (T S)] at he
    · have hQ : Lagrange.nodal S label ≠ 0 := by
        intro hq
        have hd := Lagrange.degree_nodal (s:=S) (v:=label)
        rw [hq,degree_zero] at hd
        simp at hd
      rw [term,ite_eq_left (inter_eq_right.mpr ht)] at he
      exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (mul_ne_zero hs hQ)) he
    · intro A ha ha'
      simp [term,inter_eq_right.mpr (mem_powerset.mp ha),ha']
    · exact fun hf => False.elim (hf (mem_powerset.mpr ht))
  · intro R _ hr
    by_cases hR : (c R).val = 0
    · simp [term,hR]
    apply cancel
    exact fun hsr => hr (eq_of_subset_of_card_le hsr
      (hmax R (mem_filter.mpr ⟨mem_univ _,hR⟩))).symm
  · simp

lemma dimP (k : ℕ) : finrank ℚ (P k) = k := by
  rw [(degreeLTEquiv ℚ k).finrank_eq,finrank_pi,Fintype.card_fin]

lemma count (ha : IsAntichain (· ⊆ ·) (F : Set (Vertex n))) (hm : Missing F T d) :
    (∑ A : Vertex n, A.card) + (∑ A ∈ F, weight n d A.card) +
    (∑ S : Vertex n, gap n d S.card) ≤ ∑ A : Vertex n, weight n d A.card := by
  let g := (columns T).codRestrict _ (inKernel F T hm)
  have hg : Function.Injective g := by
    intro x y h
    exact independent F T hm (congrArg Subtype.val h)
  have hl := LinearMap.finrank_le_finrank_of_injective hg
  have he := (observe F d).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (onto F ha),finrank_top,finrank_prod] at he
  have hh := (Nat.add_le_add_left hl _).trans_eq he
  unfold Edges Cube Data Coeff at hh
  simp only [finrank_pi_fintype,dimP,finrank_self,sum_const,card_univ,
    Fintype.card_coe,smul_eq_mul,mul_one] at hh
  rw [← F.sum_attach (fun A => weight n d A.card)]
  exact hh

lemma telescope (n d : ℕ) (hd : 2*d ≤ n) :
    ∑ k ∈ range (d+1), n.choose k * (n - 2*k) = (n-d) * n.choose d := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih (by omega),mul_comm (n-k),← Nat.choose_succ_right_eq,
      ← Nat.mul_add, show k+1+(n-2*(k+1)) = n-(k+1) by omega,mul_comm]

lemma layers (n d : ℕ) (hd : 2*d ≤ n) :
    (∑ A : Vertex n, if A.card ≤ d then n - 2*A.card else 0) = (n-d) * n.choose d := by
  rw [← powerset_univ, sum_powerset,card_univ,Fintype.card_fin,← telescope n d hd]
  symm
  refine sum_subset_zero_on_sdiff (range_mono (by omega)) ?_ ?_
  · intro k hk
    have h := (mem_sdiff.mp hk).2
    simp only [mem_range] at h
    apply sum_eq_zero
    intro A ha
    rw [(mem_powersetCard.mp ha).2,ite_eq_right (by omega)]
  · intro k hk
    rw [sum_powersetCard k _ (fun j => if j ≤ d then n - 2*j else 0)]
    simp [show k ≤ d by simpa using hk]

theorem weighted (hd : 2*d ≤ n) (ha : IsAntichain (· ⊆ ·) (F : Set (Vertex n)))
    (hv : ∀ S : Vertex n, S.card = d+1 → ¬ F.Shatters S) :
    (∑ A ∈ F, weight n d A.card) ≤ (n-d)*n.choose d := by
  have miss (S : Vertex n) : ∃ U : Vertex n, d < S.card →
      U ⊆ S ∧ ∀ A ∈ F, S ∩ A ≠ U := by
    by_cases hs : d < S.card
    · obtain ⟨D,hD,he⟩ := exists_subset_card_eq hs
      have h : ¬ F.Shatters S := fun hh => hv D he (hh.mono_right hD)
      unfold Finset.Shatters at h
      push Not at h
      obtain ⟨U,hu,hU⟩ := h
      exact ⟨U,fun _ => ⟨hu,hU⟩⟩
    exact ⟨∅,fun h => (hs h).elim⟩
  choose U hU using miss
  have h := count F U ha (d:=d) hU
  have hw (A : Vertex n) : weight n d A.card = A.card +
      (if A.card ≤ d then n - 2*A.card else 0) + gap n d A.card := by
    unfold weight gap
    split_ifs <;> omega
  conv_rhs at h => arg 2; ext A; rw [hw]
  rw [sum_add_distrib,sum_add_distrib,layers n d hd] at h
  exact Nat.le_of_add_le_add_left (Nat.le_of_add_le_add_right h)

theorem frankl (hd : 2*d ≤ n) (ha : IsAntichain (· ⊆ ·) (F : Set (Vertex n)))
    (hv : ∀ S : Vertex n, S.card = d+1 → ¬ F.Shatters S) :
    F.card ≤ n.choose d := by
  by_cases hn : n = 0
  · have h := card_le_univ F
    have he : d = 0 := by omega
    simpa [Family,Vertex,hn,he] using h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n-d by omega)
  calc
    _ = ∑ _A ∈ F, (n-d) := by simp [mul_comm]
    _ ≤ ∑ A ∈ F, weight n d A.card := sum_le_sum fun _ _ => le_max_left ..
    _ ≤ _ := weighted F hd ha hv

end Frankl
