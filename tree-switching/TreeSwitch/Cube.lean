module
public import TreeSwitch.Pivot

@[expose] public section
namespace TreeSwitch.Cube
open Finset
variable {V : Type*} [DecidableEq V]
abbrev Sign (V : Type*) := V → ℤˣ
def flip (i : V) (s : Sign V) := Function.update s i (-s i)
lemma flip_flip (i : V) (s : Sign V) : flip i (flip i s) = s := by
  simp [flip]
def freeze (S : Finset V) (s t : Sign V) : Sign V :=
  fun i => if i ∈ S then t i else s i

lemma freeze_self (S : Finset V) (s : Sign V) : freeze S s s = s := by
  funext i
  simp [freeze]

lemma freeze_flip (S : Finset V) (s t : Sign V) {i : V} (hi : i ∈ S) :
    freeze S s (flip i t) = flip i (freeze S s t) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [freeze,flip,hi]
  simp [freeze,flip,h]

/-- Finite sums of modes with at most d odd coordinates among S. -/
inductive Low (S : Finset V) (d : ℕ) : (Sign V → ℝ) → Prop
  | mode (T : Finset V) (sub : T ⊆ S) (size : T.card ≤ d) (f : Sign V → ℝ)
      (law : ∀ i ∈ S, ∀ s, f (flip i s) = if i ∈ T then -f s else f s) : Low S d f
  | add {f g} (hf : Low S d f) (hg : Low S d g) : Low S d (fun s => f s + g s)

variable {S : Finset V} {d : ℕ} {f : Sign V → ℝ}

lemma low_const (S : Finset V) (d : ℕ) (c : ℝ) : Low S d (fun _ => c) :=
  .mode ∅ (empty_subset _) (by simp) _ (by simp)

lemma Low.coord (h : Low S d f) (b : Sign V) (i : V) (a : ℝ) :
    Low S (d+1) (fun s => f s * (((freeze S b s i : ℤ) : ℝ) * a)) := by
  induction h with
  | add _ _ ih jh =>
    simp only [add_mul]
    exact .add ih jh
  | mode T sub size f law =>
    by_cases hi : i ∈ S
    · let U := if i ∈ T then T.erase i else insert i T
      have us : U ⊆ S := by
        unfold U
        split
        · exact (erase_subset _ _).trans sub
        exact insert_subset hi sub
      have uc : U.card ≤ d+1 := by
        unfold U
        split
        · exact (card_le_card (erase_subset _ _)).trans (by omega)
        exact (card_insert_le _ _).trans (by omega)
      refine .mode U us uc _ ?_
      intro j hj s
      rw [law j hj]
      by_cases e : i = j
      · subst j
        by_cases v : i ∈ T <;> simp [freeze,hi,flip,U,v]
      by_cases v : i ∈ T <;> by_cases w : j ∈ T <;>
        simp [freeze,hi,flip,U,v,w,e,Ne.symm e]
    refine .mode T sub (by omega) _ ?_
    intro j hj s
    rw [law j hj]
    by_cases v : j ∈ T <;> simp [freeze,hi,v]

lemma low_sum {ι : Type*} (J : Finset ι) (g : ι → Sign V → ℝ)
    (h : ∀ i ∈ J, Low S d (g i)) : Low S d (fun s => ∑ i ∈ J, g i s) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using low_const S d 0
  | @insert i J hi ih =>
    simp only [sum_insert hi]
    exact .add (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

variable [Fintype V]

lemma low_prod {ι : Type*} (S : Finset V) (b : Sign V) (J : Finset ι) (x : ι → V → ℝ) :
    Low S J.card (fun s => ∏ i ∈ J, pairing (freeze S b s) (x i)) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using low_const S 0 1
  | @insert i J hi ih =>
    simp only [prod_insert hi,card_insert_of_notMem hi]
    have h := low_sum univ _ (fun j _ => ih.coord b j (x i j))
    simp only [← mul_sum] at h
    simpa only [pairing,mul_comm] using h

noncomputable def adj (S : Finset V) (f : Sign V → ℝ) (s : Sign V) :=
  ∑ i ∈ S, f (flip i s)

noncomputable def ev (S : Finset V) (k : ℕ) : ℝ := S.card - 2 * (k : ℝ)

omit [Fintype V] in
lemma Low.pieces (h : Low S d f) :
    ∃ g : ℕ → Sign V → ℝ, (∀ s, f s = ∑ k ∈ range (d+1), g k s) ∧
      ∀ k s, adj S (g k) s = ev S k * g k s := by
  classical
  induction h with
  | add _ _ ih jh =>
    obtain ⟨g,e,a⟩ := ih
    obtain ⟨h,t,b⟩ := jh
    refine ⟨fun k s => g k s + h k s,fun s => by simp only [e,t,sum_add_distrib],?_⟩
    intro k s
    rw [mul_add,← a,← b]
    exact sum_add_distrib
  | mode T sub size f law =>
    refine ⟨fun k s => if T.card = k then f s else 0,?_,?_⟩
    · intro s
      simp [Nat.lt_succ_of_le size]
    intro k s
    unfold adj ev
    by_cases e : T.card = k
    · subst k
      simp only [ite_true]
      calc
        _ = ∑ i ∈ S, (f s - (if i ∈ T then 2 * f s else 0)) := by
          refine sum_congr rfl fun i hi => ?_
          rw [law _ hi]; split <;> ring
        _ = _ := by
          rw [sum_sub_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
            sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
          ring
    simp [e]

lemma adj_symm (S : Finset V) (f g : Sign V → ℝ) :
    (∑ s, f s * adj S g s) = ∑ s, adj S f s * g s := by
  simp only [adj,mul_sum,sum_mul]
  rw [sum_comm,sum_comm (s := univ) (t := S) (f := fun s i => f (flip i s) * g s)]
  refine sum_congr rfl fun i _ => ?_
  let e : Equiv.Perm (Sign V) := Function.Involutive.toPerm (flip i) (flip_flip i)
  have h := Equiv.sum_comp e (fun t => f (flip i t) * g t)
  change (∑ s, f (flip i (flip i s)) * g (flip i s)) = _ at h
  simpa only [flip_flip] using h

lemma orthogonal (g : ℕ → Sign V → ℝ)
    (law : ∀ k s, adj S (g k) s = ev S k * g k s) {k j : ℕ} (hne : k ≠ j) :
    (∑ s, g k s * g j s) = 0 := by
  have e := adj_symm S (g k) (g j)
  simp_rw [law,mul_assoc,mul_left_comm (g k _) (ev S j),← mul_sum] at e
  have a : ev S j ≠ ev S k := by
    unfold ev
    intro h
    apply hne
    exact_mod_cast (show (k : ℝ) = j by linarith)
  exact (mul_eq_zero.mp (show (ev S j - ev S k) * (∑ s, g k s * g j s) = 0 by
    rw [sub_mul, e,sub_self])).resolve_left (sub_ne_zero.mpr a)

theorem low_independent (h : Low S d f) (b : Sign V) (nz : f b ≠ 0)
    (kill : ∀ s, f s ≠ 0 → ∀ i ∈ S, f (flip i s) = 0) : S.card ≤ 2*d := by
  by_contra! big
  obtain ⟨g,exp,law⟩ := h.pieces
  let J := range (d+1)
  have pos (k : ℕ) (hk : k ∈ J) : 0 < ev S k := by
    have a := mem_range.mp hk
    unfold ev
    exact sub_pos.mpr (by exact_mod_cast (show 2*k < S.card by omega))
  have aux (k : ℕ) (hk : k ∈ J) :
      (∑ s, f s * adj S (g k) s) = ev S k * ∑ s, (g k s)^2 := by
    simp_rw [law,mul_left_comm (f _) (ev S k),← mul_sum]
    congr 1
    simp_rw [exp,sum_mul]
    rw [sum_comm]
    rw [sum_eq_single_of_mem k hk (fun j _ hj => orthogonal g law hj)]
    simp only [sq]
  have zero : (∑ s, f s * adj S f s) = 0 := by
    refine sum_eq_zero fun s _ => ?_
    by_cases e : f s = 0
    · rw [e,zero_mul]
    rw [adj,sum_eq_zero (kill s e),mul_zero]
  have expand (s : Sign V) : adj S f s = ∑ k ∈ J, adj S (g k) s := by
    unfold adj
    simp_rw [exp]
    exact sum_comm
  simp_rw [expand,mul_sum] at zero
  rw [sum_comm] at zero
  obtain ⟨k,hk,non⟩ : ∃ k ∈ J, g k b ≠ 0 := by
    by_contra! hn
    exact nz ((exp b).trans (sum_eq_zero hn))
  have strict : 0 < ∑ k ∈ J, ∑ s, f s * adj S (g k) s := by
    apply sum_pos'
    · intro j hj
      rw [aux j hj]
      exact mul_nonneg (pos j hj).le (sum_nonneg fun _ _ => sq_nonneg _)
    refine ⟨k,hk,?_⟩
    rw [aux k hk]
    exact mul_pos (pos k hk) (sum_pos' (fun _ _ => sq_nonneg _)
      ⟨b,mem_univ _,sq_pos_of_ne_zero non⟩)
  exact strict.ne' zero
end TreeSwitch.Cube
