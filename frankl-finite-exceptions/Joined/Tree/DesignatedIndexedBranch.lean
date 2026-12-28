module

public import Joined.Tree.DesignatedBranchChargeBudget
public import Joined.Tree.GroupedShape

@[expose] public section

open Finset WindowMerge
open scoped BigOperators

namespace WindowTree

/-- The maximizing branch retains the actual first recipient index
of each visited node. Its shape projection is an ordinary branch
of the completed tree, with the same geometric growth. -/
theorem designated_indexed_max_branch (t : MergeShape) (start : ℕ)
    (cost : ℕ → MergeShape → ℝ) (fits : ℕ → MergeShape → Prop)
    (ht : fits start t)
    (hchildren : ∀ j l r, fits j (.split l r) → fits j l ∧ fits (j+l.rows) r) :
    ∃ path : List (ℕ × MergeShape), path.map Prod.snd ∈ completedBranches t ∧
      (∀ p ∈ path, fits p.1 p.2) ∧ designatedBranchCharge cost start t =
        (path.map (fun p => cost p.1 p.2)).sum := by
  induction t generalizing start with
  | leaf extra =>
    exact ⟨[(start,.leaf extra)],by simp [completedBranches],
      by simpa using ht,by simp [designatedBranchCharge]⟩
  | split l r ihl ihr =>
    obtain ⟨hl,hr⟩ := hchildren start l r ht
    obtain ⟨p,hp,hpf,hpc⟩ := ihl start hl
    obtain ⟨q,hq,hqf,hqc⟩ := ihr (start+l.rows) hr
    have branch (w : List (ℕ × MergeShape))
        (hw : w.map Prod.snd ∈ completedBranches l ++ completedBranches r)
        (hf : ∀ x ∈ w, fits x.1 x.2) :
        (w ++ [(start,MergeShape.split l r)]).map Prod.snd ∈ completedBranches (.split l r) ∧
          (∀ x ∈ w ++ [(start,MergeShape.split l r)], fits x.1 x.2) := by
      constructor
      · exact List.mem_map.mpr ⟨w.map Prod.snd,hw,by simp⟩
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact hf x h
        · rw [List.mem_singleton.mp h]
          exact ht
    rcases le_total (designatedBranchCharge cost start l)
      (designatedBranchCharge cost (start+l.rows) r) with h | h
    · obtain ⟨hf,hFit⟩ := branch q (List.mem_append_right _ hq) hqf
      refine ⟨q ++ [(start,MergeShape.split l r)],hf,hFit,?_⟩
      rw [designatedBranchCharge,max_eq_right h,hqc]
      simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero]
      ring
    · obtain ⟨hf,hFit⟩ := branch p (List.mem_append_left _ hp) hpf
      refine ⟨p ++ [(start,MergeShape.split l r)],hf,hFit,?_⟩
      rw [designatedBranchCharge,max_eq_left h,hpc]
      simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero]
      ring

private theorem list_cost_sum {α : Type*} (p : List α) (d : α) (cost : α → ℝ) :
    (p.map cost).sum = ∑ i ∈ range p.length, cost (p.getD i d) := by
  induction p with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,sum_range_succ',List.map_cons,List.sum_cons,ih]
    simp [add_comm]

/-- An estimate for the sum of weighted repair failures along
each true recipient path pays the error of the whole tree. -/
theorem designated_indexed_branch_budget (t : MergeShape) (start q : ℕ)
    (fits : ℕ → MergeShape → Prop) (ht : fits start t)
    (hchildren : ∀ j l r, fits j (.split l r) → fits j l ∧ fits (j+l.rows) r)
    (hg : GroupBranchGrowth q t) (hq : 0 < q)
    (failure : ℕ → MergeShape → ℝ) (A M B : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hf : ∀ p : List (ℕ × MergeShape), p.map Prod.snd ∈ completedBranches t →
      (∀ x ∈ p, fits x.1 x.2) →
      (∑ i ∈ range p.length, failure (p.getD i (0,.leaf 0)).1 (p.getD i (0,.leaf 0)).2) ≤ B) :
    designatedBranchCharge (fun j v => A*(v.rows : ℝ)^(-83/200 : ℝ)+2*M*failure j v) start t ≤
      A*(q : ℝ)^(-83/200 : ℝ)/(1-(5/4 : ℝ)^(-83/200 : ℝ))+2*M*B := by
  let charge (j : ℕ) (v : MergeShape) := A*(v.rows : ℝ)^(-83/200 : ℝ)+2*M*failure j v
  obtain ⟨p,hp,hfit,hmax⟩ := designated_indexed_max_branch t start charge fits ht hchildren
  change designatedBranchCharge charge start t ≤ _
  rw [hmax,list_cost_sum _ (0,.leaf 0)]
  let b (i : ℕ) := (p.getD i (0,.leaf 0)).2.rows
  let e (i : ℕ) := A*(b i : ℝ)^(-83/200 : ℝ)
  have hsize (i : ℕ) (hi : i ∈ range p.length) : (q : ℝ)*(5/4)^i ≤ b i := by
    have hi' : i < (p.map Prod.snd).length := by simpa only [List.length_map] using mem_range.mp hi
    have hh := grouped_branch_geometric q t hg (p.map Prod.snd) hp i hi'
    have hp' : (p.map Prod.snd).getD i (.leaf 0) = (p.getD i (0,.leaf 0)).2 := by
      exact List.getD_map p (0,.leaf 0) Prod.snd
    simpa only [hp',b] using hh
  have he := branch_moment_mean_sum b e q p.length A hA hq hsize (fun _ _ => le_rfl)
  change (∑ i ∈ range p.length, (e i+2*M*failure (p.getD i (0,.leaf 0)).1 (p.getD i (0,.leaf 0)).2)) ≤ _
  rw [sum_add_distrib,← mul_sum (a := 2*M)]
  exact add_le_add he (mul_le_mul_of_nonneg_left (hf p hp hfit) (by positivity))

end WindowTree
