module
public import TreeSwitch.Root

@[expose] public section
namespace TreeSwitch.Cut
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : V} {p : V → V}

lemma Rooted.deeper (h : Rooted G r p) {i j : V} (hj : j ∈ children G p i) :
    G.dist i r < G.dist j r := by
  obtain ⟨a,b⟩ := (mem_filter.mp hj).2
  have e : j ≠ r := by
    rintro rfl
    rw [h.fixed] at b
    exact a.ne b.symm
  simpa [b] using (h.up j e).2

lemma Rooted.recur (h : Rooted G r p) (b cap : V → ℝ) :
    ∃ u : V → ℝ, ∀ i, u i = min (cap i) (b i + ∑ j ∈ children G p i, u j) := by
  let d := fun i => G.dist i r
  let N := univ.sup d
  let m := fun i => N - d i
  have dec (i : V) (j : ↥(children G p i)) : m j < m i := by
    have e : d i < d j := h.deeper j.property
    have f : d j ≤ N := le_sup (f := d) (mem_univ _)
    unfold m
    omega
  let F := fun i (f : ∀ j, m j < m i → ℝ) =>
    min (cap i) (b i + ∑ j : ↥(children G p i), f j (dec i j))
  let u := (measure m).wf.fix (C := fun _ => ℝ) F
  refine ⟨u,fun i => ?_⟩
  conv_lhs => unfold u; rw [WellFounded.fix_eq]
  exact congrArg (fun a => min (cap i) (b i + a)) (sum_attach (children G p i) u)

lemma child_sum (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → V)
    (H : Finset V) (u : V → ℝ) :
    (∑ i ∈ H, ∑ j ∈ children G p i, u j) =
      ∑ j, if G.Adj j (p j) ∧ p j ∈ H then u j else 0 := by
  simp only [children, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  calc
    _ = ∑ i ∈ H, if p j = i then (if G.Adj j (p j) then u j else 0) else 0 := by
      refine sum_congr rfl fun i _ => ?_
      by_cases e : p j = i <;> simp [e, G.adj_comm]
    _ = _ := by rw [sum_ite_eq]; split_ifs <;> tauto

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Follow uncapped child terms down from v. No vertex above v is included. -/
lemma Rooted.region (h : Rooted G r p) (v : V) (P : V → Prop) :
    ∃ H : Finset V, ∀ i, i ∈ H ↔ i = v ∨
      (G.dist v r < G.dist i r ∧ P i ∧ p i ∈ H) := by
  let d := fun i => G.dist i r
  let F := fun i (f : ∀ j, d j < d i → Prop) =>
    i = v ∨ (d v < d i ∧ P i ∧ ∃ e : d (p i) < d i, f (p i) e)
  let Q := (measure d).wf.fix (C := fun _ => Prop) F
  refine ⟨univ.filter Q,fun i => ?_⟩
  simp only [mem_filter, mem_univ, true_and]
  have eq : Q i = F i (fun j _ => Q j) := WellFounded.fix_eq _ _ _
  rw [eq]
  unfold F
  constructor
  · rintro (e | ⟨a,b,_,c⟩)
    · exact .inl e
    exact .inr ⟨a,b,c⟩
  rintro (e | ⟨a,b,c⟩)
  · exact .inl e
  have e : i ≠ r := by rintro rfl; simp at a
  exact .inr ⟨a,b,(h.up i e).2,c⟩

theorem Rooted.branch (h : Rooted G r p) (b cap : V → ℝ) (hc : ∀ i, 0 ≤ cap i)
    (cut : ∀ H : Finset V, 0 ≤ (∑ i ∈ H, b i) +
      ∑ j, if G.Adj j (p j) ∧ p j ∈ H ∧ j ∉ H then cap j else 0) :
    ∃ u : V → ℝ, ∀ i, 0 ≤ u i ∧ u i ≤ cap i ∧
      u i ≤ b i + ∑ j ∈ children G p i, u j := by
  obtain ⟨u,hu⟩ := h.recur b cap
  have le (i : V) : u i ≤ cap i := (hu i).le.trans (min_le_left _ _)
  refine ⟨u,fun v => ⟨?_,le v,(hu v).le.trans (min_le_right _ _)⟩⟩
  by_contra! hv
  obtain ⟨H,hH⟩ := h.region v (fun i => u i < cap i)
  have mem : v ∈ H := (hH v).mpr (.inl rfl)
  have lower (i : V) (hi : i ∈ H) : G.dist v r ≤ G.dist i r := by
    rcases (hH i).mp hi with rfl | h'
    · exact le_rfl
    exact h'.1.le
  have eq (i : V) (hi : i ∈ H) : u i = b i + ∑ j ∈ children G p i, u j := by
    have lt : u i < cap i := by
      rcases (hH i).mp hi with rfl | h'
      · exact hv.trans_le (hc _)
      exact h'.2.1
    exact (hu i).trans (min_eq_right (by rw [hu i] at lt; exact (min_lt_iff.mp lt).resolve_left (lt_irrefl _ ) |>.le))
  let out := fun j => if G.Adj j (p j) ∧ p j ∈ H ∧ j ∉ H then cap j else 0
  have charge (i : V) :
      (if G.Adj i (p i) ∧ p i ∈ H then u i else 0) =
        (if i ∈ H then u i else 0) + out i - (if v = i then u i else 0) := by
    by_cases e : G.Adj i (p i) ∧ p i ∈ H
    · have d := (lower _ e.2).trans_lt (h.deeper
        (mem_filter.mpr ⟨mem_univ i,e.1.symm,rfl⟩))
      have n : v ≠ i := by rintro rfl; exact (lt_irrefl _ d)
      by_cases a : i ∈ H
      · simp [e.1,e.2,a,n,out]
      have c : cap i ≤ u i := le_of_not_gt fun lt => a ((hH i).mpr (.inr ⟨d,lt,e.2⟩))
      simp [e.1,e.2,a,n,out,le_antisymm (le i) c]
    have z : out i = 0 := by
      unfold out
      split
      · exact (e ⟨by tauto,by tauto⟩).elim
      rfl
    have iff : i ∈ H ↔ v = i := by
      constructor
      · intro hi
        rcases (hH i).mp hi with a | ⟨d,_,a⟩
        · exact a.symm
        have ne : i ≠ r := by rintro rfl; simp at d
        exact (e ⟨(h.up i ne).1,a⟩).elim
      rintro rfl
      exact mem
    simp [e,z,iff]
  have s := sum_congr (s₁ := H) rfl eq
  rw [sum_add_distrib, child_sum] at s
  have t := sum_congr (s₁ := univ) rfl (fun i _ => charge i)
  rw [sum_sub_distrib, sum_add_distrib, sum_ite_eq, ← sum_filter (fun i => i ∈ H)] at t
  simp only [mem_univ, ite_true, filter_mem_eq_inter, univ_inter] at t
  have bnd : 0 ≤ (∑ i ∈ H, b i) + ∑ j, out j := cut H
  linarith only [s,t,bnd,hv]
end TreeSwitch.Cut
