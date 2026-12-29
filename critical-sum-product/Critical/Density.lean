module
public import Critical.TreeTrim

@[expose] public section
noncomputable section
open EF Finset CrossMany Real Filter Topology
namespace Critical.Tree
variable {r k t : ℕ} {p : Fin r → ℝ} {P Q : Data r}

theorem actual_closure (hp : Parameters p) (t : ℕ) :
    closure {P | Actual p t P} ⊆ {P | Admissible p t P} :=
  closure_minimal (fun _ a => Actual.admissible hp a) (admissible_compact p t).isClosed

theorem approximate_level (hp : Parameters p) {y : Cells r k} (hy : y ∈ Set.Icc 0 1)
    (o : Ordered y) (h : tests p t y) :
    ∃ Q ∈ closure {P | Actual p t P}, Q k = y := by
  let C := toTable p y
  let X := fun l => fromLevel p (indicator (paid p t C l))
  have a (l) : Actual p t (X l) :=
    of_canonical (paid_canonical hp (tests_table hp hy h) (by rw [probs_table hp hy]; exact o) l) p
  obtain ⟨Q,_,f,m,g⟩ := (admissible_compact p t).tendsto_subseq (x := X)
    (fun l => (a l).admissible hp)
  refine ⟨Q,mem_closure_of_tendsto g (Eventually.of_forall fun j => a (f j)),?_⟩
  funext i A
  have e := (paid_limit hp t (toTable p y) i A).comp m.tendsto_atTop
  rw [probs_table hp hy] at e
  apply tendsto_nhds_unique (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp g k) i) A)
  apply e.congr'
  refine Eventually.of_forall fun j => ?_
  have u : X (f j) k = sections (k := k) p (paid p t C (f j)) :=
    indicator_cond (from_consistent _ _) (at_level _ _)
  exact (congrFun (congrFun u i) A).symm

theorem Consistent.earlier (hp : Parameters p) (hP : Consistent p P) (hQ : Consistent p Q)
    {n : ℕ} (e : k ≤ n) (g : Q n ≤ P n) : Q k ≤ P k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le e
  intro i A
  rw [hP.cond l,hQ.cond l]
  exact sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (g i _) (wt_pos (hp.omit i) l B.card).le

theorem Consistent.rigid (hp : Parameters p) (hP : Consistent p P) (hQ : Consistent p Q)
    (g : Q ≤ P) (e : ∀ i, Q 0 i ∅ = P 0 i ∅) : Q = P := by
  funext k i A
  apply (g k i A).eq_or_lt.resolve_right
  intro a
  have u := e i
  rw [hQ.base k,hP.base k] at u
  apply u.not_lt
  exact sum_lt_sum (fun B _ => mul_le_mul_of_nonneg_left (g k i B) (wt_pos (hp.omit i) k B.card).le)
    ⟨A,mem_univ _,mul_lt_mul_of_pos_left a (wt_pos (hp.omit i) k A.card)⟩

theorem window_limit {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (s : ℕ) :
    Tendsto (fun k => window s k q) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (s:ℝ)*(1/(q*(1-q))))).div_atTop root_top)
    (Eventually.of_forall fun k => window_nonneg hq s k)
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact window_bound hq hk s

theorem dense_relaxed {n : ℕ} (hp : Parameters p) (h : Relaxed p t n P) :
    P ∈ closure {Q | Actual p t Q} := by
  let b : Fin r := ⟨0,by have := hp.rows; omega⟩
  choose y hy o u v w other using fun k => trim_relaxed hp h k b
  choose X a e using fun k => approximate_level hp (hy k) (o k) (u k)
  have d (k) : Admissible p t (X k) := actual_closure hp t (a k)
  obtain ⟨Q,hQ,f,m,g⟩ := (admissible_compact p t).tendsto_subseq (x := X) d
  have z : Q ∈ closure {R | Actual p t R} :=
    isClosed_closure.mem_of_tendsto g (Eventually.of_forall fun j => a (f j))
  have l : Q ≤ P := by
    intro k
    apply le_of_tendsto (tendsto_pi_nhds.mp g k)
    filter_upwards [m.tendsto_atTop.eventually (eventually_ge_atTop k)] with j hj
    exact h.law.earlier hp (d (f j)).law hj ((e (f j)).le.trans (v (f j)))
  have eq (i) : Q 0 i ∅ = P 0 i ∅ := by
    apply le_antisymm (l 0 i ∅)
    have G := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp g 0) i) ∅
    have H := le_of_tendsto_of_tendsto' ((tendsto_const_nhds (x := P 0 i ∅)).sub G)
      ((window_limit (hp.omit b) (n-1)).comp m.tendsto_atTop) (by
        intro j
        change P 0 i ∅ - X (f j) 0 i ∅ ≤ _
        rw [h.law.base (f j), (d (f j)).law.base (f j),e]
        exact w (f j) i)
    exact sub_nonpos.mp H
  rwa [h.law.rigid hp (show Admissible p t Q from hQ).law l eq] at z

theorem dense (hp : Parameters p) (h : Admissible p t P) :
    P ∈ closure {Q | Actual p t Q} :=
  dense_relaxed (n := r) hp ⟨h.cube,h.order,h.law,h.spareTest⟩

theorem limits (hp : Parameters p) (t : ℕ) (P : Data r) :
    Admissible p t P ↔ ∃ X : ℕ → Data r, (∀ n, Actual p t (X n)) ∧ Tendsto X atTop (𝓝 P) := by
  exact (show Admissible p t P ↔ P ∈ closure {Q | Actual p t Q} from
    ⟨dense hp,fun h => actual_closure hp t h⟩).trans mem_closure_iff_seq_limit
end Critical.Tree
