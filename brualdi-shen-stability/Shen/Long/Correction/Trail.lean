module

public import Shen.Skew
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace BrualdiShen.Correction
open Finset

variable {E V : Type*} [DecidableEq E] [DecidableEq V]

/-- Signed vertices are oriented pairs in the application. Reversing the
orientation negates the sign. Edge names distinguish parallel occurrences. -/
structure Graph (E V : Type*) where
  rev : V → V
  inv : Function.Involutive rev
  free : ∀ v, rev v ≠ v
  left : E → V
  right : E → V

namespace Graph

variable (G : Graph E V)

def hit (v w : V) : ℤ := if v = w then 1 else 0

def unit (v w : V) : ℤ := hit v w - hit (G.rev v) w

def load (s : Finset E) (v : V) : ℤ :=
  ∑ e ∈ s, (hit (G.left e) v + hit (G.right e) v)

def skew (s : Finset E) (v : V) : ℤ := G.load s v - G.load s (G.rev v)

def Reduced (s : Finset E) : Prop :=
  ∀ t ⊆ s, (∀ v, G.skew t v = 0) → t = ∅

theorem skew_diff {a b : Finset E} (h : b ⊆ a) (v : V) :
    G.skew (a \ b) v = G.skew a v - G.skew b v := by
  simp only [skew, load, sum_sdiff_eq_sub h]
  omega

theorem reduce (a : Finset E) :
    ∃ s ⊆ a, G.Reduced s ∧ ∀ v, G.skew s v = G.skew a v := by
  classical
  let F := a.powerset.filter fun t => ∀ v, G.skew t v = G.skew a v
  have ha : a ∈ F := by simp [F]
  obtain ⟨s, hs, least⟩ := F.exists_min_image card ⟨a, ha⟩
  obtain ⟨hsa, he⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp hsa
  refine ⟨s, sub, ?_, he⟩
  intro t ht hz
  have hu : s \ t ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans sub), fun v => ?_⟩
    rw [G.skew_diff ht, hz, sub_zero, he]
  have h := least _ hu
  rw [card_sdiff_of_subset ht] at h
  have := card_le_card ht
  exact card_eq_zero.mp (by omega)

theorem unique_prefix {s a b : Finset E} (h : G.Reduced s) (hab : a ⊆ b)
    (hb : b ⊆ s) (he : ∀ v, G.skew a v = G.skew b v) : a = b := by
  have hz := h (b \ a) (sdiff_subset.trans hb) (fun v => by
    rw [G.skew_diff hab, he, sub_self])
  exact Subset.antisymm hab (sdiff_eq_empty_iff_subset.mp hz)

omit [DecidableEq E] in
theorem unit_rev (v w : V) : G.unit (G.rev v) w = -G.unit v w := by
  simp [unit, G.inv v]

omit [DecidableEq E] in
theorem hit_rev (v w : V) : hit v (G.rev w) = hit (G.rev v) w := by
  have h : v = G.rev w ↔ G.rev v = w :=
    ⟨fun e => by rw [e, G.inv], fun e => by rw [← e, G.inv]⟩
  simp [hit, h]

def Ends (s : Finset E) (p q : V) : Prop :=
  ∀ v, G.skew s v = G.unit p v + G.unit q v

/-- Departures and arrivals are recorded separately, so revisiting a
vertex with reversed sign is allowed. -/
structure Trail (s : Finset E) (p q : V) (out inc : Finset V) : Prop where
  ends : G.Ends s p q
  dep : ∀ v ∈ out, ∃ a ⊂ s, G.Ends a p (G.rev v)
  arr : ∀ v ∈ inc, ∃ a ⊆ s, G.Ends a p v
  visits : ∀ v, G.load s v = (if v ∈ out then 1 else 0) + (if v ∈ inc then 1 else 0)

omit [DecidableEq E] in
theorem start (p : V) : G.Trail ∅ p (G.rev p) ∅ ∅ := by
  refine ⟨fun v => ?_, by simp, by simp, fun v => by simp [load]⟩
  simp [skew, load, G.unit_rev]

theorem extend {s : Finset E} {p q r : V} {out inc : Finset V}
    (ht : G.Trail s p q out inc) {e : E} (he : e ∉ s)
    (hedge : (G.left e = G.rev q ∧ G.right e = r) ∨
      (G.right e = G.rev q ∧ G.left e = r))
    (hr : G.Reduced (insert e s)) :
    G.Trail (insert e s) p r (insert (G.rev q) out) (insert r inc) := by
  have hl (v : V) : G.load (insert e s) v =
      hit (G.rev q) v + hit r v + G.load s v := by
    rw [load, sum_insert he]
    rcases hedge with ⟨a,b⟩ | ⟨b,a⟩ <;> rw [a,b] <;> unfold load <;> omega
  have hn : G.Ends (insert e s) p r := by
    intro v
    rw [skew, hl, hl, G.hit_rev, G.hit_rev]
    have h := ht.ends v
    unfold skew unit at *
    rw [G.inv]
    omega
  have sub := subset_insert e s
  have hd : G.rev q ∉ out := by
    intro h
    obtain ⟨a, ha, hx⟩ := ht.dep _ h
    rw [G.inv] at hx
    exact ha.2 (G.unique_prefix hr ha.1 sub (fun v => (hx v).trans (ht.ends v).symm)).ge
  have hi : r ∉ inc := by
    intro h
    obtain ⟨a, ha, hx⟩ := ht.arr _ h
    have heq := G.unique_prefix hr (ha.trans sub) (Subset.refl _) (fun v =>
      (hx v).trans (hn v).symm)
    exact he (ha (heq.symm ▸ mem_insert_self e s))
  refine ⟨hn, ?_, ?_, ?_⟩
  · intro v hv
    rcases mem_insert.mp hv with rfl | h
    · exact ⟨s, ssubset_insert he, by rw [G.inv]; exact ht.ends⟩
    obtain ⟨a,ha,hx⟩ := ht.dep v h
    exact ⟨a, ha.trans (ssubset_insert he), hx⟩
  · intro v hv
    rcases mem_insert.mp hv with rfl | h
    · exact ⟨_, Subset.refl _, hn⟩
    obtain ⟨a,ha,hx⟩ := ht.arr v h
    exact ⟨a, ha.trans sub, hx⟩
  · intro v
    rw [hl, ht.visits]
    have upd (a : V) (b : Finset V) (h : a ∉ b) :
        (if v ∈ insert a b then (1 : ℤ) else 0) = hit a v + (if v ∈ b then 1 else 0) := by
      by_cases k : a = v
      · subst v; simp [hit, h]
      · simp [hit, k, Ne.symm k]
    rw [upd _ _ hd, upd _ _ hi]
    omega

/-- The chronology of a walk, retaining its distinct occurrence labels.
The empty walk is based just before departure at p. -/
inductive Walk (p : V) : Finset E → V → Prop
  | nil : Walk p ∅ (G.rev p)
  | step {s : Finset E} {e : E} {q r : V} (prev : Walk p s q) (fresh : e ∉ s)
      (edge : (G.left e = G.rev q ∧ G.right e = r) ∨
        (G.right e = G.rev q ∧ G.left e = r)) : Walk p (insert e s) r

theorem visits {s : Finset E} {p q : V} (hw : G.Walk p s q) (hr : G.Reduced s) :
    ∃ out inc, G.Trail s p q out inc := by
  induction hw with
  | nil => exact ⟨_, _, G.start p⟩
  | step _ hf he ih =>
    obtain ⟨_, _, ht⟩ := ih (fun t hs => hr t (hs.trans (subset_insert _ _)))
    exact ⟨_, _, G.extend ht hf he hr⟩

omit [DecidableEq E] in
theorem load_nonneg (a : Finset E) (v : V) : 0 ≤ G.load a v := by
  unfold load
  apply sum_nonneg
  intro e _
  unfold hit
  split_ifs <;> omega

/-- Follow any unused opposite incidence until none remains. -/
theorem maximal (a : Finset E) (p : V) :
    ∃ s ⊆ a, ∃ q, G.Walk p s q ∧ 0 ≤ G.skew (a \ s) q := by
  classical
  let F := a.powerset.filter fun t => ∃ q, G.Walk p t q
  have ha : ∅ ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), _, Walk.nil⟩
  obtain ⟨s, hs, most⟩ := F.exists_max_image card ⟨∅, ha⟩
  obtain ⟨hsa,q,hw⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp hsa
  refine ⟨s, sub, q, hw, ?_⟩
  have hl : G.load (a \ s) (G.rev q) = 0 := by
    apply sum_eq_zero
    intro e he
    obtain ⟨hea, hes⟩ := mem_sdiff.mp he
    have h : ¬ ∃ r, G.Walk p (insert e s) r := by
      intro hr
      have hi := most (insert e s) (mem_filter.mpr
        ⟨mem_powerset.mpr (insert_subset hea sub), hr⟩)
      rw [card_insert_of_notMem hes] at hi
      omega
    have h₁ : G.left e ≠ G.rev q := fun eq =>
      h ⟨_, Walk.step hw hes (.inl ⟨eq,rfl⟩)⟩
    have h₂ : G.right e ≠ G.rev q := fun eq =>
      h ⟨_, Walk.step hw hes (.inr ⟨eq,rfl⟩)⟩
    simp [hit, h₁, h₂]
  rw [skew, hl, sub_zero]
  exact G.load_nonneg _ _

variable [Fintype V]

/-- One contribution per reversal orbit. -/
def norm (s : Finset E) : ℤ := ∑ v, max (G.skew s v) 0

omit [DecidableEq E] in
theorem drop_unit {f : V → ℤ} (anti : ∀ v, f (G.rev v) = -f v)
    {p : V} (hp : 0 < f p) :
    ∑ v, max (f v - G.unit p v) 0 = (∑ v, max (f v) 0) - 1 := by
  have he (v : V) : max (f v - G.unit p v) 0 = max (f v) 0 - hit p v := by
    by_cases h : p = v
    · subst v
      simp [unit, hit, G.free]
      omega
    by_cases k : G.rev p = v
    · subst v
      simp [unit, hit, h, anti]
      omega
    simp [unit, hit, h, k]
  simp_rw [he]
  rw [sum_sub_distrib]
  simp [hit]

omit [DecidableEq E] [Fintype V] in
theorem skew_rev (s : Finset E) (v : V) : G.skew s (G.rev v) = -G.skew s v := by
  simp [skew, G.inv v]

theorem peel {a : Finset E} (hr : G.Reduced a) (ha : a ≠ ∅) :
    ∃ s ⊆ a, ∃ p q, G.Walk p s q ∧ G.norm (a \ s) = G.norm a - 2 := by
  have h : ∃ p, 0 < G.skew a p := by
    by_contra! hn
    apply ha
    apply hr a (Subset.refl _)
    intro v
    have h₁ := hn v
    have h₂ := hn (G.rev v)
    rw [G.skew_rev] at h₂
    omega
  obtain ⟨p,hp⟩ := h
  obtain ⟨s,hs,q,hw,hq⟩ := G.maximal a p
  obtain ⟨_,_,ht⟩ := G.visits hw (fun t h => hr t (h.trans hs))
  refine ⟨s, hs, p, q, hw, ?_⟩
  let f := fun v => G.skew a v - G.unit p v
  have he (v : V) : G.skew (a \ s) v = f v - G.unit q v := by
    rw [G.skew_diff hs, ht.ends]
    unfold f
    omega
  have anti (v : V) : f (G.rev v) = -f v := by
    unfold f unit
    rw [G.skew_rev, G.hit_rev, G.hit_rev, G.inv]
    omega
  rw [he, show G.unit q q = 1 by simp [unit,hit,G.free]] at hq
  unfold norm
  simp_rw [he]
  rw [G.drop_unit anti (show 0 < f q by omega)]
  unfold f
  rw [G.drop_unit (G.skew_rev a) hp]
  omega

/-- A decomposition into disjoint open walks with the exact number of
pieces. Each piece comes with its own arrival and departure bounds. -/
inductive Pieces : Finset E → ℕ → Prop
  | nil : Pieces ∅ 0
  | cons {s t : Finset E} {p q : V} {out inc : Finset V} {k : ℕ}
      (disj : Disjoint s t) (walk : G.Walk p s q) (openEnds : q ≠ G.rev p)
      (counts : G.Trail s p q out inc) (rest : Pieces t k) : Pieces (s ∪ t) (k+1)

theorem decompose (a : Finset E) (hr : G.Reduced a) :
    ∃ k, G.Pieces a k ∧ G.norm a = 2 * k := by
  induction a using Finset.strongInductionOn with
  | _ a ih =>
    by_cases ha : a = ∅
    · subst a
      exact ⟨0, Pieces.nil, by simp [norm, skew, load]⟩
    obtain ⟨s,hs,p,q,hw,hz⟩ := G.peel hr ha
    have hn : s ≠ ∅ := by
      rintro rfl
      rw [sdiff_empty] at hz
      omega
    have hs' : G.Reduced s := fun t h => hr t (h.trans hs)
    obtain ⟨_,_,ht⟩ := G.visits hw hs'
    have hop : q ≠ G.rev p := by
      rintro rfl
      exact hn (hs' s (Subset.refl _) (fun v => by rw [ht.ends, G.unit_rev]; omega))
    have hlt : a \ s ⊂ a := by
      refine ⟨sdiff_subset, fun h => ?_⟩
      obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr hn
      exact (mem_sdiff.mp (h (hs he))).2 he
    obtain ⟨k,hk,he⟩ := ih _ hlt (fun t h => hr t (h.trans hlt.1))
    refine ⟨k+1, ?_, by omega⟩
    have hdis : Disjoint s (a \ s) :=
      disjoint_left.mpr fun _ he h => (mem_sdiff.mp h).2 he
    have h := Pieces.cons hdis hw hop ht hk
    rwa [union_sdiff_of_subset hs] at h

omit [Fintype V] in
theorem load_bound {a : Finset E} {k : ℕ} (h : G.Pieces a k) (v : V) :
    G.load a v ≤ 2 * k := by
  induction h with
  | nil => simp [load]
  | cons hd _ _ ht _ ih =>
    rw [(show ∀ s t, Disjoint s t → G.load (s ∪ t) v = G.load s v + G.load t v from
      fun _ _ h => sum_union h) _ _ hd, ht.visits]
    split_ifs <;> omega

/-- Selection bound used in the crossing estimate. Each orientation of
each row pair is charged at most the full internal norm, independently. -/
theorem select (a : Finset E) :
    ∃ s ⊆ a, (∀ v, G.skew s v = G.skew a v) ∧ ∀ v, G.load s v ≤ G.norm a := by
  obtain ⟨s,hs,hr,he⟩ := G.reduce a
  obtain ⟨k,hk,hz⟩ := G.decompose s hr
  refine ⟨s, hs, he, fun v => ?_⟩
  have h : G.norm s = G.norm a := by simp only [norm,he]
  rw [← h,hz]
  exact G.load_bound hk v

end Graph
end BrualdiShen.Correction
