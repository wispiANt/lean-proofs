module

public import EH26.GeoExtend

/-!
A finite cup-cap lemma by partitioning on endpoints of longest cups.
We use the coarser power of two bound, sufficient for positivity.
-/

@[expose] public section
namespace EH26.Geo
open Erdos838.Geometry EH25.Geo.Cutting

variable {xs ys : List Point} {a b : Nat} {p : Point}

theorem maximum {α : Type} (l : List α) (f : α → Rat) (ne : l ≠ []) :
    ∃ x ∈ l, ∀ y ∈ l, f y ≤ f x := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    by_cases e : t = []
    · exact ⟨a,by simp,by simp [e,Rat.le_refl]⟩
    obtain ⟨x,hx,r⟩ := ih e
    rcases (Rat.le_total : f a ≤ f x ∨ f x ≤ f a) with le|le
    · refine ⟨x,by simp [hx],?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|u
      · exact le
      · exact r y u
    · refine ⟨a,by simp,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|u
      · exact Rat.le_refl
      · exact Rat.le_trans (r y u) le

theorem has_last (h : Ordered xs) (ne : xs ≠ []) : ∃ p, Last xs p := by
  obtain ⟨x,m,g⟩ := maximum xs Point.x ne
  refine ⟨x,m,?_⟩
  intro y hy e
  exact (h.compare hy m e).resolve_right (Rat.not_lt.mpr (g y hy))

theorem has_first (h : Ordered xs) (ne : xs ≠ []) : ∃ p, First xs p := by
  cases xs with
  | nil => contradiction
  | cons a t =>
    refine ⟨a,by simp,?_⟩
    intro y hy e
    exact (List.pairwise_cons.mp h).1 y ((List.mem_cons.mp hy).resolve_left e)

theorem more_than_one {α : Type} {l : List α} (nd : l.Nodup) (n : 2 ≤ l.length) (x : α) :
    ∃ y ∈ l, y ≠ x := by
  cases l with
  | nil => simp at n
  | cons y t =>
    by_cases e : y = x
    · subst y
      obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil t (by intro e; simp [e] at n)
      exact ⟨z,by simp [hz],fun e => (List.nodup_cons.mp nd).1 (e ▸ hz)⟩
    exact ⟨y,by simp,e⟩

/-- A cap cannot start at the endpoint of a full cup if both chains
have already exhausted their respective budgets. -/
theorem cannot_meet (v : Valid xs) (cu : Budget xs .cup a) (ca : Budget xs .cap b)
    {u w : List Point} (s : u.Sublist xs) (t : w.Sublist xs)
    (hu : Homogeneous u .cup) (hw : Homogeneous w .cap)
    (eu : a ≤ u.length) (ew : b ≤ w.length) (ha : 2 ≤ a)
    (l : Last u p) (r : First w p) : False := by
  have ou := (v.sub s).order
  have ow := (v.sub t).order
  let prev := u.filter (fun x => decide (x.x < p.x))
  obtain ⟨x,hx,nx⟩ := more_than_one ou.nd (Nat.le_trans ha eu) p
  have mem : x ∈ prev := List.mem_filter.mpr ⟨hx,decide_eq_true (l.2 x hx nx)⟩
  obtain ⟨q,hq,top⟩ := maximum prev (fun q => slope q p) (by intro e; simp [e] at mem)
  obtain ⟨mq,ltq⟩ := List.mem_filter.mp hq
  have qp := of_decide_eq_true ltq
  by_cases e : ∃ y ∈ w, p.x < y.x ∧ slope q p < slope p y
  · obtain ⟨y,hy,py,larger⟩ := e
    have app := extend_cup hu l py (by
      intro z hz zp
      have h : slope z p ≤ slope q p := top z (List.mem_filter.mpr ⟨hz,decide_eq_true zp⟩)
      grind)
    have ord : Ordered (u ++ [y]) := List.pairwise_append.mpr
      ⟨ou,by simp,fun z hz k hk => by
        obtain rfl := List.mem_singleton.mp hk
        exact l.lt py z hz⟩
    have sub : u ++ [y] ⊆ xs := by
      intro z hz
      rcases List.mem_append.mp hz with m|m
      · exact s.subset m
      · obtain rfl := List.mem_singleton.mp m
        exact t.subset hy
    have bound := cu _ (ordered_sublist v.order ord sub) app
    simp only [List.length_append,List.length_cons,List.length_nil] at bound
    omega
  · have app := extend_cap hw r qp (by
      intro y hy py
      have ne := v.general _ (s.subset mq) _ (s.subset l.1) _ (t.subset hy) qp py
      have no : ¬slope q p < slope p y := fun h => e ⟨y,hy,py,h⟩
      grind)
    have ord : Ordered (q :: w) := List.pairwise_cons.mpr ⟨r.lt qp,ow⟩
    have sub : q :: w ⊆ xs := List.cons_subset.mpr ⟨s.subset mq,t.subset⟩
    have bound := ca _ (ordered_sublist v.order ord sub) app
    simp only [List.length_cons] at bound
    omega

def Reached (xs : List Point) (a : Nat) (p : Point) :=
  ∃ u, u.Sublist xs ∧ Homogeneous u .cup ∧ a ≤ u.length ∧ Last u p

theorem split_budget (v : Valid xs) (cu : Budget xs .cup a) (ca : Budget xs .cap b)
    (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ∃ u w : List Point, u.Sublist xs ∧ w.Sublist xs ∧ u.length+w.length = xs.length ∧
      Budget u .cup (a-1) ∧ Budget w .cap (b-1) := by
  classical
  let test := fun p => decide (Reached xs a p)
  let u := xs.filter (fun p => !test p)
  let w := xs.filter test
  have su : u.Sublist xs := List.filter_sublist
  have sw : w.Sublist xs := List.filter_sublist
  have total (l : List Point) :
      (l.filter fun p => !test p).length + (l.filter test).length = l.length := by
    induction l with
    | nil => rfl
    | cons x l ih => cases e : test x <;> simp [e] <;> omega
  refine ⟨u,w,su,sw,total xs,?_,?_⟩
  · intro z sz h
    by_cases le : a ≤ z.length
    · obtain ⟨p,l⟩ := has_last (v.sub (sz.trans su)).order (by intro e; simp [e] at le; omega)
      have no := (List.mem_filter.mp (sz.subset l.1)).2
      have yes : test p = true := decide_eq_true ⟨z,sz.trans su,h,le,l⟩
      simp [yes] at no
    omega
  · intro z sz h
    by_cases le : b ≤ z.length
    · obtain ⟨p,r⟩ := has_first (v.sub (sz.trans sw)).order (by intro e; simp [e] at le; omega)
      have m : Reached xs a p := of_decide_eq_true (List.mem_filter.mp (sz.subset r.1)).2
      obtain ⟨y,sy,hy,ly,l⟩ := m
      exact False.elim (cannot_meet v cu ca sy (sz.trans sw) hy h ly le ha l r)
    omega

private theorem tiny {d : Dir} (h : Budget xs d a) (ha : a < 2) : xs.length ≤ 1 := by
  match xs with
  | [] | [_] => simp
  | p::q::t =>
    have s : [p,q].Sublist (p::q::t) := ((List.nil_sublist t).cons_cons q).cons_cons p
    have u := h _ s (by
      intro x hx y hy z hz xy yz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy hz
      grind)
    simp at u
    omega

theorem cup_cap (v : Valid xs) (cu : Budget xs .cup a) (ca : Budget xs .cap b) :
    xs.length ≤ 2^(a+b) := by
  generalize e : a+b = k
  induction k using Nat.strongRecOn generalizing a b xs with
  | ind k ih =>
    have pos : 1 ≤ 2^k := Nat.pow_pos (by decide)
    by_cases ha : a < 2
    · exact Nat.le_trans (tiny cu ha) pos
    by_cases hb : b < 2
    · exact Nat.le_trans (tiny ca hb) pos
    obtain ⟨u,w,s,t,eq,l,r⟩ := split_budget v cu ca (by omega) (by omega)
    have x := ih (k-1) (by omega) (v.sub s) l
      (fun _ sub => ca _ (sub.trans s)) (by omega)
    have y := ih (k-1) (by omega) (v.sub t)
      (fun _ sub => cu _ (sub.trans t)) r (by omega)
    rw [show k = k-1+1 by omega,Nat.pow_succ]
    omega

end EH26.Geo
