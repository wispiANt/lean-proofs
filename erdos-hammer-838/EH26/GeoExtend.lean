module

public import EH26.GeoSupport

/-! Joining one edge onto a homogeneous chain using slopes at an endpoint. -/

@[expose] public section
namespace EH26.Geo
open Erdos838.Geometry Erdos838.Extraction.Plane EH25.Geo.Cutting

variable {xs ys : List Point} {a b c p q r : Point}

theorem ordered_sublist (hx : Ordered xs) (hy : Ordered ys) (sub : ys ⊆ xs) :
    ys.Sublist xs := by
  induction xs generalizing ys with
  | nil => simp [List.eq_nil_of_subset_nil sub]
  | cons x xs ih =>
    obtain ⟨left,ord⟩ := List.pairwise_cons.mp hx
    by_cases e : x ∈ ys
    · cases ys with
      | nil => simp
      | cons y ys =>
        obtain ⟨ly,oy⟩ := List.pairwise_cons.mp hy
        have eq : y = x := by
          apply Classical.byContradiction
          intro ne
          have a := left y ((List.mem_cons.mp (sub List.mem_cons_self)).resolve_left ne)
          have b := ly x ((List.mem_cons.mp e).resolve_left (Ne.symm ne))
          grind
        subst y
        refine (ih ord oy ?_).cons_cons x
        intro z hz
        have l := ly z hz
        exact (List.mem_cons.mp (sub (List.mem_cons_of_mem _ hz))).resolve_left
          (fun h => (Rat.ne_of_lt l) (congrArg Point.x h.symm))
    · refine (ih ord hy ?_).cons x
      intro z hz
      exact (List.mem_cons.mp (sub hz)).resolve_left (fun h => e (h ▸ hz))

theorem chord (ab : a.x < b.x) (bc : b.x < c.x) (t : slope a b < slope b c) :
    slope a b < slope a c ∧ slope a c < slope b c := by
  have ac : 0 < c.x-a.x := by grind
  have eq := Rat.div_mul_cancel (a:=b.y-a.y) (Rat.ne_of_gt (show 0 < b.x-a.x by grind))
  have eq' := Rat.div_mul_cancel (a:=c.y-b.y) (Rat.ne_of_gt (show 0 < c.x-b.x by grind))
  unfold slope at *
  constructor
  · apply (Rat.lt_div_iff ac).mpr
    have := (Rat.lt_div_iff (show 0 < c.x-b.x by grind)).mp t
    grind
  · apply (Rat.div_lt_iff ac).mpr
    have := (Rat.div_lt_iff (show 0 < b.x-a.x by grind)).mp t
    grind

theorem chord_rev (ab : a.x < b.x) (bc : b.x < c.x) (t : slope b c < slope a b) :
    slope b c < slope a c ∧ slope a c < slope a b := by
  have ac : 0 < c.x-a.x := by grind
  have eq := Rat.div_mul_cancel (a:=b.y-a.y) (Rat.ne_of_gt (show 0 < b.x-a.x by grind))
  have eq' := Rat.div_mul_cancel (a:=c.y-b.y) (Rat.ne_of_gt (show 0 < c.x-b.x by grind))
  unfold slope at *
  constructor
  · apply (Rat.lt_div_iff ac).mpr
    have := (Rat.lt_div_iff (show 0 < b.x-a.x by grind)).mp t
    grind
  · apply (Rat.div_lt_iff ac).mpr
    have := (Rat.div_lt_iff (show 0 < c.x-b.x by grind)).mp t
    grind

def Last (xs : List Point) (p : Point) := p ∈ xs ∧ ∀ x ∈ xs, x ≠ p → x.x < p.x
def First (xs : List Point) (p : Point) := p ∈ xs ∧ ∀ x ∈ xs, x ≠ p → p.x < x.x

theorem Last.lt (l : Last xs p) (pr : p.x < r.x) (a) (ha : a ∈ xs) : a.x < r.x := by
  by_cases e : a = p
  · exact e ▸ pr
  have := l.2 a ha e
  grind

theorem First.lt (l : First xs p) (qp : q.x < p.x) (a) (ha : a ∈ xs) : q.x < a.x := by
  by_cases e : a = p
  · exact e ▸ qp
  have := l.2 a ha e
  grind

theorem extend_cup (h : Homogeneous xs .cup) (l : Last xs p) (pr : p.x < r.x)
    (turn : ∀ q ∈ xs, q.x < p.x → slope q p < slope p r) :
    Homogeneous (xs ++ [r]) .cup := by
  intro a ha b hb c hc ab bc
  simp only [List.mem_append,List.mem_singleton] at ha hb hc
  have cr : c.x ≤ r.x := hc.elim (fun e => Rat.le_of_lt (l.lt pr c e)) (by intro e; grind)
  have ha' := ha.resolve_right (by grind)
  have hb' := hb.resolve_right (by grind)
  rcases hc with hc|rfl
  · exact h a ha' b hb' c hc ab bc
  unfold Turns
  by_cases e : b = p
  · subst b; exact turn a ha' ab
  have bp := l.2 _ hb' e
  have x : slope a b < slope b p := h a ha' b hb' p l.1 ab bp
  have y := (chord bp pr (turn b hb' bp)).1
  grind

theorem extend_cap (h : Homogeneous ys .cap) (l : First ys p) (qp : q.x < p.x)
    (turn : ∀ r ∈ ys, p.x < r.x → slope p r < slope q p) :
    Homogeneous (q :: ys) .cap := by
  intro a ha b hb c hc ab bc
  simp only [List.mem_cons] at ha hb hc
  have qa : q.x ≤ a.x := ha.elim (by intro e; grind) (fun e => Rat.le_of_lt (l.lt qp a e))
  have hb' := hb.resolve_left (by grind)
  have hc' := hc.resolve_left (by grind)
  rcases ha with rfl|ha
  · unfold Turns
    by_cases e : b = p
    · subst b; exact turn c hc' bc
    have pb := l.2 _ hb' e
    have x : slope b c < slope p b := h p l.1 b hb' c hc' pb bc
    have y := (chord_rev qp pb (turn b hb' pb)).1
    grind
  · exact h a ha b hb' c hc' ab bc

end EH26.Geo
