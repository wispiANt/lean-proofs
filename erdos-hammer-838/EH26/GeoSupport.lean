module

public import EH26.GeoLists

/-!
Support at each point of a cup or cap, and conversely the decomposition
of any convex sublist into a cup and a cap covering all its points.
-/

@[expose] public section
namespace EH26.Geo
open Erdos838.Geometry Erdos838.Extraction.Plane EH25.Geo.Cutting

variable {xs : List Point} {a b : Point} {d : Dir}

theorem Ordered.compare (h : Ordered xs) (ha : a ∈ xs) (hb : b ∈ xs) (ne : a ≠ b) :
    a.x < b.x ∨ b.x < a.x := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨f,g⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with rfl|u <;> rcases List.mem_cons.mp hb with rfl|v
    · contradiction
    · exact .inl (f b v)
    · exact .inr (f a u)
    · exact ih g u v

def height : Dir → Point → Rat
  | .cup, p => p.y
  | .cap, p => -p.y

def slant (d : Dir) (a b : Point) := (height d b - height d a)/(b.x-a.x)

theorem slant_lt {c : Point} (t : Turns d (slope a b) (slope b c)) :
    slant d a b < slant d b c := by
  cases d with
  | cup => exact t
  | cap =>
    have e (p q : Point) : slant .cap p q = -slope p q := by
      simp only [slant,height,slope,Rat.div_def]
      grind
    rw [e,e]
    unfold Turns at t
    grind

def residual (d : Dir) (t : Rat) (p q : Point) : Rat :=
  height d q - height d p - t * (q.x-p.x)

/-- At every point of either chain there is an affine function vanishing
there and strictly positive on every other point, including at endpoints. -/
theorem support (h : Ordered xs) (t : Homogeneous xs d) {p} (hp : p ∈ xs) :
    ∃ f, Affine f ∧ f p = 0 ∧ ∀ q, Others xs p q → 0 < f q := by
  let L := (xs.filter (fun q => decide (q.x < p.x))).map (fun q => slant d q p)
  let U := (xs.filter (fun q => decide (p.x < q.x))).map (slant d p)
  have lt : ∀ l ∈ L, ∀ u ∈ U, l < u := by
    intro l hl u hu
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hu
    simp only [List.mem_filter,decide_eq_true_eq] at ha hb
    exact slant_lt (t a ha.1 p hp b hb.1 ha.2 hb.2)
  obtain ⟨m,lo,hi,_⟩ := EH25.Geo.Separation.gap L U [] lt
  refine ⟨residual d m p,?_,by unfold residual; grind,?_⟩
  · intro z a b
    cases d <;> simp only [residual,height,mix] <;> grind
  · rintro q ⟨hq,ne⟩
    rcases h.compare hq hp ne with l|u
    · have w := lo (slant d q p) (List.mem_map.mpr
        ⟨q,List.mem_filter.mpr ⟨hq,decide_eq_true l⟩,rfl⟩)
      have := (Rat.div_lt_iff (show 0 < p.x-q.x by grind)).mp w
      unfold residual
      grind
    · have w := hi (slant d p q) (List.mem_map.mpr
        ⟨q,List.mem_filter.mpr ⟨hq,decide_eq_true u⟩,rfl⟩)
      have := (Rat.lt_div_iff (show 0 < q.x-p.x by grind)).mp w
      unfold residual
      grind

theorem chain_extreme (h : Ordered xs) (t : Homogeneous xs d) : Minimal xs := by
  intro p hp bad
  obtain ⟨f,aff,z,s⟩ := support h t hp
  have := positive aff s p bad
  grind

/-- A leftmost vertex may be placed in both chains, so both are nonempty
even if all interior vertices happen to lie on the same side. -/
theorem decompose (h : Ordered xs) (ne : xs ≠ []) (v : Minimal xs) :
    ∃ u ∈ chains xs .cup, ∃ w ∈ chains xs .cap,
      ∀ p, p ∈ xs ↔ p ∈ u ∨ p ∈ w := by
  classical
  obtain ⟨x,hx,first⟩ : ∃ x ∈ xs, ∀ a ∈ xs, ¬a.x < x.x := by
    cases xs with
    | nil => contradiction
    | cons x xs =>
      refine ⟨x,by simp,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · grind
      have := (List.pairwise_cons.mp h).1 a ha
      grind
  let u := xs.filter (fun p => decide (p = x ∨ Above xs p))
  let w := xs.filter (fun p => decide (p = x ∨ ¬Above xs p))
  have xu : x ∈ u := by simp [u,hx]
  have xw : x ∈ w := by simp [w,hx]
  have su : u.Sublist xs := List.filter_sublist
  have sw : w.Sublist xs := List.filter_sublist
  refine ⟨u,mem_chains.mpr ⟨su,by intro e; simp [e] at xu,?_⟩,
    w,mem_chains.mpr ⟨sw,by intro e; simp [e] at xw,?_⟩,?_⟩
  · intro a ha p hp b hb l r
    have np : p ≠ x := fun e => first a (su.subset ha) (e ▸ l)
    have up := (of_decide_eq_true (List.mem_filter.mp hp).2).resolve_left np
    obtain ⟨z,hz,eq,detz⟩ := bridge (su.subset ha) (su.subset hb) l r
    have lt := (vertical v (su.subset hp) hz eq).1 up
    apply (turn_iff l r .cup).mpr
    rw [signed,detz]
    exact Rat.mul_pos (by grind) (by grind)
  · intro a ha p hp b hb l r
    have np : p ≠ x := fun e => first a (sw.subset ha) (e ▸ l)
    have down := (of_decide_eq_true (List.mem_filter.mp hp).2).resolve_left np
    obtain ⟨z,hz,eq,detz⟩ := bridge (sw.subset ha) (sw.subset hb) l r
    have lt := (vertical v (sw.subset hp) hz eq).2 down
    apply (turn_iff l r .cap).mpr
    rw [signed,detz]
    have := Rat.mul_pos (show 0 < b.x-a.x by grind) (show 0 < p.y-z.y by grind)
    grind
  · intro p
    simp only [u,w,List.mem_filter,decide_eq_true_eq]
    grind

end EH26.Geo
