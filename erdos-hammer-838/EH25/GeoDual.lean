module

public import EH25.GeoSeparation
public import EH25.GeoWeights

/-!
Duality gives at most 2(n+1)^2 representative proper lines. Two
charts suffice and orientation is irrelevant for strict splitting.
-/

@[expose] public section
namespace EH25.Geo.Cutting
open Erdos838.Geometry

theorem reps (fs : List Line) (V : Region) :
    ∃ ps : List Point, ps.length = cells fs V ∧ Strict fs ps ∧ (∀ x ∈ ps, V x) ∧
      ∀ x, V x → (∀ f ∈ fs, f.val x ≠ 0) → ∃ y ∈ ps, ∀ f ∈ fs, side f x = side f y := by
  classical
  induction fs generalizing V with
  | nil =>
    rw [cells]
    split
    · rename_i h
      obtain ⟨x,hx⟩ := h
      exact ⟨[x],by simp [Strict,hx]⟩
    · rename_i h
      exact ⟨[],by simp [Strict];grind⟩
  | cons f fs ih =>
    obtain ⟨us,a,b,c,d⟩ := ih (pos f V)
    obtain ⟨vs,e,g,h,k⟩ := ih (neg f V)
    refine ⟨us++vs,by rw [List.length_append,cells,a,e],?_,?_,?_⟩
    · intro l hl x hx
      rcases List.mem_cons.mp hl with rfl|hf
      · rcases List.mem_append.mp hx with r|r
        · exact Rat.ne_of_gt (c x r).2
        · exact Rat.ne_of_lt (h x r).2
      · rcases List.mem_append.mp hx with r|r
        · exact b l hf x r
        · exact g l hf x r
    · intro x hx
      rcases List.mem_append.mp hx with r|r
      · exact (c x r).1
      · exact (h x r).1
    · intro x hx t
      have nz := t f (by simp)
      have tt : ∀ l ∈ fs, Line.val l x ≠ 0 := fun l hl => t l (by simp [hl])
      by_cases u : 0 < f.val x
      · obtain ⟨y,hy,s⟩ := d x ⟨hx,u⟩ tt
        refine ⟨y,List.mem_append_left _ hy,?_⟩
        intro l hl
        rcases List.mem_cons.mp hl with rfl|hf
        · simp [side,u,(c y hy).2]
        · exact s l hf
      · obtain ⟨y,hy,s⟩ := k x ⟨hx,by grind⟩ tt
        refine ⟨y,List.mem_append_right _ hy,?_⟩
        intro l hl
        rcases List.mem_cons.mp hl with rfl|hf
        · have r := (h y hy).2
          unfold side
          have n : ¬(0:Rat) < _ := Rat.not_lt.mpr (Rat.le_of_lt r)
          simp [u,n]
        · exact s l hf

def dual (flip : Bool) (x : Point) : Line :=
  if flip then ⟨x.y,1,x.x,.inr (by decide)⟩
  else ⟨x.x,1,x.y,.inr (by decide)⟩

def primal (flip : Bool) (u : Point) : Line :=
  if flip then ⟨1,u.x,u.y,.inl (by decide)⟩
  else ⟨u.x,1,u.y,.inr (by decide)⟩

theorem evaluate (flip : Bool) (x u : Point) :
    (dual flip x).val u = (primal flip u).val x := by
  cases flip <;> simp only [dual,primal,Line.val,Bool.false_eq_true,if_false,if_true] <;> grind

theorem chart (f : Line) :
    ∃ (flip : Bool) (u : Point) (d : Rat), d ≠ 0 ∧ ∀ x, f.val x = d*(dual flip x).val u := by
  rcases f.proper with h|h
  · refine ⟨true,⟨f.b/f.a,f.c/f.a⟩,f.a,h,?_⟩
    intro x
    have := Rat.div_mul_cancel (a:=f.b) h
    have := Rat.div_mul_cancel (a:=f.c) h
    simp [dual,Line.val]
    grind
  · refine ⟨false,⟨f.a/f.b,f.c/f.b⟩,f.b,h,?_⟩
    intro x
    have := Rat.div_mul_cancel (a:=f.a) h
    have := Rat.div_mul_cancel (a:=f.c) h
    simp [dual,Line.val]
    grind

def Covers (xs : List Point) (fs : List Line) :=
  ∀ f : Line, (∀ x ∈ xs, f.val x ≠ 0) → ∃ g ∈ fs,
    ∀ ys : List Point, (∀ y ∈ ys, y ∈ xs) → cuts ys f → cuts ys g

private theorem opposite {u v d : Rat} (a : 0 < d*u) (b : d*v < 0) :
    (0 < u ∧ v < 0) ∨ (0 < v ∧ u < 0) := by
  rcases (Rat.le_total : 0 ≤ d ∨ d ≤ 0) with h|h
  · left
    constructor
    · apply Classical.byContradiction
      intro n
      have := Rat.mul_nonneg h (show 0 ≤ -u by grind)
      grind
    · apply Classical.byContradiction
      intro n
      have := Rat.mul_nonneg h (show 0 ≤ v by grind)
      grind
  · right
    have z : 0 ≤ -d := by grind
    constructor
    · apply Classical.byContradiction
      intro n
      have := Rat.mul_nonneg z (show 0 ≤ -v by grind)
      grind
    · apply Classical.byContradiction
      intro n
      have := Rat.mul_nonneg z (show 0 ≤ u by grind)
      grind

theorem representatives (xs : List Point) :
    ∃ fs : List Line, fs ≠ [] ∧ fs.length ≤ 2*((xs.length+1)*(xs.length+1)) ∧
      Strict fs xs ∧ Covers xs fs := by
  let V : Region := fun _ => True
  have cv : Convex V := by intro _ _ _ _ _ _ _;trivial
  have get (i : Bool) : ∃ ps : List Point, ps.length ≤ (xs.length+1)*(xs.length+1) ∧
      Strict (ps.map (primal i)) xs ∧
      ∀ p, (∀ x ∈ xs, (dual i x).val p ≠ 0) → ∃ g ∈ ps.map (primal i),
        ∀ x ∈ xs, side (dual i x) p = side g x := by
    obtain ⟨ps,size,st,_,all⟩ := reps (xs.map (dual i)) V
    have count := plane_count (xs.map (dual i)) cv
    rw [List.length_map] at count
    refine ⟨ps,by rw [size];exact count,?_,?_⟩
    · intro f hf x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hf
      rw [← evaluate]
      exact st _ (List.mem_map.mpr ⟨x,hx,rfl⟩) y hy
    · intro p strict
      obtain ⟨q,hq,e⟩ := all p trivial (by
        intro f hf
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
        exact strict x hx)
      refine ⟨primal i q,List.mem_map.mpr ⟨q,hq,rfl⟩,?_⟩
      intro x hx
      rw [e _ (List.mem_map.mpr ⟨x,hx,rfl⟩)]
      unfold side
      rw [evaluate]
  obtain ⟨ps,p,st,one⟩ := get true
  obtain ⟨qs,q,su,two⟩ := get false
  let fs := ps.map (primal true) ++ qs.map (primal false)
  have strict : Strict fs xs := by
    intro f hf
    rcases List.mem_append.mp hf with h|h
    · exact st f h
    · exact su f h
  have all (i : Bool) (u : Point) (s : ∀ x ∈ xs, (dual i x).val u ≠ 0) :
      ∃ g ∈ fs, ∀ x ∈ xs, side (dual i x) u = side g x := by
    cases i
    · obtain ⟨g,h,k⟩ := two u s
      exact ⟨g,List.mem_append_right _ h,k⟩
    · obtain ⟨g,h,k⟩ := one u s
      exact ⟨g,List.mem_append_left _ h,k⟩
  have cover : Covers xs fs := by
    intro f hf
    obtain ⟨i,u,d,_,val⟩ := chart f
    obtain ⟨g,hg,e⟩ := all i u (by
      intro x hx n
      apply hf x hx
      rw [val,n,Rat.mul_zero])
    refine ⟨g,hg,?_⟩
    intro ys sub cut
    obtain ⟨⟨x,hx,a⟩,⟨y,hy,b⟩⟩ := (cut_iff ys f).mp cut
    rw [val] at a b
    have lift (x y : Point) (hx : x ∈ ys) (hy : y ∈ ys)
        (a : 0 < (dual i x).val u) (b : (dual i y).val u < 0) : cuts ys g := by
      have ex := e x (sub x hx)
      have ey := e y (sub y hy)
      unfold side at ex ey
      have nz := strict g hg y (sub y hy)
      apply (cut_iff ys g).mpr
      exact ⟨⟨x,hx,by grind⟩,⟨y,hy,by grind⟩⟩
    rcases opposite a b with ⟨m,n⟩|⟨m,n⟩
    · exact lift x y hx hy m n
    · exact lift y x hy hx m n
  have ne : fs ≠ [] := by
    obtain ⟨t,_,below,_⟩ := EH25.Geo.Separation.gap [] (xs.map Point.x) [] (by simp)
    let f : Line := ⟨1,0,-t,.inl (by decide)⟩
    obtain ⟨g,hg,_⟩ := cover f (by
      intro x hx
      have lt := below x.x (List.mem_map.mpr ⟨x,hx,rfl⟩)
      unfold f Line.val
      grind)
    intro empty
    rw [empty] at hg
    contradiction
  exact ⟨fs,ne,by unfold fs;rw [List.length_append,List.length_map,List.length_map];omega,
    strict,cover⟩

end EH25.Geo.Cutting
