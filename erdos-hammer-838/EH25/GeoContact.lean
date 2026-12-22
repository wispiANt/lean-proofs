module

public import EH25.GeoDual

/-!
From strict splitting by representatives to contact with arbitrary
lines, including closed hull boundaries. A translation in each direction
suffices. We charge entirely collinear packets to the label mass on the
line, so the inequality itself does not require general position.
-/

@[expose] public section
namespace EH25.Geo.Cutting
open Erdos838.Geometry
open Erdos838.Extraction.Plane
open Erdos838.Core

def reverseLine (f : Line) : Line :=
  ⟨-f.a,-f.b,-f.c,by rcases f.proper with h|h <;> grind⟩

theorem reverse_eval (f : Line) (x : Point) : (reverseLine f).val x = -f.val x := by
  unfold Line.val reverseLine;grind

theorem generic (xs : List Point) (f : Line) :
    ∃ g : Line, (∀ x ∈ xs, g.val x ≠ 0) ∧
      (∀ x ∈ xs, 0 < f.val x → 0 < g.val x) ∧
      (∀ x ∈ xs, f.val x ≤ 0 → g.val x < 0) := by
  let highs := (xs.map f.val).filter (fun t => decide (0 < t))
  obtain ⟨δ,p,q,_⟩ := EH25.Geo.Separation.gap [0] highs [] (by
    intro l hl u hu
    have e : l = 0 := by simpa using hl
    rw [e]
    exact of_decide_eq_true (List.mem_filter.mp hu).2)
  have pos := p 0 (by simp)
  let g := { f with c := f.c-δ }
  have val (x : Point) : g.val x = f.val x - δ := by unfold g Line.val;grind
  have small (x : Point) (hx : x ∈ xs) (h : 0 < f.val x) : 0 < g.val x := by
    have := q (f.val x) (List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨x,hx,rfl⟩,decide_eq_true h⟩)
    rw [val]
    grind
  have large (x : Point) (_ : x ∈ xs) (h : f.val x ≤ 0) : g.val x < 0 := by
    rw [val];grind
  refine ⟨g,?_,small,large⟩
  intro x hx
  by_cases h : 0 < f.val x
  · exact Rat.ne_of_gt (small x hx h)
  · exact Rat.ne_of_lt (large x hx (Rat.not_lt.mp h))

def Touch (ys : List Point) (f : Line) := ¬Avoids (fun x => x ∈ ys) f.val

theorem half (xs fs) (cover : Covers xs fs) (f : Line) :
    ∃ u ∈ fs, ∀ ys : List Point, (∀ y ∈ ys, y ∈ xs) → Touch ys f →
      (∃ y ∈ ys, 0 < f.val y) → cuts ys u := by
  obtain ⟨g,strict,hi,lo⟩ := generic xs f
  obtain ⟨u,hu,e⟩ := cover g strict
  refine ⟨u,hu,?_⟩
  intro ys sub touch pos
  obtain ⟨x,hx,xp⟩ := pos
  apply e ys sub
  apply (cut_iff ys g).mpr
  refine ⟨⟨x,hx,hi x (sub x hx) xp⟩,?_⟩
  apply Classical.byContradiction
  intro n
  apply touch
  intro z hz
  apply Rat.ne_of_gt
  apply positive f.affine _ z hz
  intro y hy
  apply Classical.byContradiction
  intro t
  exact n ⟨y,hy,lo y (sub y hy) (Rat.not_lt.mp t)⟩

def onMass (μ : Point → Rat) (f : Line) (x : Point) :=
  if f.val x = 0 then μ x else 0

open Classical in
noncomputable def charge (μ : Point → Rat) (f : Line) (ys : List Point) :=
  if Touch ys f then total ys μ else 0

theorem contact (xs fs) (cover : Covers xs fs) (μ : Point → Rat) (f : Line) (T : Rat)
    (ht : 0 ≤ T) (p : ∀ x ∈ xs, 0 ≤ μ x) :
    ∃ u ∈ fs, ∃ v ∈ fs, ∀ ps : List (List Point),
      (∀ ys ∈ ps, ∀ y ∈ ys, y ∈ xs) →
      (∀ ys ∈ ps, total ys μ ≤ 2*T) →
      total ps (charge μ f) ≤ total ps.flatten (onMass μ f) +
        2*T*((hits ps u:Rat)+(hits ps v:Rat)) := by
  classical
  obtain ⟨u,hu,up⟩ := half xs fs cover f
  obtain ⟨v,hv,down⟩ := half xs fs cover (reverseLine f)
  refine ⟨u,hu,v,hv,?_⟩
  intro ps sub light
  have one (ys : List Point) (hy : ys ∈ ps) :
      charge μ f ys ≤ total ys (onMass μ f) +
        2*T*((if cuts ys u then 1 else 0)+(if cuts ys v then 1 else 0)) := by
    have nn : 0 ≤ total ys (onMass μ f) := by
      apply total_nonneg
      intro x hx
      have := p x (sub ys hy x hx)
      unfold onMass
      split <;> grind
    have b := light ys hy
    unfold charge
    split
    · rename_i touch
      by_cases a : cuts ys u
      · rw [if_pos a]
        split <;> grind
      by_cases c : cuts ys v
      · rw [if_pos c,if_neg a];grind
      have z : total ys μ = total ys (onMass μ f) := by
        apply total_eq
        intro x hx
        have neg : ¬ 0 < f.val x := fun h => a (up ys (sub ys hy) touch ⟨x,hx,h⟩)
        have rev : Touch ys (reverseLine f) := by
          intro opposite
          apply touch
          intro y h e
          have d := opposite y h
          rw [reverse_eval,e] at d
          grind
        have pos : ¬ f.val x < 0 := fun h => c
          (down ys (sub ys hy) rev ⟨x,hx,by rw [reverse_eval];grind⟩)
        unfold onMass
        rw [if_pos (show f.val x = 0 by grind)]
      rw [z,if_neg a,if_neg c];grind
    · split <;> split <;> grind
  have est := total_le ps _ _ one
  rw [total_add,total_mul,total_add,indicator,indicator] at est
  have flatten (ts : List (List Point)) :
      total ts (fun ys => total ys (onMass μ f)) = total ts.flatten (onMass μ f) := by
    induction ts with
    | nil => rfl
    | cons ys ts ih => rw [total,List.flatten_cons,total_append,ih]
  rw [flatten] at est
  exact est

/-- Finite planar cutting. The only geometric budget on the labels is
'gen', a bound on the number of hull generators of each sublist.
The exponential bound is left in a form admitting exact integer checks. -/
theorem cutting (xs : List Point) (μ : Point → Rat) (ε T : Rat) (s h : Nat)
    (he : 0 ≤ ε) (ue : ε ≤ 1) (ht : 0 < T)
    (room : (1-ε)^s*(xs.length*xs.length:Nat) < 1)
    (light : ∀ x ∈ xs, 0 ≤ μ x ∧ μ x ≤ T) (gen : Generators xs h) :
    ∃ ps : List (List Point), ∃ zs, xs.Perm (ps.flatten++zs) ∧
      total zs μ ≤ (((s+1)*(s+1):Nat):Rat)*T ∧
      (∀ ys ∈ ps, T ≤ total ys μ ∧ total ys μ ≤ 2*T) ∧
      (ps.length:Rat)*T ≤ total xs μ ∧
      ∀ f : Line, ∃ k : Nat,
        (2:Rat)^k ≤ (1+h*ε)^ps.length * ((2*((xs.length+1)*(xs.length+1)):Nat):Rat) ∧
        total ps (charge μ f) ≤ total xs (onMass μ f) + 4*T*k := by
  obtain ⟨fs,ne,size,strict,cover⟩ := representatives xs
  obtain ⟨ps,zs,perm,left,good,bound,hitsBound⟩ :=
    packets fs xs (fun _ => 1) μ ε T s h ne (fun _ _ => show (0:Rat) < 1 by decide) he ue ht
      (by rw [pair_size];exact room) light strict gen
  refine ⟨ps,zs,perm,left,good,bound,?_⟩
  intro f
  obtain ⟨u,hu,v,hv,c⟩ := contact xs fs cover μ f T (Rat.le_of_lt ht)
    (fun x hx => (light x hx).1)
  let k := max (hits ps u) (hits ps v)
  refine ⟨k,?_,?_⟩
  · have a : (2:Rat)^k ≤ (1+h*ε)^ps.length * (fs.length:Rat) := by
      have x := hitsBound u hu
      have y := hitsBound v hv
      rw [Rat.one_mul,total_const,Rat.mul_one] at x y
      unfold k
      rcases Nat.le_total (hits ps u) (hits ps v) with l|r
      · rw [Nat.max_eq_right l]; exact y
      · rw [Nat.max_eq_left r]; exact x
    have p := Rat.mul_nonneg (Rat.natCast_nonneg (a:=h)) he
    exact Rat.le_trans a (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr size)
      (Rat.pow_nonneg (by grind)))
  · have sub (ys : List Point) (hy : ys ∈ ps) (y : Point) (h : y ∈ ys) : y ∈ xs :=
      perm.mem_iff.mpr (List.mem_append_left _ (List.mem_flatten.mpr ⟨ys,hy,h⟩))
    have estimate := c ps sub (fun ys hy => (good ys hy).2)
    have z : 0 ≤ total zs (onMass μ f) := by
      apply total_nonneg
      intro x hx
      have := (light x (perm.mem_iff.mpr (List.mem_append_right _ hx))).1
      unfold onMass
      split <;> grind
    rw [total_perm (onMass μ f) perm,total_append]
    have a : (hits ps u:Rat) ≤ (k:Rat) := Rat.natCast_le_natCast.mpr (Nat.le_max_left _ _)
    have b : (hits ps v:Rat) ≤ (k:Rat) := Rat.natCast_le_natCast.mpr (Nat.le_max_right _ _)
    have i := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt ht)
    have j := Rat.mul_le_mul_of_nonneg_left b (Rat.le_of_lt ht)
    grind

end EH25.Geo.Cutting
