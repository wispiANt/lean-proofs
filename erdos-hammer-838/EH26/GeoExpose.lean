module

public import EH26.GeoCone
public import EH26.GeoRealHull

/-!
A vertex in any stable sample is exposed by a Cauchy direction. Conversely
an exposing direction exposes the corresponding sample points eventually.
-/

@[expose] public section
namespace EH26.Geo.RealPlane
open Erdos838.Geometry Erdos838.Extraction.Plane EH25.Geo.Cutting

variable {xs : List Pt} {p q r : Pt} {n : Nat}

def horizontal (a : Rat) : Direction := ⟨fun _ => a,fun _ => 0,Cauchy.const _,Cauchy.const _⟩

def line : Dir → Pt → Pt → Direction
  | .cup,a,b => ⟨fun i => (sample i a).y - (sample i b).y,
      fun i => (sample i b).x - (sample i a).x,a.cy.sub b.cy,b.cx.sub a.cx⟩
  | .cap,a,b => ⟨fun i => (sample i b).y - (sample i a).y,
      fun i => (sample i a).x - (sample i b).x,b.cy.sub a.cy,a.cx.sub b.cx⟩

def together (u v : Direction) : Direction :=
  ⟨fun n => u.A n + v.A n,fun n => u.B n + v.B n,u.ca.add v.ca,u.cb.add v.cb⟩

theorem line_sum (d : Dir) (p q r : Pt) (n : Nat) (x : Point) :
    (together (line d q p) (line d p r)).eval p n x =
      signed d (sample n q) (sample n p) x + signed d (sample n p) (sample n r) x := by
  cases d <;> simp only [Direction.eval,together,line,signed,det] <;> grind

theorem Stable.nonneg (s : Stable xs n) (v : Valid xs)
    (hp : p ∈ xs) (hq : q ∈ xs) (hr : r ∈ xs) (d : Dir)
    (h : 0 ≤ signed d (sample n p) (sample n q) (sample n r)) :
    Eventually fun i => 0 ≤ signed d (sample i p) (sample i q) (sample i r) := by
  have e := s.sign _ hp _ hq _ hr
  apply (stable v).mono
  intro i t
  have b := t.sign _ hp _ hq _ hr
  cases d
  · have a := e .cap
    have c := b .cap
    simp only [signed] at a c h ⊢
    grind
  · have a := e .cup
    have c := b .cup
    simp only [signed] at a c h ⊢
    grind

theorem add_nonneg {a b : Nat → Rat} (h : Pos a) (k : Eventually fun n => 0 ≤ b n) :
    Pos fun n => a n + b n := by
  obtain ⟨d,p,u⟩ := h
  exact ⟨d,p,(u.and k).mono fun n t => by grind⟩

theorem expose (s : Stable xs n) (v : Valid xs) (hp : p ∈ xs)
    (out : ¬ Hull (Others (xs.map (sample n)) (sample n p)) (sample n p)) :
    ∃ w, Exposes w xs p := by
  rcases cone (s.valid v).order out (List.mem_map_of_mem hp) with u|u|⟨d,a,ha,b,hb,h⟩
  · refine ⟨horizontal 1,?_⟩
    intro q hq ne
    have lt := u.2 _ (List.mem_map_of_mem hq) (fun e => ne (s.injective v hq hp e))
    simpa only [Direction.eval,horizontal,Rat.one_mul,Rat.zero_mul,Rat.add_zero,Left]
      using (s.order _ hp _ hq).mpr lt
  · refine ⟨horizontal (-1),?_⟩
    intro q hq ne
    have lt := u.2 _ (List.mem_map_of_mem hq) (fun e => ne (s.injective v hq hp e))
    have eq : (fun i => (horizontal (-1)).eval p i (sample i q)) =
        (fun i => (sample i p).x - (sample i q).x) := by
      funext i
      simp only [Direction.eval,horizontal]
      grind
    rw [eq]
    exact (s.order _ hq _ hp).mpr lt
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
    refine ⟨together (line d q p) (line d p r),?_⟩
    intro x hx ne
    simp only [line_sum]
    rcases h _ (List.mem_map_of_mem hx) (fun e => ne (s.injective v hx hp e)) with
      ⟨pos,nn⟩|⟨nn,pos⟩
    · exact add_nonneg ((s.sign _ hq _ hp _ hx d).mpr pos)
        (s.nonneg v hp hr hx d nn)
    · have u := add_nonneg ((s.sign _ hp _ hr _ hx d).mpr pos)
        (s.nonneg v hq hp hx d nn)
      simpa only [Rat.add_comm] using u

theorem Exposes.eventually {w : Direction} (h : Exposes w xs p) :
    Eventually fun n => ¬ Hull (Others (xs.map (sample n)) (sample n p)) (sample n p) := by
  obtain ⟨δ,hδ,u⟩ := uniform xs (fun q i => w.eval p i (sample i q)) (· ≠ p) h
  apply u.mono
  intro i t bad
  have aff : Affine (w.eval p i) := by
    intro z x y
    simp only [Direction.eval,mix]
    grind
  have test : ∀ z, Others (xs.map (sample i)) (sample i p) z → 0 < w.eval p i z := by
    rintro z ⟨m,ne⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
    have := t q hq (fun eq => ne (congrArg (sample i) eq))
    grind
  have := positive aff test _ bad
  unfold Direction.eval at this
  grind

theorem exposed_iff (v : Valid xs) (hp : p ∈ xs) :
    (∃ w, Exposes w xs p) ↔ ¬ InHull xs p := by
  constructor
  · rintro ⟨w,h⟩
    exact h.outside
  · intro h
    apply Classical.byContradiction
    intro no
    exact h (InHull.of_eventual ((stable v).mono fun i s =>
      Classical.byContradiction fun out => no (expose s v hp out)))

theorem extreme_event (v : Valid xs) :
    Eventually fun i => Extreme xs ↔ Minimal (xs.map (sample i)) := by
  by_cases e : Extreme xs
  · have u : Eventually fun i => ∀ p ∈ xs,
        ¬ Hull (Others (xs.map (sample i)) (sample i p)) (sample i p) := by
      apply finite xs
      intro p hp
      obtain ⟨w,h⟩ := (exposed_iff v hp).mpr (e p hp)
      exact h.eventually
    refine u.mono fun i t => ⟨?_,fun _ => e⟩
    intro _ q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact t p hp
  · apply (stable v).mono
    intro i s
    refine ⟨fun h => False.elim (e h),?_⟩
    intro m p hp
    exact (exposed_iff v hp).mp (expose s v hp (m _ (List.mem_map_of_mem hp)))

end EH26.Geo.RealPlane
