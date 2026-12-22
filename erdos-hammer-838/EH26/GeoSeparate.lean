module

public import EH26.GeoShear

/-! A single sufficiently small positive shear separates all abscissae. -/

@[expose] public section
namespace EH26.Geo.RealPlane
open Erdos838.Geometry

def Below (p q : Pt) := Pos fun i => (sample i q).y - (sample i p).y
def Apart (p q : Pt) := Left p q ∨ Left q p ∨ Below p q ∨ Below q p

structure Raw (xs : List Pt) : Prop where
  nd : xs.Nodup
  apart : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → Apart a b
  general : ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, a ≠ b → b ≠ c → a ≠ c →
    Sign .cup a b c ∨ Sign .cap a b c

def Separate (xs : List Pt) := ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → Left a b ∨ Left b a

def Small (P : Parameter → Prop) := ∃ δ : Rat, 0 < δ ∧
  ∀ u : Parameter, 0 < u.t → u.t < δ → P u

variable {p q : Pt} {xs : List Pt} {P Q : Parameter → Prop}

theorem Small.mono (h : Small P) (k : ∀ u, P u → Q u) : Small Q := by
  obtain ⟨δ,a,f⟩ := h
  exact ⟨δ,a,fun u b c => k u (f u b c)⟩

theorem Small.some (h : Small P) : ∃ u, P u := by
  obtain ⟨δ,a,f⟩ := h
  let d := if δ < 1 then δ else 1
  have e := Rat.div_mul_cancel (a:=d) (show (2:Rat) ≠ 0 by decide)
  have lt : 0 < d ∧ d ≤ 1 ∧ d ≤ δ := by unfold d; split <;> grind
  exact ⟨⟨d/2,by grind,by grind⟩,f _ (by dsimp; grind) (by dsimp; grind)⟩

theorem small_finite {α : Type} (l : List α) {R : Parameter → α → Prop}
    (h : ∀ x ∈ l, Small fun u => R u x) : Small fun u => ∀ x ∈ l, R u x := by
  induction l with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons x l ih =>
    obtain ⟨d,p,t⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    obtain ⟨c,q,w⟩ := h x List.mem_cons_self
    refine ⟨if c < d then c else d,by split <;> grind,?_⟩
    intro u hu lt y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact w u hu (by split at lt <;> grind)
    · exact t u hu (by split at lt <;> grind) y m

theorem Left.persist (l : Left p q) : Small fun u => Left (shear u p) (shear u q) := by
  obtain ⟨δ,d,h⟩ := l
  obtain ⟨M,m,g⟩ := (q.cy.sub p.cy).bound
  have e := Rat.div_mul_cancel (a:=δ) (show (2:Rat) ≠ 0 by decide)
  refine ⟨(δ/2)/M,(Rat.lt_div_iff m).mpr (by grind),?_⟩
  intro u hu small
  have bound := (Rat.lt_div_iff m).mp small
  refine ⟨δ/2,by grind,(h.and g).mono ?_⟩
  intro i v
  have t := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt v.2.1) (Rat.le_of_lt hu)
  have a := v.1
  simp only [shear,sample,push] at a ⊢
  grind

/-- The Cauchy hypothesis is important here. Failure of a strict positive
margin bounds every sufficiently late term from above. -/
theorem upper_small {a : Nat → Rat} (u : Cauchy a) (h : ¬Pos a)
    {ε : Rat} (he : 0 < ε) : Eventually fun i => a i < ε := by
  have e := Rat.div_mul_cancel (a:=ε) (show (2:Rat) ≠ 0 by decide)
  obtain ⟨N,t⟩ := u (ε/2) (by grind)
  refine ⟨N,?_⟩
  intro i hi
  apply Classical.byContradiction
  intro no
  refine h ⟨ε/2,by grind,N,?_⟩
  intro j hj
  have := t i hi j hj
  grind

theorem Below.persist (l : Below p q) (h : ¬Left q p) :
    Small fun u => Left (shear u p) (shear u q) := by
  obtain ⟨δ,d,r⟩ := l
  refine ⟨1,by decide,?_⟩
  intro u hu _
  have a := Rat.mul_pos hu d
  have e := Rat.div_mul_cancel (a:=u.t*δ) (show (2:Rat) ≠ 0 by decide)
  have pos : 0 < u.t*δ/2 := by grind
  have b := upper_small (p.cx.sub q.cx) h pos
  refine ⟨_,pos,(r.and b).mono ?_⟩
  intro i z
  have k := Rat.mul_le_mul_of_nonneg_left z.1 (Rat.le_of_lt hu)
  have c := z.2
  simp only [shear,sample,push] at k ⊢
  grind

theorem Apart.persist (a : Apart p q) :
    Small fun u => Left (shear u p) (shear u q) ∨ Left (shear u q) (shear u p) := by
  by_cases f : Left p q
  · exact f.persist.mono fun _ => Or.inl
  by_cases g : Left q p
  · exact g.persist.mono fun _ => Or.inr
  rcases (a.resolve_left f).resolve_left g with h|h
  · exact (h.persist g).mono fun _ => Or.inl
  · exact (h.persist f).mono fun _ => Or.inr

theorem Raw.separate (v : Raw xs) : ∃ u, Separate (xs.map (shear u)) := by
  have f : Small fun u => ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b →
      Left (shear u a) (shear u b) ∨ Left (shear u b) (shear u a) := by
    apply small_finite xs
    intro a ha
    apply small_finite xs
    intro b hb
    by_cases e : a = b
    · exact ⟨1,by decide,by simp [e]⟩
    exact (v.apart _ ha _ hb e).persist.mono fun _ h _ => h
  obtain ⟨u,t⟩ := f.some
  refine ⟨u,?_⟩
  intro a ha b hb ne
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
  exact t p hp q hq (fun e => ne (congrArg (shear u) e))

end EH26.Geo.RealPlane
