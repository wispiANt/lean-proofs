module

public import EH25.GeoObservation
public import EH26.MarkerLines

/-! One planar observation for the light posterior, with the
exceptional remainder and simultaneous estimates for every frozen
list of exterior lines. Observations of points outside the light list
are automatically exceptional. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker
open Erdos838.Geometry Erdos838.Core EH25.Geo EH25.Geo.Cutting

def FewOnLines (xs : List Point) :=
  ∀ f : Line, (xs.filter (fun x => decide (f.val x = 0))).length ≤ 2

private theorem light_line {xs : List Point} {μ : Point → Rat} {T : Rat}
    (p : 0 ≤ T) (few : FewOnLines xs) (light : ∀ x ∈ xs, μ x ≤ T) (f : Line) :
    total xs (onMass μ f) ≤ 2*T := by
  let on := fun x => decide (f.val x = 0)
  have a := total_le xs (onMass μ f) (fun x => (if on x then 1 else 0)*T) (by
    intro x hx
    simp only [onMass,on,decide_eq_true_eq]
    split
    · rw [Rat.one_mul]; exact light _ hx
    · rw [Rat.zero_mul]; exact Rat.le_refl)
  rw [total_right,indicator] at a
  have b := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (few f)) p
  rw [Rat.natCast_ofNat] at b
  exact Rat.le_trans a b

structure Observation (xs : List Point) (μ : Point → Rat) (size : Nat)
    (loss error : Rat) where
  see : Point → Option Face
  code : List (Option Face)
  length : code.length ≤ size
  cover : ∀ x, see x ∈ code
  exception : List Point
  removed : total exception μ ≤ loss
  keep : ∀ x ∈ xs, see x = none → x ∈ exception
  support : ∀ x U, see x = some U → x ∈ xs ∧ U.region x ∧ ∀ p, corners U p → p ∈ xs
  lines : ∀ (ν : Point → Rat) (fs : List Line) (A : Rat), 0 ≤ A →
    (∀ x ∈ xs, ν x ≤ A*μ x) → total xs (bad see ν fs) ≤ A*((fs.length:Rat)*error)

theorem observation (xs : List Point) (μ : Point → Rat)
    (u v L t s b r : Nat) (ε T : Rat)
    (nd : xs.Nodup) (few : FewOnLines xs)
    (cups : Budget xs .cup u) (caps : Budget xs .cap v)
    (labels : xs.length+1 ≤ 2^L)
    (light : ∀ x ∈ xs, 0 ≤ μ x ∧ μ x ≤ T)
    (he : 0 ≤ ε) (ue : ε ≤ 1) (ht : 0 < T)
    (decayBatch : 1 ≤ (t:Rat)*ε) (length : t*(L+L+1) ≤ s)
    (growthSmall : ((u+v:Nat):Rat)*ε ≤ 1)
    (growthBatch : 2*(b:Rat)*(((u+v:Nat):Rat)*ε) ≤ 1)
    (capacity : total xs μ ≤ ((b*r:Nat):Rat)*T) :
    Nonempty (Observation xs μ (b*r*((u+v)*(u+v))+1)
      ((((s+1)*(s+1):Nat):Rat)*T) (2*T + 4*T*((r+(L+L+1):Nat):Rat))) := by
  obtain ⟨ps,zs,a,perm,left,count,good,charge⟩ :=
    markers xs μ u v L t s b r ε T cups caps labels light he ue ht
      decayBatch length growthSmall growthBatch capacity
  have flat := (List.nodup_append.mp (perm.nodup_iff.mp nd)).1
  have ok : ∀ ys ∈ ps, (a ys).Valid ys (u+v) := fun ys hy => (good ys hy).2.2
  have size := Nat.le_trans (book_size a ps (u+v) ok)
    (Nat.succ_le_succ (Nat.mul_le_mul_right _ count))
  refine ⟨⟨observe a ps,book a ps,size,book_covers a ps _ ok flat,zs,left,?_,?_,?_⟩⟩
  · intro x hx no
    rcases List.mem_append.mp (perm.mem_iff.mp hx) with inside|h
    · obtain ⟨ys,hy,hx'⟩ := List.mem_flatten.mp inside
      rw [Cutting.read a ps flat ys hy x hx'] at no
      contradiction
    · exact h
  · intro x U e
    have mem : x ∈ ps.flatten := by
      apply Classical.byContradiction
      intro out
      rw [Cutting.exception a ps x out] at e
      contradiction
    obtain ⟨ys,hy,hx⟩ := List.mem_flatten.mp mem
    rw [Cutting.read a ps flat ys hy x hx] at e
    have sub (y : Point) (h : y ∈ ys) : y ∈ xs :=
      perm.mem_iff.mpr (List.mem_append_left _ (List.mem_flatten.mpr ⟨ys,hy,h⟩))
    obtain ⟨m,w⟩ := (ok ys hy).2.2 _ hx
    obtain ⟨p,q,r⟩ := (ok ys hy).2.1 _ m
    cases Option.some.inj e
    refine ⟨sub _ hx,w,?_⟩
    intro y h
    apply sub
    rcases h with rfl|rfl|rfl <;> assumption
  · intro ν fs A pos density
    apply frozen a ps xs zs perm nd μ ν fs A _ pos (fun x hx => (light x hx).1) density
    intro f _
    have c := charge f
    have d := light_line (Rat.le_of_lt ht) few (μ:=μ) (fun x hx => (light x hx).2) f
    grind

end EH26.Geo.Words.Game.Marker
