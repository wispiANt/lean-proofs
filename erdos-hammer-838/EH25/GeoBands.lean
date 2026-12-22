module

public import EH25.GeoSeparation

@[expose] public section
namespace EH25.Geo.Separation
open Erdos838.Geometry
open Erdos838.Extraction.Plane

def Earlier (u v : List Rat) := ∀ x ∈ u, ∀ y ∈ v, x < y

def Fits (bad : List Rat) (xs : List Rat) (I : Band) :=
  I.lo < I.hi ∧ I.lo ∉ bad ∧ I.hi ∉ bad ∧ ∀ x ∈ xs, I.contains x

/-- Parallel lists with aligned slope groups and intervals. -/
inductive Match (bad : List Rat) : List (List Rat) → List Band → Prop
  | nil : Match bad [] []
  | cons {xs xss i is} (here : Fits bad xs i) (tail : Match bad xss is) :
      Match bad (xs::xss) (i::is)

private theorem place (xss : List (List Rat)) (bad : List Rat) (s : Rat)
    (start : ∀ x ∈ xss.flatten, s < x) (ord : xss.Pairwise Earlier) :
    ∃ is : List Band, Match bad xss is ∧ is.Pairwise (fun i j => i.hi < j.lo) ∧
      ∀ i ∈ is, s < i.lo := by
  induction xss generalizing s with
  | nil => exact ⟨[],.nil,.nil,by simp⟩
  | cons xs xss ih =>
    obtain ⟨early,later⟩ := List.pairwise_cons.mp ord
    rw [List.flatten_cons] at start
    obtain ⟨lo,l,u,h⟩ := gap [s] (xs ++ xss.flatten) bad (by simpa using start)
    have sep : ∀ x ∈ lo::xs, ∀ y ∈ xss.flatten, x < y := by
      intro x hx y hy
      rcases List.mem_cons.mp hx with rfl|hx
      · exact u y (List.mem_append_right _ hy)
      · obtain ⟨ys,hys,hy'⟩ := List.mem_flatten.mp hy
        exact early ys hys x hx y hy'
    obtain ⟨hi,ll,uu,hh⟩ := gap _ _ bad sep
    obtain ⟨is,ok,apart,after⟩ := ih hi uu later
    have fits : Fits bad xs ⟨lo,hi⟩ := ⟨ll lo (by simp),h,hh,
      fun x hx => ⟨u x (List.mem_append_left _ hx),ll x (by simp [hx])⟩⟩
    refine ⟨⟨lo,hi⟩::is,.cons fits ok,.cons after apart,?_⟩
    intro i hi'
    have sl := l s (by simp)
    rcases List.mem_cons.mp hi' with rfl|hi'
    · exact sl
    · have lh := ll lo (by simp)
      have next := after i hi'
      grind

/-- All groups get genuine open intervals, even empty groups. Use
increasing rank order as in Geometry.Product.Valid.disjoint. -/
theorem intervals (xss : List (List Rat)) (bad : List Rat) (ord : xss.Pairwise Earlier) :
    ∃ is : List Band, Match bad xss is ∧ is.Pairwise (fun i j => i.hi < j.lo) := by
  obtain ⟨s,_,low,_⟩ := gap [] xss.flatten [] (by simp)
  obtain ⟨is,yes,good,_⟩ := place xss bad s low ord
  exact ⟨is,yes,good⟩

end EH25.Geo.Separation
