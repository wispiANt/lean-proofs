module

public import EH26.GeoCount

/-! Interpret the two abstract cuts by tail estimates on an actual sequence. -/

@[expose] public section
namespace EH26.Tail
open Erdos838.Core EH26.Geo
abbrev Box := Rat × Rat

def Eventually (P : Nat → Prop) := ∃ N, ∀ n ≥ N, P n

theorem Eventually.both {P Q : Nat → Prop} (h : Eventually P) (k : Eventually Q) :
    Eventually (fun n => P n ∧ Q n) := by
  obtain ⟨i,p⟩ := h
  obtain ⟨j,q⟩ := k
  exact ⟨max i j,fun n hn => ⟨p n (by omega),q n (by omega)⟩⟩

theorem Eventually.map {P Q : Nat → Prop} (h : Eventually P) (f : ∀ n, P n → Q n) :
    Eventually Q := by
  obtain ⟨i,p⟩ := h
  exact ⟨i,fun n hn => f n (p n hn)⟩

variable {a : Nat → Rat} {I J : Box}

theorem half (x : Rat) : x/2*2 = x := Rat.div_mul_cancel (by decide)

theorem tail (h : Encloses (cuts a) I) {l u : Rat} (hl : l < I.1) (hu : I.2 < u) :
    Eventually (fun n => l < a n ∧ a n < u) := by
  apply Eventually.both
  · apply Classical.byContradiction; intro hn
    have hm := half (l+I.1)
    have b : (cuts a).aboveInf ((l+I.1)/2) := by
      refine ⟨l, by grind, fun N => ?_⟩
      apply Classical.byContradiction; intro hh
      exact hn ⟨N, fun n hN => by
        apply Classical.byContradiction; intro hyp
        exact hh ⟨n,hN,by grind⟩⟩
    have := h.1 _ b
    grind
  · apply Classical.byContradiction; intro hn
    have hm := half (u+I.2)
    have b : (cuts a).belowSup ((u+I.2)/2) := by
      refine ⟨u, by grind, fun N => ?_⟩
      apply Classical.byContradiction; intro hh
      exact hn ⟨N, fun n hN => by
        apply Classical.byContradiction; intro hyp
        exact hh ⟨n,hN,by grind⟩⟩
    have := h.2 _ b
    grind

def mid (I : Box) := (I.1 + I.2) / 2

end EH26.Tail
