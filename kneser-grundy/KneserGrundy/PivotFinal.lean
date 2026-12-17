module

public import KneserGrundy.Exceptions
public import KneserGrundy.PivotCut
public import KneserGrundy.PivotDiversity

/-! # The upper bound for the 18-point case -/

public section

namespace KneserGrundy.Pairs

open Finset

theorem upper18 {m : ℕ} (P : Pairs 18 6 m) (hlex : LexBound 18 6)
    (hproj : ∀ L R : Finset (Finset (Fin 17)), (∀ s ∈ L, #s = 6) →
      (∀ s ∈ R, #s = 6) → (∀ s ∈ L, ∀ i ∈ s, i.val < 12) →
      Finite.common 18 6 12 #L #R ≤ #(common 12 L R)) :
    m ≤ (18-1).choose (6-1) := by
  by_contra! hk
  obtain ⟨x,hx⟩ := P.diversity18 hk
  obtain ⟨t,d,ht,hd,he,ha,hs,hi,hl,hcap,hdef⟩ := P.counter (by decide) (by decide) hk hlex x
  by_cases small : P.b x t ≤ 10
  · exact hdef.not_ge (Finite.balanced18 hl small)
  by_cases mid : P.b x t ≤ 12
  · obtain ⟨i,_,hi⟩ := Finite.gap18 (P.start x) (P.step x (t := t) (by omega))
      (by omega) (by omega) (by omega) mid
    exact (P.ordinary_deficit x i (by decide) hk hlex).not_ge hi
  have hu : 2 * P.b x t ≤ 924 + #(P.family.filter fun s => x ∉ s) + 1 := hcap
  obtain ⟨L,R,hL,hR,hconf,hleft,hright,hbound⟩ :=
    P.pivot_cut hs (hi.le.trans hd) hx (k := P.b x t) ha rfl
  have hp := (hproj L R hL hR hconf).trans hbound
  have hlow := (Finite.projected18 (k := P.b x t) (by omega) (by omega)).trans
    ((Finite.common_mono hleft hright.ge).trans hp)
  have hhigh := hs.deficit (by decide) hk
  change _ + _ < P.a x (t+d) + P.b x t at hhigh
  rw [ha, ← two_mul] at hhigh
  exact hhigh.not_ge (hlow.trans (Nat.le_add_right _ _))

end KneserGrundy.Pairs
