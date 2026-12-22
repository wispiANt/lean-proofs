module

public import EH26.ProductAlternate

/-! Delete empty times. Each surviving time opens at least one new
adjacent boundary, even when several decisions occupy a single stage. -/

@[expose] public section
namespace EH26.Geo.Words.Game
open EH25.Opt

variable {k c d : Nat} {A : Nat → Code}

theorem Refinement.between {a : Code} {q : Tree} {l : Nat → Nat}
    (h : Refinement k d l a q) {x y z : Nat} (xy : x ≤ y) (yz : y ≤ z)
    (hz : z ≤ a.last) (t : Nat) (e : SamePast q t x z) : SamePast q t x y := by
  induction t with
  | zero => intro s hs; omega
  | succ t ih =>
    specialize ih (fun s hs => e s (by omega))
    intro s hs
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hs) with eq|lt
    · subst s
      have hx : x ≤ a.last := by omega
      have hy : y ≤ a.last := by omega
      have u := e t (by omega)
      by_cases px : 0 < q t x
      · have py := (h.active t x y hx hy px).mpr ih
        by_cases p : x = y
        · rw [p]
        by_cases r : y = z
        · rw [r,u]
        have := h.order t x y (by omega) hy px py
        have := h.order t y z (by omega) hz py (by omega)
        omega
      · by_cases py : 0 < q t y
        · have := (h.active t y x hy hx py).mpr (fun j hj => (ih j hj).symm)
          omega
        · omega
    · exact ih _ lt

private theorem gap (q : Nat → Nat) (x y : Nat) (lt : x < y) (d : q x ≠ q y) :
    ∃ i, x ≤ i ∧ i < y ∧ q i ≠ q (i+1) := by
  induction y with
  | zero => omega
  | succ y ih =>
    by_cases h : q y = q (y+1)
    · rw [← h] at d
      have l : x < y := by
        by_cases e : x = y
        · exact False.elim (d (congrArg q e))
        · omega
      obtain ⟨i,hi,g,e⟩ := ih l d
      exact ⟨i,hi,by omega,e⟩
    · exact ⟨y,by omega,by omega,h⟩

private theorem opens {a : Code} {q : Tree} {l : Nat → Nat}
    (h : Refinement k d l a q) {x y t : Nat} (lt : x < y) (hy : y ≤ a.last)
    (p : 0 < q t x) (v : 0 < q t y) (diff : q t x ≠ q t y) :
    ∃ i < a.last, splitAt q i (i+1) = t := by
  obtain ⟨i,xl,iy,e⟩ := gap (q t) x y lt diff
  have same := (h.active t x y (by omega) hy p).mp v
  have a := h.between xl (Nat.le_of_lt iy) hy t same
  have b := h.between (show x ≤ i+1 by omega) iy hy t same
  obtain ⟨g,f⟩ := first_answer (x:=i) (y:=i+1) (q:=q) ⟨t,e⟩
  refine ⟨i,by omega,Nat.le_antisymm (Nat.le_of_not_gt (fun s => e (f t s))) ?_⟩
  exact Nat.le_of_not_gt fun s => g ((a _ s).symm.trans (b _ s))

namespace Arena
variable (a : Arena k c A)

def Active (t : Nat) := ∃ r < c, ∃ x ≤ (A r).last, 0 < a.tree r t x

noncomputable def calendar : List Nat := by
  classical
  exact (List.range a.stop).filter fun t => decide (a.Active t)

theorem live {t : Nat} : t ∈ a.calendar ↔ a.Active t := by
  classical
  simp only [calendar,List.mem_filter,List.mem_range,decide_eq_true_eq]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨r,hr,x,hx,p⟩ := h
  exact ((a.refine r hr).finite t x hx p).1

theorem sub : a.calendar.Sublist (List.range a.stop) := by
  classical
  exact List.filter_sublist

theorem slots : a.calendar.length ≤ c*(cap k - 1) := by
  let F := fun r i => splitAt (a.tree r) i (i+1)
  let rs := List.range c
  let is := List.range (cap k-1)
  have card : (Geo.pairs F rs is).length = c*(cap k-1) := by
    rw [Geo.length_pairs]
    simp [rs,is]
  rw [← card]
  apply cover (List.Pairwise.sublist a.sub List.nodup_range)
  intro t ht
  obtain ⟨r,hr,x,hx,px⟩ := a.live.mp ht
  have h := a.refine _ hr
  obtain ⟨y,hy,py,e⟩ := h.splits t x hx px
  have v : ∃ i < (A r).last, splitAt (a.tree r) i (i+1) = t := by
    rcases Nat.lt_trichotomy x y with p|p|p
    · exact opens h p hy px py e
    · subst y; contradiction
    · exact opens h p hx py px e.symm
  obtain ⟨j,hj,rfl⟩ := v
  have b := h.legal.1
  exact Geo.mem_pairs F (List.mem_range.mpr hr)
    (List.mem_range.mpr (show j < cap k-1 by omega))

/-- Out-of-range compact indices all map to a skipped time. -/
def tickOf (ts : List Nat) (stop j : Nat) :=
  if j < ts.length then atRank ts j else stop

noncomputable def tick := tickOf a.calendar a.stop

theorem tick_get {j : Nat} (h : j < a.calendar.length) : a.tick j = a.calendar[j] := by
  rw [tick,tickOf,if_pos h,atRank_eq h]

theorem tick_bound {j : Nat} (h : j < a.calendar.length) : a.tick j < a.stop := by
  rw [a.tick_get h]
  exact List.mem_range.mp (a.sub.subset (List.getElem_mem h))

theorem tick_inside {j : Nat} (h : a.tick j < a.stop) : j < a.calendar.length := by
  unfold tick tickOf at h
  split at h <;> omega

theorem inc {i j : Nat} (lt : i < j) (hj : j < a.calendar.length) : a.tick i < a.tick j := by
  have hi : i < a.calendar.length := by omega
  rw [a.tick_get hi,a.tick_get hj]
  exact List.pairwise_iff_getElem.mp (List.Pairwise.sublist a.sub List.pairwise_lt_range) i j hi hj lt

theorem recorded {r t x : Nat} (hr : r < c) (hx : x ≤ (A r).last) (p : 0 < a.tree r t x) :
    ∃ j < a.calendar.length, a.tick j = t := by
  obtain ⟨j,hj,h⟩ := List.mem_iff_getElem.mp (a.live.mpr ⟨r,hr,x,hx,p⟩)
  exact ⟨j,hj,(a.tick_get hj).trans h⟩

end Arena

end EH26.Geo.Words.Game
