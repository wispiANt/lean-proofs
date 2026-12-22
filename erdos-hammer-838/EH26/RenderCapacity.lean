module

public import EH26.RenderQuotient

/-! Count only the adjacent boundaries of the actual copies. This
avoids looping all the way to the general alphabet cap. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Render
open EH25.Opt

def boundaries (c : Nat) (A : Nat → Code) :=
  (List.range c).flatMap fun r => (List.range (A r).last).map fun i => (r,i)

private theorem mark {k d : Nat} {level : Nat → Nat} {a : Code} {q : Tree}
    (h : Refinement k d level a q) {x y t : Nat} (xy : x < y) (hy : y ≤ a.last)
    (hx : 0 < q t x) (py : 0 < q t y) (ne : q t x ≠ q t y) :
    ∃ i < a.last, splitAt q i (i+1) = t := by
  have hist := (h.active _ _ _ (by omega) hy hx).mp py
  apply Classical.byContradiction
  intro no
  have same (i : Nat) (l : x ≤ i) (r : i ≤ y) : q t x = q t i := by
    induction l with
    | refl => rfl
    | @step i le ih =>
      change x ≤ i at le
      have a := h.between le (show i ≤ y by omega) hy t hist
      have b := h.between (show x ≤ i+1 by omega) r hy t hist
      apply Eq.trans (ih (by omega))
      apply Classical.byContradiction
      intro v
      obtain ⟨w,u⟩ := first_answer (q:=q) (x:=i) (y:=i+1) ⟨t,v⟩
      exact no ⟨i,by omega,Nat.le_antisymm
        (Nat.le_of_not_gt (fun gt => v (u t gt)))
        (Nat.le_of_not_gt (fun lt => w ((a _ lt).symm.trans (b _ lt))))⟩
  exact ne (same _ (Nat.le_of_lt xy) (Nat.le_refl _))

theorem capacity {k c : Nat} {A : Nat → Code} (a : Arena k c A) :
    a.compact.stop ≤ (boundaries c A).length := by
  let f := fun j : Nat × Nat => splitAt (a.tree j.1) j.2 (j.2+1)
  rw [← List.length_map (f:=f)]
  apply cover (List.Pairwise.sublist a.sub List.nodup_range)
  intro t ht
  obtain ⟨r,hr,x,hx,px⟩ := a.live.mp ht
  have h := a.refine _ hr
  obtain ⟨y,hy,py,e⟩ := h.splits t x hx px
  have v : ∃ i < (A r).last, splitAt (a.tree r) i (i+1) = t := by
    rcases Nat.lt_trichotomy x y with l|l|l
    · exact mark h l hy px py e
    · subst y; contradiction
    · exact mark h l hx py px e.symm
  obtain ⟨i,hi,w⟩ := v
  refine List.mem_map.mpr ⟨(r,i),List.mem_flatMap.mpr ⟨r,List.mem_range.mpr hr,?_⟩,w⟩
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

end EH26.Geo.Words.Game.Render
