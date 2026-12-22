module

public import EH26.RegisterLeaves

/-! The projection of a realized tree to any earlier prefix has
precisely the leaf weights of that truncated execution. -/

@[expose] public section
namespace EH26.Registers.Process
open Erdos838.Core Erdos838.Extraction EH25.Geo
variable {X : Type}

def agrees (ts : List (Test X)) (x y : X) := ts.all fun t => t.take x == t.take y

def block (T : Law X) (ts : List (Test X)) (x : X) := T.mean fun y => flag (agrees ts x y)

theorem support {ts : List (Test X)} {xs : List X} {h : 0 < xs.length}
    {T : Law X} (ht : Occurs (compile ts xs h).trees T) {x : X} (hx : Occurs T x) :
    x ∈ xs := by
  obtain ⟨w,hw⟩ := hx
  exact (leaf ts xs h ht hw).1

theorem constant_step {t : Test X} {T : Law X} {b : Bool}
    (fixed : ∀ y, Occurs T y → t.take y = b) (ts : List (Test X)) (x : X) :
    block T (t::ts) x = if t.take x = b then block T ts x else 0 := by
  unfold block
  split
  · rename_i e
    apply congr_mean
    intro y hy
    simp [agrees,e,fixed y hy]
  · rename_i e
    rw [← T.constant 0]
    apply congr_mean
    intro y hy
    have ne : (t.take x == b) = false := beq_eq_false_iff_ne.mpr e
    simp [agrees,fixed y hy,ne,flag]

private theorem combine {T L R : Law X} {c : Coin} {t : Test X}
    (left : ∀ y, Occurs L y → t.take y = true)
    (right : ∀ y, Occurs R y → t.take y = false)
    (made : (t.branch = true ∧ T = c.mix L R) ∨ (t.branch = false ∧ (T = L ∨ T = R)))
    (ts : List (Test X)) (x : X) (hx : Occurs T x) :
    block T (t::ts) x =
      if t.take x then (if t.branch then c.p else 1)*block L ts x
      else (if t.branch then c.q else 1)*block R ts x := by
  rcases made with ⟨b,rfl⟩|⟨b,rfl|rfl⟩
  · have e : block (c.mix L R) (t::ts) x =
        c.p*block L (t::ts) x+c.q*block R (t::ts) x := c.mix_mean _ _ _
    rw [e,constant_step left,constant_step right]
    cases h : t.take x <;> simp [b,Rat.zero_add,Rat.add_zero]
  · rw [constant_step left]
    simp [b,left x hx]
  · rw [constant_step right]
    simp [b,right x hx]

private theorem exists_occurs (L : Law X) : ∃ x, Occurs L x := by
  have h := L.normal
  cases e : L.atoms with
  | nil => rw [e,sumOn] at h; contradiction
  | cons a as => exact ⟨a.1,a.2,by rw [e]; simp⟩

private theorem at_node {t : Test X} {L R : Process X} {c : Coin} {T : Law X}
    (made : Occurs (node t.branch c L R).trees T) :
    ∃ A B, Occurs L.trees A ∧ Occurs R.trees B ∧
    ((t.branch = true ∧ T = c.mix A B) ∨ (t.branch = false ∧ (T = A ∨ T = B))) := by
  by_cases b : t.branch = true
  · rw [node,if_pos b,trees,independent_occurs] at made
    obtain ⟨A,h,B,k,rfl⟩ := made
    exact ⟨A,B,h,k,.inl ⟨b,rfl⟩⟩
  · rw [node,if_neg b,trees,c.mix_occurs] at made
    have h := Bool.eq_false_iff.mpr b
    rcases made with u|u
    · obtain ⟨B,k⟩ := exists_occurs R.trees
      exact ⟨_,_,u,k,.inr ⟨h,.inl rfl⟩⟩
    · obtain ⟨A,k⟩ := exists_occurs L.trees
      exact ⟨_,_,k,u,.inr ⟨h,.inr rfl⟩⟩

theorem truncated (ts rest : List (Test X)) (xs : List X) (hp : 0 < xs.length)
    {T : Law X} (ht : Occurs (compile (ts++rest) xs hp).trees T)
    {x : X} (hx : Occurs T x) : block T ts x = odds ts xs hp x := by
  induction ts generalizing xs T with
  | nil => exact T.constant 1
  | cons t ts ih =>
    rw [List.cons_append,compile] at ht
    rw [odds]
    dsimp only at ht
    split at ht
    · rename_i hl
      rw [dif_pos hl]
      split at ht
      · rename_i hr
        rw [dif_pos hr]
        obtain ⟨A,B,ha,hb,m⟩ := at_node (t:=t) ht
        have l : ∀ y, Occurs A y → t.take y = true := fun y hy =>
          (List.mem_filter.mp (support ha hy)).2
        have r : ∀ y, Occurs B y → t.take y = false := fun y hy =>
          by simpa using (List.mem_filter.mp (support hb hy)).2
        rw [combine l r m ts x hx]
        split
        · rename_i e
          have u : Occurs A x := by
            rcases m with ⟨_,rfl⟩|⟨_,rfl|rfl⟩
            · exact (Coin.mix_occurs _ |>.mp hx).resolve_right (fun z => by have := r x z; grind)
            · exact hx
            · have := r x hx; grind
          rw [ih _ _ ha u]
        · rename_i e
          have u : Occurs B x := by
            rcases m with ⟨_,rfl⟩|⟨_,rfl|rfl⟩
            · exact (Coin.mix_occurs _ |>.mp hx).resolve_left (fun z => e (l x z))
            · exact False.elim (e (l x hx))
            · exact hx
          rw [ih _ _ hb u]
      · rename_i hr
        have l : ∀ y, Occurs T y → t.take y = true := fun y hy =>
          (List.mem_filter.mp (support ht hy)).2
        rw [dif_neg hr,constant_step l,if_pos (l x hx)]
        exact ih _ _ ht hx
    · rename_i hl
      have r (y) (hy : Occurs T y) : t.take y = false := by
        apply Bool.eq_false_iff.mpr
        intro e
        exact hl (List.length_pos_of_mem (List.mem_filter.mpr ⟨support ht hy,e⟩))
      rw [dif_neg hl,constant_step r,if_pos (r x hx)]
      exact ih _ _ ht hx

end EH26.Registers.Process
