module

public import Myers.KFourSlack
public import Myers.KFourCheck
public import Myers.Ranks

@[expose] public section

/-! A point with a negative contribution has a positive tied slack. -/
open Finset
namespace Myers.K4
variable {n : ℕ}
variable (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]

structure Zone (v : Fin n) (W : Finset (Fin n)) : Prop where
  first : Closed r (insert v W)
  second : Closed s (insert v W)
  outside : ∀ u ∉ W, 0 < m r s u
  size : #W ≤ room (m r s v)

theorem Zone.swap {v : Fin n} {W} (z : Zone r s v W) : Zone s r v W := by
  refine ⟨z.second,z.first,?_,?_⟩
  · intro u hu
    simpa [m,add_comm] using z.outside u hu
  · simpa [m,add_comm] using z.size

theorem zone_of_zero (L : Lines r s 2) (v : Fin n) (ht : tied h (m r s v))
    (he : slack r s (idx (m r s v)) = 0) : Zone r s v (low r s (idx (m r s v))) := by
  have hv : m r s v = R 2 (idx (m r s v)) := by rw [R,w_choose]; exact ht.2
  obtain ⟨a,b⟩ := zero_closed r s L hv he
  refine ⟨a,b,?_,low_size r s L hv he⟩
  intro u hu
  simp [low] at hu
  exact lt_of_lt_of_le (by rw [R,w_choose]; exact Nat.choose_pos (by omega)) hu

variable [IsTrans (Fin n) r] [Std.Irrefl r]

/-- There is a minimum-degree point among the support points. Its degree is
zero, and each other degree is at most the number of remaining points. -/
theorem support_bound (v : Fin n) (S : Finset (Fin n))
    (hp : 0 < pairs r v)
    (hS : ∀ x y, r x y → r y v → x ∈ S ∧ y ∈ S)
    (hv : ∀ y ∈ S, r y v) : need (pairs r v) ≤ #S := by
  obtain ⟨w,hw,hd⟩ := pairs_pos r v hp
  obtain ⟨u,hu⟩ := card_pos.mp hd
  obtain ⟨x,hx,hmin⟩ := S.exists_min_image (deg r univ)
    ⟨w, (hS u w (mem_filter.mp hu).2 hw).2⟩
  have ex : deg r univ x = 0 := by
    by_contra! he
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
    have h := (mem_filter.mp hy).2
    exact (deg_lt r (mem_univ _) h).not_ge (hmin y (hS y x h (hv x hx)).1)
  have e : pairs r v = ∑ y ∈ S, deg r univ y := by
    rw [pairs, ch]
    simp only [ch_one]
    symm
    refine sum_subset (fun y hy => mem_filter.mpr ⟨mem_univ _,hv y hy⟩) ?_
    intro y hy h
    by_contra! he
    obtain ⟨z,hz⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
    exact h (hS z y (mem_filter.mp hz).2 (mem_filter.mp hy).2).2
  have h : pairs r v ≤ (#S-1)*(#S-1) := by
    rw [e, ← sum_erase_add S _ hx, ex, add_zero]
    calc
      _ ≤ ∑ _y ∈ S.erase x, (#S-1) := by
        refine sum_le_sum fun y hy => ?_
        have hy' := mem_of_mem_erase hy
        have hl : deg r univ y < #S := card_lt_card
          ⟨fun z hz => (hS z y (mem_filter.mp hz).2 (hv y hy')).1,
            fun hsub => irrefl_of r y (mem_filter.mp (hsub hy')).2⟩
        omega
      _ = _ := by rw [sum_const, smul_eq_mul, card_erase_of_mem hx]
  by_cases h5 : 5 ≤ #S
  · unfold need; split_ifs <;> omega
  have h1 : 1 ≤ #S := card_pos.mpr ⟨x,hx⟩
  generalize #S = t at h h1 h5 ⊢
  interval_cases t <;> norm_num at h <;> unfold need <;> split_ifs <;> omega

theorem quadrant [IsTrans (Fin n) s] [Std.Irrefl s] [IsTrans (Fin n) (fl s)] [Std.Irrefl (fl s)] {v : Fin n} {W U : Finset (Fin n)}
    (hcmp : ∀ x y, x ≠ y → r x y ∨ r y x ∨ s x y ∨ s y x)
    (hp : 0 < pairs r v) (z : Zone r s v W) (z' : Zone r (fl s) v U) :
    deg r univ v + need (pairs r v) ≤ deg r W v + deg r U v := by
  let A := {x ∈ W | r x v}
  let B := {x ∈ U | r x v}
  have ne {x} (h : r x v) : x ≠ v := fun e => irrefl_of r v (e ▸ h)
  have sup (x y) (hxy : r x y) (hy : r y v) : x ∈ A ∩ B ∧ y ∈ A ∩ B := by
    obtain ⟨ax,ay⟩ := z.first hxy hy (mem_insert_self _ _)
    obtain ⟨bx,by'⟩ := z'.first hxy hy (mem_insert_self _ _)
    have hx := _root_.trans hxy hy
    simp only [A,B,mem_inter,mem_filter]
    exact ⟨⟨⟨(mem_insert.mp ax).resolve_left (ne hx),hx⟩,
      ⟨(mem_insert.mp bx).resolve_left (ne hx),hx⟩⟩,
      ⟨⟨(mem_insert.mp ay).resolve_left (ne hy),hy⟩,
      ⟨(mem_insert.mp by').resolve_left (ne hy),hy⟩⟩⟩
  have size := support_bound r v (A ∩ B) hp sup
    (fun y hy => (mem_filter.mp (mem_inter.mp hy).1).2)
  have all : (univ.filter (fun x => r x v)) ⊆ A ∪ B := by
    intro x hx
    have hxv := (mem_filter.mp hx).2
    by_contra no
    have ha : x ∉ insert v W := fun h => no (mem_union.mpr
      (.inl (mem_filter.mpr ⟨(mem_insert.mp h).resolve_left (ne hxv),hxv⟩)))
    have hb : x ∉ insert v U := fun h => no (mem_union.mpr
      (.inr (mem_filter.mpr ⟨(mem_insert.mp h).resolve_left (ne hxv),hxv⟩)))
    have none (y) (h : r y x) : False := ha (z.first h hxv (mem_insert_self _ _)).2
    have ez : pairs r x = 0 := by
      by_contra! h
      obtain ⟨y,hy,_⟩ := pairs_pos r x (Nat.pos_of_ne_zero h)
      exact none y hy
    obtain ⟨w,hw,hd⟩ := pairs_pos r v hp
    obtain ⟨u,hu⟩ := card_pos.mp hd
    have huw := (mem_filter.mp hu).2
    have hwA := (z.first huw hw (mem_insert_self _ _)).2
    have hwB := (z'.first huw hw (mem_insert_self _ _)).2
    rcases hcmp x w (fun e => ha (e.symm ▸ hwA)) with h|h|h|h
    · exact ha (z.first h hw (mem_insert_self _ _)).1
    · exact none w h
    · have hpos := z.outside x (fun h => ha (mem_insert_of_mem h))
      rw [m,ez,zero_add] at hpos
      obtain ⟨y,hy,_⟩ := pairs_pos s x hpos
      exact ha (z.second hy h hwA).2
    · have hpos := z'.outside x (fun h => hb (mem_insert_of_mem h))
      rw [m,ez,zero_add] at hpos
      obtain ⟨y,hy,_⟩ := pairs_pos (fl s) x hpos
      exact hb (z'.second hy h hwB).2
  exact (add_le_add (card_le_card all) size).trans_eq (card_union_add_card_inter A B)

omit [IsTrans (Fin n) r] [Std.Irrefl r] in
theorem split_bound (v : Fin n) (W : Finset (Fin n))
    (hd : ∀ x, r x v → s x v → False) : deg r W v + deg s W v ≤ #W := by
  unfold deg
  rw [← card_union_of_disjoint (disjoint_filter.mpr (fun x _ => hd x))]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

variable (π : Equiv.Perm (Fin n))

abbrev charge (h : ℕ) (v : Fin n) :=
  cost h (pairs (Red π) v) (pairs (Blue π) v) (pairs (fl (Red π)) v) (pairs (fl (Blue π)) v)

abbrev active (v : Fin n) := 0 < slack r s (idx (m r s v))

theorem positive {h : ℕ} (hh : 2 ≤ h ∧ h ≤ 4) (hn : 4*(h+4) ≤ n)
    (L : Lines (Red π) (Blue π) 2)
    (v : Fin n) (hbad : charge π h v < (h+4).choose 4) :
    active (Red π) (Blue π) v ∨ active (Blue π) (fl (Red π)) v ∨
    active (fl (Red π)) (fl (Blue π)) v ∨ active (Red π) (fl (Blue π)) v := by
  obtain ⟨_,⟨pa,pb,pc,pd⟩,⟨ta,tb,tc,td⟩,gap⟩ := classify hh hbad
  rw [add_comm (pairs (fl (Blue π)) v) (pairs (Red π) v)] at td gap
  obtain ⟨L3,L4,L2⟩ := L.dirs
  unfold active
  by_contra! hz
  obtain ⟨ha,hb,hc,hd⟩ := hz
  have za := zone_of_zero _ _ L v ta (Nat.eq_zero_of_le_zero ha)
  have zb := zone_of_zero _ _ L2 v tb (Nat.eq_zero_of_le_zero hb)
  have zc := zone_of_zero _ _ L3 v tc (Nat.eq_zero_of_le_zero hc)
  have zd := zone_of_zero _ _ L4 v td (Nat.eq_zero_of_le_zero hd)
  have cmp : ∀ x y, x ≠ y → Red π x y ∨ Red π y x ∨ Blue π x y ∨ Blue π y x := by
    intro x y hxy
    have := π.injective.ne hxy
    unfold Red Blue
    grind
  have qa := quadrant _ _ cmp pa za zd
  have qb := quadrant _ _ (fun x y e => by have := cmp x y e; tauto) pb (za.swap _ _) zb
  have qc := quadrant _ _ (fun x y e => by have := cmp x y e; unfold fl; tauto) pc zc (zb.swap _ _)
  have qd := quadrant _ _ (fun x y e => by have := cmp x y e; unfold fl; tauto) pd (zc.swap _ _) (zd.swap _ _)
  have sa := (split_bound (Red π) (Blue π) v _ (fun _ x y => lt_asymm x.2 y.2)).trans za.size
  have sb := (split_bound (Blue π) (fl (Red π)) v _ (fun _ x y => lt_asymm x.1 y.1)).trans zb.size
  have sc := (split_bound (fl (Red π)) (fl (Blue π)) v _ (fun _ x y => lt_asymm x.2 y.2)).trans zc.size
  have sd := (split_bound (Red π) (fl (Blue π)) v _ (fun _ x y => lt_asymm x.1 y.1)).trans zd.size
  obtain ⟨e1,e2,_⟩ := ranks π v
  unfold a b at e1
  unfold c d at e2
  unfold m at sa sb sc sd qa qb qc qd
  omega

end Myers.K4
