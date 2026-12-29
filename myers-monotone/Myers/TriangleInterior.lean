module

public import Myers.TriangleGain

@[expose] public section

open Finset
namespace Myers.Three.Tri
variable {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]

abbrev L := deg r univ
def border : Finset (Fin n) := {v | L r v = 0 ∧ 0 < L (fl r) v}
def inside : Finset (Fin n) := {v | 0 < L r v ∧ 0 < L (fl r) v}
abbrev ends (x : Fin n) : ℤ := deg r (border r) x

theorem rev_inside : inside (fl r) = inside r := by
  ext v
  simp only [inside,mem_filter,mem_univ,true_and]
  exact and_comm

theorem split_L (v : Fin n) : (L r v : ℤ) = ends r v + deg r (inside r) v := by
  have hd : Disjoint (border r) (inside r) := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    exact (mem_filter.mp hx').2.1.ne (mem_filter.mp hx).2.1.symm
  unfold L ends deg
  rw [← Nat.cast_add, ← card_union_of_disjoint
    (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hd)]
  congr 2
  ext x
  simp only [mem_union,mem_filter,mem_univ,true_and,border,inside]
  constructor
  · intro h
    have e : 0 < L (fl r) x := card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    rcases Nat.eq_zero_or_pos (L r x) with h'|h'
    · exact Or.inl ⟨⟨h',e⟩,h⟩
    · exact Or.inr ⟨⟨h',e⟩,h⟩
  · tauto

theorem size : #(inside r) + #(border r) + #(border (fl r)) ≤ n := by
  have a : Disjoint (inside r) (border r) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact (mem_filter.mp hx).2.1.ne (mem_filter.mp hy).2.1.symm
  have b : Disjoint (inside r ∪ border r) (border (fl r)) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have e := (mem_filter.mp hy).2.1
    rcases mem_union.mp hx with h | h <;> exact (mem_filter.mp h).2.2.ne e.symm
  rw [← card_union_of_disjoint a, ← card_union_of_disjoint b]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem tau :
    (tot r 2 univ : ℤ) = ∑ y ∈ inside r, (L r y : ℤ)*L (fl r) y := by
  rw [← tot_split r 1 1]
  simp only [ch_one,Nat.cast_sum,Nat.cast_mul]
  refine (sum_subset (subset_univ (inside r)) ?_).symm
  intro x _ hx
  simp [inside,L] at hx
  by_cases e : deg r univ x = 0
  · simp [e]
  · simp [hx (Nat.pos_of_ne_zero e)]

theorem beta :
    edges r (inside r) (fun x y => (L r x : ℤ)*L (fl r) y) ≤ tot r 3 univ := by
  rw [← tot_split r 2 1]
  simp only [Nat.cast_sum,Nat.cast_mul,ch_one]
  unfold edges
  rw [sum_comm]
  refine le_trans (sum_le_sum fun y _ => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity))
  rw [← sum_filter,← sum_mul,ch]
  simp only [ch_one,Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ _)) (by intros; positivity))
    (by positivity)

theorem tau_expand :
    (tot r 2 univ : ℤ) = (∑ x ∈ inside r, ends r x * ends (fl r) x) +
      edges r (inside r) (fun x y => (L r x : ℤ) + ends (fl r) y) := by
  have e1 : (∑ x ∈ inside r, (L r x : ℤ)*deg (fl r) (inside r) x) =
      edges r (inside r) (fun x _ => L r x) := by
    unfold edges deg
    exact sum_congr rfl fun x _ => by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  have e2 : (∑ x ∈ inside r, (deg r (inside r) x : ℤ)*ends (fl r) x) =
      edges r (inside r) (fun _ y => ends (fl r) y) := by
    unfold edges deg
    rw [sum_comm]
    exact sum_congr rfl fun y _ => by rw [← sum_filter,sum_const,nsmul_eq_mul]
  have e3 (x : Fin n) :
      (L r x : ℤ)*L (fl r) x = ends r x*ends (fl r) x +
        (L r x : ℤ)*deg (fl r) (inside r) x + (deg r (inside r) x : ℤ)*ends (fl r) x := by
    rw [split_L r,split_L (fl r),rev_inside]
    ring
  rw [tau]
  simp only [e3,sum_add_distrib,e1,e2,add_assoc]
  unfold edges
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  apply congrArg (fun t : ℤ => ends r x * ends (fl r) x + t)
  exact sum_congr rfl fun y _ => by split <;> simp

variable [IsTrans (Fin n) r] [Std.Irrefl r]
theorem ends_bound {v : Fin n} (hv : v ∈ inside r) :
    1 ≤ ends r v ∧ ends r v ≤ #(border r) := by
  have p := (mem_filter.mp hv).2.1
  obtain ⟨x,hx,hmin⟩ := (univ.filter fun x => r x v).exists_min_image (L r) (card_pos.mp p)
  have hxv := (mem_filter.mp hx).2
  have e : L r x = 0 := by
    by_contra! he
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
    have h := (mem_filter.mp hy).2
    exact (deg_lt r (mem_univ _) h).not_ge
      (hmin y (mem_filter.mpr ⟨mem_univ _,_root_.trans h hxv⟩))
  have hp : 0 < L (fl r) x := card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hxv⟩⟩
  have e' : 0 < deg r (border r) v := card_pos.mpr
    ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e,hp⟩,hxv⟩⟩
  have := deg_le r (border r) v
  unfold ends
  omega

theorem interior [IsTrans (Fin n) (fl r)] [Std.Irrefl (fl r)] :
    (tot r 2 univ : ℤ) - tot r 3 univ ≤ gain r (inside r) (ends r) (ends (fl r)) := by
  rw [tau_expand,gain]
  have le : edges r (inside r) (fun x y => (L r x : ℤ) + ends (fl r) y) ≤
      edges r (inside r) (fun x y => 1-(ends r x-1)*(ends (fl r) y-1)) +
      edges r (inside r) (fun x y => (L r x : ℤ)*L (fl r) y) := by
    unfold edges
    rw [← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun y hy => ?_
    split
    · have ha := (ends_bound r hx).1
      have hd := (ends_bound (fl r) (v := y) (by rwa [rev_inside])).1
      dsimp only
      rw [split_L r,split_L (fl r)]
      nlinarith
    · simp
  have := beta r
  omega

end Myers.Three.Tri
