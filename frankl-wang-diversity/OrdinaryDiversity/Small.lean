module

public import OrdinaryDiversity.Shadow

@[expose] public section

open Finset
namespace FranklWang
variable {n : ℕ} {F : Family n} {a b c : Fin n}

def through (F : Family n) (a : Fin n) := F.filter fun A => a ∈ A
def co (F : Family n) (a b : Fin n) := through F a ∩ through F b
def cover (F : Family n) (a b : Fin n) := ∀ A ∈ F, a ∈ A ∨ b ∈ A

@[simp] theorem mem_through {A : Finset (Fin n)} :
    A ∈ through F a ↔ A ∈ F ∧ a ∈ A := mem_filter
@[simp] theorem mem_avoiding {A : Finset (Fin n)} :
    A ∈ avoiding F a ↔ A ∈ F ∧ a ∉ A := mem_filter
@[simp] theorem mem_co {A : Finset (Fin n)} :
    A ∈ co F a b ↔ A ∈ F ∧ a ∈ A ∧ b ∈ A := by simp [co]; tauto

theorem count_split (F : Family n) (a b : Fin n) :
    #(co F a b) + #(avoiding F a ∩ through F b) = #(through F b) := by
  have e : co F a b = (through F b).filter (fun A => a ∈ A) := by ext; simp; tauto
  have g : avoiding F a ∩ through F b = (through F b).filter (fun A => a ∉ A) := by
    ext; simp; tauto
  rw [e,g,card_filter_add_card_filter_not]

theorem get_three {A : Finset (Fin n)} (hc : #A = 3) (ha : a ∈ A) :
    ∃ b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ A = {a,b,c} := by
  obtain ⟨b,c,h,e⟩ := card_eq_two.mp (show #(A.erase a) = 2 by rw [card_erase_of_mem ha,hc])
  have h' := notMem_erase a A
  rw [e] at h'
  simp at h'
  exact ⟨b,c,h'.1,h'.2,h, by rw [← e,insert_erase ha]⟩

theorem upper_of_covers (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (p : cover F a b) (q : cover F a c) (r : cover F b c) :
    upper F {a,b,c} := by
  intro A h
  apply one_lt_card.mpr
  have := p A h
  have := q A h
  have := r A h
  simp only [mem_inter,mem_insert,mem_singleton]
  grind

theorem two_others (hf : intersecting F) (h : ({a,b,c} : Finset _) ∈ F) :
    avoiding F a ⊆ (avoiding F a ∩ through F b) ∪ (avoiding F a ∩ through F c) := by
  intro A ha
  obtain ⟨x,hx,hx'⟩ := hf _ h A (mem_avoiding.mp ha).1
  simp at hx ha ⊢
  grind

theorem codegree (hu : uniform F 3) (hf : intersecting F) (hne : a ≠ b)
    {A : Finset (Fin n)} (h : A ∈ F) (ha : a ∉ A) (hb : b ∉ A) :
    co F a b ⊆ A.image (fun x => ({a,b,x} : Finset _)) := by
  intro X hx
  obtain ⟨hm,ha',hb'⟩ := mem_co.mp hx
  obtain ⟨x,g,g'⟩ := hf A h X hm
  refine mem_image.mpr ⟨x,g,eq_of_subset_of_card_le ?_ ?_⟩
  · simp [insert_subset_iff,ha',hb',g']
  · have hax : a ≠ x := by grind
    have hbx : b ≠ x := by grind
    simp [hu X hm,hne,hax,hbx]

theorem high_cover (hu : uniform F 3) (hf : intersecting F) (hne : a ≠ b)
    (h : 3 < #(co F a b)) : cover F a b := by
  intro A ha
  by_contra! g
  have e := (card_le_card (codegree hu hf hne ha g.1 g.2)).trans card_image_le
  rw [hu A ha] at e
  omega

theorem cover_case (hu : uniform F 3) (hf : intersecting F)
    (hl : ∀ i, 9 ≤ #(avoiding F i)) (hne : a ≠ b) (h : cover F a b) :
    ∃ T, #T = 3 ∧ upper F T := by
  obtain ⟨A,hA⟩ := card_pos.mp (show 0 < #(avoiding F a) by have := hl a; omega)
  obtain ⟨hm,ha⟩ := mem_avoiding.mp hA
  obtain ⟨c,d,hbc,hbd,hcd,rfl⟩ := get_three (hu A hm) ((h A hm).resolve_left ha)
  have hs := two_others hf hm
  have g : avoiding F b ⊆ co F a c ∪ co F a d := by
    intro X hx
    have := (h X (mem_avoiding.mp hx).1).resolve_right (mem_avoiding.mp hx).2
    have := hs hx
    simp_all only [mem_union,mem_inter,mem_avoiding,mem_through,mem_co]
    tauto
  have aux : ∃ x, b ≠ x ∧ a ≠ x ∧ cover F a x := by
    have e := (hl b).trans ((card_le_card g).trans (card_union_le _ _))
    simp at ha
    by_cases hc : 3 < #(co F a c)
    · exact ⟨c,hbc,ha.2.1,high_cover hu hf ha.2.1 hc⟩
    exact ⟨d,hbd,ha.2.2,high_cover hu hf ha.2.2 (by omega)⟩
  obtain ⟨x,hbx,hax,hx⟩ := aux
  have sub : avoiding F a ⊆ co F b x := by
    intro X hX
    obtain ⟨m,g⟩ := mem_avoiding.mp hX
    exact mem_co.mpr ⟨m,(h X m).resolve_left g,(hx X m).resolve_left g⟩
  have h' := (hl a).trans (card_le_card sub)
  exact ⟨{a,b,x},by simp [hne,hax,hbx],upper_of_covers hne hax hbx h hx
    (high_cover hu hf hbx (by omega))⟩

theorem degree_sum (hf : intersecting F) {x y z : Fin n}
    (hm : ({x,y,z} : Finset _) ∈ F) (a : Fin n) :
    #(through F a) ≤ #(co F a x) + #(co F a y) + #(co F a z) := by
  have sub : through F a ⊆ (co F a x ∪ co F a y) ∪ co F a z := by
    intro X h
    obtain ⟨b,g,g'⟩ := hf _ hm X (mem_through.mp h).1
    simp at g h ⊢
    grind
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

theorem deg_bound (hu : uniform F 3) (hf : intersecting F) {d : ℕ}
    (hd : ∀ i j, i ≠ j → #(co F i j) ≤ d) (hl : ∀ i, 9 ≤ #(avoiding F i))
    (a : Fin n) : #(through F a) ≤ d+d+d := by
  obtain ⟨A,hA⟩ := card_pos.mp (show 0 < #(avoiding F a) by have := hl a; omega)
  obtain ⟨hm,ha⟩ := mem_avoiding.mp hA
  obtain ⟨x,y,z,_,_,_,rfl⟩ := card_eq_three.mp (hu A hm)
  simp at ha
  exact (degree_sum hf hm a).trans (Nat.add_le_add
    (Nat.add_le_add (hd a x ha.1) (hd a y ha.2.1)) (hd a z ha.2.2))

theorem no_three (hu : uniform F 3) (hf : intersecting F)
    (hl : ∀ i, 9 ≤ #(avoiding F i)) (hn : ∀ i j, i ≠ j → ¬cover F i j) :
    ∀ i j, i ≠ j → #(co F i j) ≤ 2 := by
  have hd : ∀ i j, i ≠ j → #(co F i j) ≤ 3 := by
    intro i j h
    exact le_of_not_gt fun g => hn i j h (high_cover hu hf h g)
  intro i j h
  by_contra! hg
  let rest := avoiding F i ∩ avoiding F j
  have eq : ∀ A ∈ rest, A.image (fun x => ({i,j,x} : Finset _)) = co F i j := by
    intro A ha
    obtain ⟨g,g'⟩ := mem_inter.mp ha
    obtain ⟨hm,hi⟩ := mem_avoiding.mp g
    apply Eq.symm
    apply eq_of_subset_of_card_le (codegree hu hf h hm hi (mem_avoiding.mp g').2)
    exact card_image_le.trans (by rw [hu A hm]; omega)
  have one : #rest ≤ 1 := by
    apply card_le_one.mpr
    intro A ha B hb
    have g := (eq A ha).trans (eq B hb).symm
    apply eq_of_subset_of_card_le
    · intro x hx
      have m : ({i,j,x} : Finset _) ∈ A.image (fun y => ({i,j,y} : Finset _)) := mem_image.mpr ⟨x,hx,rfl⟩
      rw [g] at m
      obtain ⟨y,hy,e⟩ := mem_image.mp m
      have hx' : x ∈ ({i,j,y} : Finset _) := by rw [e]; simp
      simp [rest] at ha hx'
      grind
    · rw [hu A (mem_avoiding.mp (mem_inter.mp ha).1).1,
          hu B (mem_avoiding.mp (mem_inter.mp hb).1).1]
  have sub : avoiding F i ⊆ (avoiding F i ∩ through F j) ∪ rest := by
    intro X hX
    simp [rest] at hX ⊢
    tauto
  have := (hl i).trans ((card_le_card sub).trans (card_union_le _ _))
  have := count_split F i j
  have := deg_bound hu hf hd hl j
  omega

theorem triple_rank (hu : uniform F 3) (hf : intersecting F)
    (hl : large F 3) (hn : 12 ≤ n) : ∃ T, #T = 3 ∧ upper F T := by
  have h9 : ∀ i, 9 ≤ #(avoiding F i) := by
    intro i
    apply le_trans _ (hl i)
    simp [bound]; omega
  by_cases h : ∃ a b, a ≠ b ∧ cover F a b
  · obtain ⟨a,b,hab,hc⟩ := h
    exact cover_case hu hf h9 hab hc
  have hd := no_three hu hf h9 (fun i j hne g => h ⟨i,j,hne,g⟩)
  obtain ⟨a,_,hmax⟩ := exists_max_image univ (fun i => #(through F i))
    ⟨⟨0,by omega⟩,mem_univ _⟩
  have h6 := deg_bound hu hf hd h9 a
  have key : ∀ b, #(avoiding F a ∩ through F b) ≤ 4 ∨ #(co F a b) = 0 := by
    intro b
    have := hmax b (mem_univ _)
    have := count_split F a b
    by_cases g : #(avoiding F a ∩ through F b) ≤ 4
    · exact Or.inl g
    obtain ⟨X,hX⟩ := card_pos.mp (show 0 < #(avoiding F a ∩ through F b) by omega)
    obtain ⟨p,q⟩ := mem_inter.mp hX
    obtain ⟨m,ha⟩ := mem_avoiding.mp p
    obtain ⟨y,z,_,_,_,rfl⟩ := get_three (hu X m) (mem_through.mp q).2
    simp at ha
    have := degree_sum hf m a
    have := hd a y ha.2.1
    have := hd a z ha.2.2
    omega
  have hp : 0 < #(through F a) := by
    obtain ⟨X,hX⟩ := card_pos.mp (show 0 < #(avoiding F a) by have := h9 a; omega)
    have hm := (mem_avoiding.mp hX).1
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < #X by rw [hu X hm]; decide)
    exact lt_of_lt_of_le (card_pos.mpr ⟨X,mem_through.mpr ⟨hm,hb⟩⟩) (hmax b (mem_univ _))
  obtain ⟨X,hX⟩ := card_pos.mp hp
  obtain ⟨m,ha⟩ := mem_through.mp hX
  have four : ∀ b ∈ X, #(avoiding F a ∩ through F b) ≤ 4 := by
    intro b hb
    exact (key b).resolve_right (ne_of_gt (card_pos.mpr ⟨X,mem_co.mpr ⟨m,ha,hb⟩⟩))
  obtain ⟨b,c,_,_,_,rfl⟩ := get_three (hu X m) ha
  have := (h9 a).trans ((card_le_card (two_others hf m)).trans (card_union_le _ _))
  have := four b (by simp)
  have := four c (by simp)
  omega

theorem edge_rank (hu : uniform F 2) (hf : intersecting F)
    (hl : large F 2) (hn : 8 ≤ n) : ∃ T, #T = 3 ∧ upper F T := by
  have pos (a : Fin n) : (avoiding F a).Nonempty := by
    apply card_pos.mp
    exact lt_of_lt_of_le (by simp [bound]) (hl a)
  have cv : ∀ x y, ({x,y} : Finset _) ∈ F → cover F x y := by
    intro x y h A g
    obtain ⟨a,hx,ha⟩ := hf _ h A g
    simp at hx
    grind
  obtain ⟨X,hX⟩ := pos ⟨0,by omega⟩
  have m := (mem_avoiding.mp hX).1
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (hu X m)
  have pair : ∀ x y, ({x,y} : Finset _) ∈ F → ∃ z, x ≠ z ∧ y ≠ z ∧ ({y,z} : Finset _) ∈ F := by
    intro x y h
    obtain ⟨Y,hY⟩ := pos x
    obtain ⟨g,hx⟩ := mem_avoiding.mp hY
    have hy := (cv x y h Y g).resolve_left hx
    obtain ⟨z,hz⟩ := card_eq_one.mp (show #(Y.erase y) = 1 by rw [card_erase_of_mem hy,hu Y g])
    have e : Y = {y,z} := by rw [← hz,insert_erase hy]
    have := notMem_erase y Y
    rw [hz] at this
    rw [e] at hx g
    simp at hx this
    exact ⟨z,hx.2,this,g⟩
  obtain ⟨c,hac,hbc,hc⟩ := pair a b m
  obtain ⟨d,hbd,had,hd⟩ := pair b a (by rwa [pair_comm])
  have e := cv b c hc _ hd
  simp [Ne.symm hab, hbd, Ne.symm hac] at e
  subst d
  exact ⟨{a,b,c},by simp [hab,hac,hbc],upper_of_covers hab hac hbc
    (cv a b m) (cv a c hd) (cv b c hc)⟩

def conclusion (F : Family n) (k : ℕ) :=
  (∃ i, #(avoiding F i) ≤ bound n k) ∧
  (exactDiversity F k ↔ ∃ T, #T = 3 ∧ extremal F k T)

theorem of_large_upper {k : ℕ} (hk : 2 ≤ k) (hn : 4*k ≤ n) (hu : uniform F k)
    (route : large F k → ∃ T, #T = 3 ∧ upper F T) : conclusion F k := by
  have necessary (hl : large F k) : ∃ T, #T = 3 ∧ extremal F k T := by
    obtain ⟨T,ht,g⟩ := route hl
    exact ⟨T,ht,force_exact hk hu ht g hl⟩
  have suff : (∃ T, #T = 3 ∧ extremal F k T) → exactDiversity F k := by
    rintro ⟨T,ht,g⟩
    exact sufficient hk hn hu ht g
  refine ⟨?_,fun h => necessary h.1,suff⟩
  by_cases hl : large F k
  · obtain ⟨i,hi⟩ := (suff (necessary hl)).2
    exact ⟨i,hi.le⟩
  unfold large at hl
  push Not at hl
  obtain ⟨i,hi⟩ := hl
  exact ⟨i,hi.le⟩

theorem franklWang_small {k : ℕ} (hk : 2 ≤ k) (hn : 4*k ≤ n) (hu : uniform F k)
    (hf : intersecting F) (hs : k ≤ 3) : conclusion F k := by
  apply of_large_upper hk hn hu
  rcases (show k = 2 ∨ k = 3 by omega) with rfl | rfl
  · exact fun hl => edge_rank hu hf hl hn
  · exact fun hl => triple_rank hu hf hl hn

end FranklWang
