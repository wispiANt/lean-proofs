module

public import KochNarayan.Charges

@[expose] public section

namespace KN.Net
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] (M : Net V)

/-- One ordered pair per undirected edge, oriented from false to true. -/
def edges : ℤ := ∑ x, ∑ y, bit (M.col x = false ∧ M.col y = true ∧ M.G x y)
def N : ℤ := Fintype.card V - (M.D.card : ℤ)
def rect (s t : Finset V) := ∑ x ∈ s, ∑ y ∈ t, bit (M.G x y)
def holes (s t : Finset V) := ∑ x ∈ s, ∑ y ∈ t, bit (¬M.G x y)

lemma sideSum (c : Bool) (f : V → ℤ) :
    (∑ x ∈ univ.filter (fun x => M.col x = c), f x) =
      (∑ i ∈ M.A c, f i) + ∑ x ∈ M.U (!c), f x := by
  have h : univ.filter (fun x => M.col x = c) = M.A c ∪ M.U (!c) := by
    ext x; simp only [mem_filter,mem_univ,true_and,mem_union,ma,mu]; grind
  rw [h,sum_union (by
    apply disjoint_left.mpr; intro x hx hy; exact (mu.mp hy).1 (ma.mp hx).1)]

omit [Fintype V] in
lemma rect_rev (s t : Finset V) : M.rect s t = M.rect t s := by
  unfold rect; rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [M.rev]

lemma decomp (c : Bool) :
    M.edges = M.rect (M.A c) (M.A (!c)) + M.rect (M.A c) (M.U c) +
      M.rect (M.A (!c)) (M.U (!c)) + M.rect (M.U c) (M.U (!c)) := by
  let B := fun c => univ.filter fun x => M.col x = c
  have e : M.edges = M.rect (B false) (B true) := by
    unfold edges rect B
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    rw [sum_filter]
    by_cases h : M.col x = false
    · simp only [h,true_and,if_true]
      apply sum_congr rfl
      intro y _
      by_cases k : M.col y = true <;> simp [k,bit]
    simp [h,bit]
  have t : M.edges = M.rect (B c) (B (!c)) := by
    cases c
    · exact e
    exact e.trans (M.rect_rev _ _)
  rw [t]
  unfold rect B
  rw [sideSum]
  simp_rw [M.sideSum (!c),Bool.not_not,sum_add_distrib]
  rw [add_assoc,add_assoc]
  have u := M.rect_rev (M.U (!c)) (M.A (!c))
  have v := M.rect_rev (M.U (!c)) (M.U c)
  unfold rect at u v
  rw [u,v,add_assoc]

omit [Fintype V] in
lemma sizeA (c : Bool) : M.a c + M.a (!c) = M.D.card := by
  have h : M.A c ∪ M.A (!c) = M.D := by ext i; simp only [mem_union,ma]; grind
  have e := card_union_of_disjoint (show Disjoint (M.A c) (M.A (!c)) by
    apply disjoint_left.mpr; simp only [ma]; grind)
  rw [h] at e
  unfold a; omega

lemma sizeU (c : Bool) : (M.U c).card + ((M.U (!c)).card : ℤ) = M.N := by
  have h : M.U c ∪ M.U (!c) = univ \ M.D := by
    ext i; simp only [mem_union,mu,mem_sdiff,mem_univ]; grind
  have e := card_union_of_disjoint (show Disjoint (M.U c) (M.U (!c)) by
    apply disjoint_left.mpr; simp only [mu]; grind)
  rw [h] at e
  have t := card_sdiff_add_card_eq_card (subset_univ M.D)
  rw [card_univ] at t
  unfold N; omega

lemma sumU (c : Bool) (f : V → ℤ) :
    (∑ x ∈ M.U c, f x) =
    (∑ i ∈ M.A c, ∑ x ∈ M.pool i, f x) + ∑ x ∈ M.X c, f x := by
  have e : ∀ i ∈ M.A c, (∑ x ∈ M.pool i, f x) =
      ∑ x ∈ M.U c, if M.I x = {i} then f x else 0 := by
    intro i hi
    rw [← sum_filter]
    congr 1
    ext x
    rw [mem_filter]
    exact ⟨fun h => ⟨poolU hi h,(mp.mp h).2⟩,fun h => mp.mpr ⟨(mu.mp h.1).1,h.2⟩⟩
  rw [sum_congr rfl e,sum_comm,X,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  by_cases h : 2 ≤ (M.I x).card
  · rw [if_pos h,sum_eq_zero (by
      intro i _
      exact if_neg (fun he => by rw [he,card_singleton] at h; omega)),zero_add]
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (M.I x).card = 1 by
    have := card_pos.mpr (existsI (mu.mp hx).1); omega)
  have ai := inside hx (show i ∈ M.I x by rw [hi]; simp)
  rw [if_neg h,add_zero,sum_eq_single_of_mem i ai (by
    intro j _ ne
    exact if_neg (fun hj => ne (by simpa using hj.symm.trans hi))),if_pos hi]

lemma size (c : Bool) : ((M.U c).card : ℤ) = 2*M.a c + M.r c := by
  have h := M.sumU c (fun _ => 1)
  simp only [mass,mul_one] at h
  unfold r a alpha excess
  rw [sum_sub_distrib,mass]; linarith

lemma star (c : Bool) : M.rect (M.A c) (M.U c) =
    (M.U c).card + ∑ x ∈ M.X c, (M.d x - 1) := by
  rw [rect_rev]
  have h : M.rect (M.U c) (M.A c) = ∑ x ∈ M.U c, M.d x := by
    apply sum_congr rfl
    intro x hx
    have e : (M.A c).filter (M.G x) = M.I x := by
      ext i
      rw [mem_filter]
      exact ⟨fun h => mi.mpr ⟨(ma.mp h.1).1,h.2⟩,
        fun h => ⟨inside hx h,(mi.mp h).2⟩⟩
    simp only [bit,← sum_filter,e,mass,mul_one,d]
  rw [h,sumU]
  have p : ∀ i, (∑ x ∈ M.pool i, M.d x) = ∑ _ ∈ M.pool i, (1:ℤ) :=
    fun i => sum_congr rfl fun x hx => by simp [d,(mp.mp hx).2]
  simp_rw [p]
  have e := M.sumU c (fun _ => 1)
  rw [mass,mul_one] at e
  rw [e,sum_sub_distrib]; ring

omit [Fintype V] in
lemma allHoles (s t : Finset V) : M.rect s t + M.holes s t = (s.card : ℤ)*t.card := by
  unfold rect holes
  rw [← sum_add_distrib]
  have h : ∀ p : Prop, bit p + bit (¬p) = 1 := by
    intro p; by_cases e : p <;> simp [bit,e]
  simp_rw [← sum_add_distrib,h,mass,mul_one]

lemma holes_decomp (c : Bool) :
    M.holes (M.U c) (M.U (!c)) =
      (∑ i ∈ M.A c, ∑ j ∈ M.A (!c), M.block i j) +
      (∑ x ∈ M.X c, M.z c x) + (∑ y ∈ M.X (!c), M.z (!c) y) +
      M.holes (M.X c) (M.X (!c)) := by
  have h : ∀ c (s : Finset V), M.holes (M.U c) s =
      (∑ y ∈ s, ∑ i ∈ M.A c, M.miss y i) + M.holes (M.X c) s := by
    intro c s
    unfold holes
    rw [sum_comm, sum_comm (s:=M.X c)]
    simp_rw [M.sumU c,sum_add_distrib]
    congr 1
    exact sum_congr rfl fun y _ => sum_congr rfl fun i _ =>
      sum_congr rfl fun x _ => by rw [M.rev x y]
  have revH : ∀ s t, M.holes s t = M.holes t s := by
    intro s t; unfold holes; rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [M.rev y x]
  rw [h,revH (M.X c),h,revH (M.X (!c)),sumU]
  unfold z block
  rw [Bool.not_not]
  have e : (∑ j ∈ M.A (!c), ∑ v ∈ M.pool j, ∑ i ∈ M.A c, M.miss v i) =
      ∑ i ∈ M.A c, ∑ j ∈ M.A (!c), ∑ v ∈ M.pool j, M.miss v i := by
    rw [sum_comm (s:=M.A c)]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [e]; ring

lemma shared (c : Bool) :
    (∑ x ∈ M.X c, ∑ y ∈ M.X (!c), M.charge x y) +
    (∑ y ∈ M.X (!c), ∑ x ∈ M.X c, M.charge y x) ≤ M.holes (M.X c) (M.X (!c)) := by
  rw [sum_comm (s:=M.X (!c)),← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y hy
  have h := exclusive hx hy
  rw [charge,charge,M.rev y x]
  unfold bit; split_ifs <;> grind

lemma ledger (c : Bool) :
    M.edges + M.holes (M.X c) (M.X (!c)) = M.N + H (M.a c) (M.a (!c)) (M.r c) (M.r (!c)) - M.L c +
      M.K c + M.K (!c) +
      (∑ x ∈ M.X c, ∑ y ∈ M.X (!c), M.charge x y) +
      (∑ y ∈ M.X (!c), ∑ x ∈ M.X c, M.charge y x) := by
  have p := M.allHoles (M.U c) (M.U (!c))
  rw [holes_decomp,size,size] at p
  have e : M.L c = (∑ i ∈ M.A c, ∑ j ∈ M.A (!c), M.block i j) -
      2*M.a c*M.a (!c) - M.rect (M.A c) (M.A (!c)) := by
    unfold L loss rect a
    simp_rw [sum_sub_distrib,mass]; ring
  have u : ∀ c, M.K c = (∑ x ∈ M.X c, (M.d x - 1)) - (∑ x ∈ M.X c, M.z c x)
      - ∑ x ∈ M.X c, ∑ y ∈ M.X (!c), M.charge x y := by
    intro c; unfold K k cost
    simp_rw [sum_sub_distrib,sum_add_distrib]; ring
  rw [decomp M c,star,star,e,u,u,Bool.not_not]
  unfold H
  linarith [M.sizeU c]

lemma accounting (c : Bool) :
    M.edges ≤ M.N + H (M.a c) (M.a (!c)) (M.r c) (M.r (!c)) - M.L c +
      M.K c + M.K (!c) := by
  linarith [M.ledger c, M.shared c]

lemma params (c : Bool) : M.r c + M.r (!c) =
    (Fintype.card V : ℤ) - 3*M.D.card := by
  have h := M.sizeU c
  rw [size,size,N] at h
  linarith [M.sizeA c]

end
end KN.Net
