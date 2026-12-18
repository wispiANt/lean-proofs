module

public import ThreeWise.Constructions

@[expose] public section

open Finset
namespace ThreeWise
variable {n t u : ℕ} {F G H : Family n}

/-- Three greedy choices suffice to cover the entire support for u ≤ 2. -/
theorem small_cover (hu : u ≤ 2) (h : Cross u F F F) :
    ∃ W : Finset (Fin n), W.card ≤ u ∧ F ⊆ W.powerset := by
  by_contra bad
  have grow (W : Finset (Fin n)) (hw : W.card ≤ u) :
      ∃ X ∈ F, W.card < (W ∪ X).card := by
    by_contra stop
    apply bad
    refine ⟨W,hw,fun X hx => mem_powerset.mpr ?_⟩
    have le : (W ∪ X).card ≤ W.card := le_of_not_gt (fun hlt => stop ⟨X,hx,hlt⟩)
    exact (show X ⊆ W ∪ X from subset_union_right).trans
      (eq_of_subset_of_card_le subset_union_left le).symm.subset
  obtain ⟨X,hx,h1⟩ := grow ∅ (by simp)
  simp only [empty_union,card_empty] at h1
  have hx' := h X hx X hx X hx
  simp only [union_idempotent] at hx'
  obtain ⟨Y,hy,h2⟩ := grow X hx'
  have hy' := h X hx Y hy Y hy
  rw [union_assoc,union_idempotent] at hy'
  obtain ⟨Z,hz,h3⟩ := grow (X ∪ Y) hy'
  have := h X hx Y hy Z hz
  omega

theorem small_D (hu : n-t ≤ 2) : D n t = 2^(n-t) := by
  have h : radii n t = {0} := by
    ext i
    rw [mem_radii,mem_singleton]
    omega
  simp [D,h,value,S]

/-- All of Theorem 1 for t = n, n-1 or n-2 in its stated domain. -/
theorem small_budget (ht : t ≤ n) (hu : n-t ≤ 2) (hf : Intersects t F) :
    F.card ≤ D n t ∧ (F.card = D n t ↔ OptimalForm t F) := by
  obtain ⟨W,hw,hs⟩ := small_cover hu ((intersection_iff ht F).mp hf)
  obtain ⟨B,hb,_,he⟩ := exists_subsuperset_card_eq (subset_univ W) hw
    (by rw [card_fin]; omega)
  have hsub : dual F ⊆ B.powerset := fun X hx =>
    mem_powerset.mpr ((mem_powerset.mp (hs hx)).trans hb)
  have hc : Bᶜ.card = t+3*0 := by rw [card_compl,Fintype.card_fin,he]; omega
  have hb' : dual F ⊆ ball Bᶜ 0 := by simpa only [rank_zero,compl_compl] using hsub
  have heq : (ball Bᶜ 0).card = D n t := by
    rw [rank_zero,compl_compl,card_powerset,he,small_D hu]
  have hh := card_le_card hb'
  rw [card_dual,heq] at hh
  refine ⟨hh,fun h => ?_,fun h => (optimal_attains ht h).2⟩
  refine ⟨0,by simp,by simp [small_D hu,value,S],Bᶜ,hc,?_⟩
  have eq := eq_of_subset_of_card_le hb' (by rw [heq,card_dual,h])
  rw [← dual_omissions] at eq
  simpa only [dual_dual] using congrArg dual eq

theorem zero_cross (h : Admissible 0 F G H) :
    F = {∅} ∧ G = {∅} ∧ H = {∅} := by
  obtain ⟨⟨X,hx⟩,⟨Y,hy⟩,⟨Z,hz⟩,hc⟩ := h
  have he (A : Finset (Fin n)) (ha : A ∈ F) (B) (hb : B ∈ G) (C) (hh : C ∈ H) :
      A = ∅ ∧ B = ∅ ∧ C = ∅ := by
    simpa [and_assoc] using hc A ha B hb C hh
  have helper (L : Family n) (A) (ha : A ∈ L) (e : ∀ B ∈ L, B = ∅) : L = {∅} := by
    have h0 := e A ha
    subst A
    ext B
    rw [mem_singleton]
    exact ⟨e B,fun h => h.symm ▸ ha⟩
  exact ⟨helper F X hx (fun A ha => (he A ha Y hy Z hz).1),
    helper G Y hy (fun B hb => (he X hx B hb Z hz).2.1),
    helper H Z hz (fun C hh => (he X hx Y hy C hh).2.2)⟩

theorem zero_product (h : Admissible 0 F G H) :
    F.card*G.card*H.card = M n 0 ∧ Canonical 0 F G H ∧
    F = ball (initial n n) 0 ∧ G = ball (initial n n) 0 ∧ H = ball (initial n n) 0 := by
  obtain ⟨rfl,rfl,rfl⟩ := zero_cross h
  have hm : M n 0 = 1 := by
    have hp : params 0 = {(0,0,0,0)} := by
      ext ⟨l,a,b,c⟩
      simp [and_assoc]; omega
    simp [M,hp,productValue,S]
  have hi : initial n n = univ := by ext i; simp [initial]
  have hb : ball (univ : Finset (Fin n)) 0 = {∅} := by simp [rank_zero]
  rw [hi,hb]
  refine ⟨by simp [hm],⟨0,0,0,0,by simp,by simp [hm,productValue,S],univ,
    by simp,hb.symm,hb.symm,hb.symm⟩,rfl,rfl,rfl⟩

end ThreeWise
