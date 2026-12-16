module

public import Mathlib.Combinatorics.SetFamily.KruskalKatona

@[expose] public section

open Finset
namespace FranklWang
variable {n k : ℕ}
abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def avoiding (F : Family n) (i : Fin n) := F.filter fun A => i ∉ A
def bound (n k : ℕ) := (n-3).choose (k-2)
def uniform (F : Family n) (k : ℕ) := ∀ A ∈ F, #A = k
def large (F : Family n) (k : ℕ) := ∀ i, bound n k ≤ #(avoiding F i)
def upper (F : Family n) (T : Finset (Fin n)) := ∀ A ∈ F, 2 ≤ #(A ∩ T)
def extremal (F : Family n) (k : ℕ) (T : Finset (Fin n)) :=
  upper F T ∧ ∀ A : Finset (Fin n), #A = k → #(A ∩ T) = 2 → A ∈ F
def exactDiversity (F : Family n) (k : ℕ) :=
  large F k ∧ ∃ i, #(avoiding F i) = bound n k

variable {F : Family n} {T R U : Finset (Fin n)}

def fiber (k : ℕ) (T R U : Finset (Fin n)) : Family n :=
  univ.filter fun A => #A = k ∧ A ∩ T = R ∧ A \ T ⊆ U

@[simp] theorem mem_fiber {A : Finset (Fin n)} :
    A ∈ fiber k T R U ↔ #A = k ∧ A ∩ T = R ∧ A \ T ⊆ U := by simp [fiber]

theorem fiber_card (hk : 2 ≤ k) (hr : #R = 2) (ht : R ⊆ T) (hu : Disjoint U T) :
    #(fiber k T R U) = (#U).choose (k-2) := by
  rw [← card_powersetCard]
  apply card_nbij' (fun A => A \ T) (fun B => R ∪ B)
  · intro A h
    obtain ⟨ha,he,hs⟩ := mem_fiber.mp h
    have := card_inter_add_card_sdiff A T
    rw [he,hr] at this
    exact mem_powersetCard.mpr ⟨hs, by dsimp; omega⟩
  · intro B h
    obtain ⟨hb,hc⟩ := mem_powersetCard.mp h
    have hd := hu.mono_left hb
    apply mem_fiber.mpr
    refine ⟨?_, ?_, ?_⟩
    · rw [card_union_of_disjoint (hd.symm.mono_left ht),hr,hc]
      omega
    · rw [union_inter_distrib_right, inter_eq_left.mpr ht, disjoint_iff_inter_eq_empty.mp hd,
          union_empty]
    · intro i hi
      obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
      exact hb ((mem_union.mp hi).resolve_left fun h => hni (ht h))
  · intro A h
    change R ∪ (A \ T) = A
    rw [← (mem_fiber.mp h).2.1 ]
    ext; simp; tauto
  · intro B h
    have hd := hu.mono_left (mem_powersetCard.mp h).1
    change (R ∪ B) \ T = B
    ext i
    simp only [mem_sdiff,mem_union]
    exact ⟨fun ⟨h,g⟩ => h.resolve_left fun a => g (ht a),
      fun h => ⟨Or.inr h, disjoint_left.mp hd h⟩⟩

theorem avoid_sub (hf : uniform F k) (ht : #T = 3) (hu : upper F T) {i} (hi : i ∈ T) :
    avoiding F i ⊆ fiber k T (T.erase i) Tᶜ := by
  intro A h
  obtain ⟨ha,hn⟩ := mem_filter.mp h
  apply mem_fiber.mpr
  refine ⟨hf A ha, eq_of_subset_of_card_le ?_ ?_, fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2⟩
  · intro x hx
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,h₂⟩
  · rw [card_erase_of_mem hi,ht]
    exact hu A ha

theorem main_card (hk : 2 ≤ k) (ht : #T = 3) {i} (hi : i ∈ T) :
    #(fiber k T (T.erase i) Tᶜ) = bound n k := by
  rw [fiber_card hk (by rw [card_erase_of_mem hi,ht]) (erase_subset _ _) disjoint_compl_left,
    card_compl, Fintype.card_fin, ht]
  rfl

theorem force_exact (hk : 2 ≤ k) (hf : uniform F k) (ht : #T = 3)
    (hu : upper F T) (hl : large F k) : extremal F k T := by
  refine ⟨hu, fun A ha he => ?_⟩
  have h := card_inter_add_card_sdiff T A
  rw [inter_comm,he,ht] at h
  obtain ⟨i,hi⟩ := card_eq_one.mp (show #(T \ A) = 1 by omega)
  have hmem := mem_sdiff.mp (show i ∈ T \ A by rw [hi]; simp)
  have eq := eq_of_subset_of_card_le (avoid_sub hf ht hu hmem.1)
    (by rw [main_card hk ht hmem.1]; exact hl i)
  suffices A ∈ avoiding F i from (mem_filter.mp this).1
  rw [eq,mem_fiber]
  refine ⟨ha, ?_, fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2⟩
  ext x
  have hx := Finset.ext_iff.mp hi x
  simp at hx ⊢
  grind

theorem outside_choose (hk : 2 ≤ k) (hn : 4*k ≤ n) :
    bound n k ≤ (n-4).choose (k-2) + (n-4).choose (k-2) := by
  unfold bound
  rw [show n-3 = (n-4).succ by omega]
  cases h : k-2 with
  | zero => simp
  | succ r =>
    rw [Nat.choose_succ_succ]
    exact Nat.add_le_add_right (Nat.choose_le_succ_of_lt_half_left (by omega)) _

theorem sufficient (hk : 2 ≤ k) (hn : 4*k ≤ n) (hf : uniform F k)
    (ht : #T = 3) (he : extremal F k T) : exactDiversity F k := by
  have eq : ∀ i ∈ T, #(avoiding F i) = bound n k := by
    intro i hi
    rw [← main_card hk ht hi]
    apply congrArg Finset.card
    apply Subset.antisymm (avoid_sub hf ht he.1 hi)
    intro A ha
    obtain ⟨hc,hr,_⟩ := mem_fiber.mp ha
    exact mem_filter.mpr ⟨he.2 A hc (by rw [hr,card_erase_of_mem hi,ht]),
      fun h => notMem_erase i T (hr ▸ mem_inter.mpr ⟨h,hi⟩ : i ∈ T.erase i)⟩
  obtain ⟨a,b,c,hab,hac,hbc,hT⟩ := card_eq_three.mp ht
  have ha : a ∈ T := by simp [hT]
  have hb : b ∈ T := by simp [hT]
  refine ⟨fun i => ?_,a,eq a ha⟩
  by_cases hi : i ∈ T
  · exact (eq i hi).ge
  let V := Tᶜ.erase i
  have hv : #V = n-4 := by
    unfold V
    rw [card_erase_of_mem (mem_compl.mpr hi),card_compl,Fintype.card_fin,ht]
    omega
  have hd : Disjoint V T := disjoint_compl_left.mono_left (erase_subset _ _)
  have pair : ∀ x ∈ T, #(fiber k T (T.erase x) V) = (n-4).choose (k-2) ∧
      fiber k T (T.erase x) V ⊆ avoiding F i := by
    intro x hx
    constructor
    · rw [fiber_card hk (by rw [card_erase_of_mem hx,ht]) (erase_subset _ _) hd,hv]
    intro A h
    obtain ⟨hc,hr,hs⟩ := mem_fiber.mp h
    exact mem_filter.mpr ⟨he.2 A hc (by rw [hr,card_erase_of_mem hx,ht]),
      fun h => notMem_erase i Tᶜ (hs (mem_sdiff.mpr ⟨h,hi⟩))⟩
  have dis : Disjoint (fiber k T (T.erase a) V) (fiber k T (T.erase b) V) := by
    apply disjoint_left.mpr
    intro A h g
    have e := (mem_fiber.mp h).2.1.symm.trans (mem_fiber.mp g).2.1
    exact notMem_erase a T (e.symm ▸ mem_erase.mpr ⟨hab,ha⟩ : a ∈ T.erase a)
  refine le_trans ?_ (card_le_card (union_subset (pair a ha).2 (pair b hb).2))
  rw [card_union_of_disjoint dis,(pair a ha).1,(pair b hb).1]
  exact outside_choose hk hn

def up (F : Family n) (t : ℕ) : Family n :=
  univ.filter fun B => #B = t ∧ ∃ A ∈ F, A ⊆ B

theorem descend {t : ℕ} (hf : uniform F k) (ht : #T = 3) (ha : k ≤ t)
    (hb : t ≤ n-3) (hu : upper (up F t) T) : upper F T := by
  intro A h
  have hc : t ≤ #(A ∪ Tᶜ) := by
    refine le_trans ?_ (card_le_card subset_union_right)
    rwa [card_compl,Fintype.card_fin,ht]
  obtain ⟨B,hs,hb',he⟩ := exists_subsuperset_card_eq subset_union_left
    ((hf A h).le.trans ha) hc
  apply le_trans (hu B (by simp only [up,mem_filter,mem_univ,true_and]; exact ⟨he,A,h,hs⟩))
  apply card_le_card
  intro i hi
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
  exact mem_inter.mpr ⟨(mem_union.mp (hb' h₁)).resolve_right
    (fun e => mem_compl.mp e h₂),h₂⟩

end FranklWang
