module

public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Tauto
public import Brace.Definitions
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.SymmDiff

@[expose] public section

/-! The half endpoint via random flips of whole blocks of a minimum cover. -/
open Finset EF
open scoped symmDiff
namespace Brace
section Cube
variable {α : Type} [Fintype α] [DecidableEq α]

omit [Fintype α] in
private theorem near (F : Finset (Finset α)) (X U : Finset α)
    (h : ∀ Z ∈ F, (X ∆ Z).card ≤ 1 ∧ X ∆ Z ⊆ U) :
    F.card ≤ U.card + 1 := by
  have hs : F ⊆ insert X (U.image fun i => X ∆ {i}) := by
    intro Z hz
    obtain ⟨hb, hu⟩ := h Z hz
    rcases Nat.eq_zero_or_pos (X ∆ Z).card with e | e
    · exact mem_insert.mpr (.inl (symmDiff_eq_empty.mp (card_eq_zero.mp e)).symm)
    obtain ⟨i, hi⟩ := card_eq_one.mp (show (X ∆ Z).card = 1 by omega)
    refine mem_insert.mpr (.inr (mem_image.mpr ⟨i, hu (by simp [hi]), ?_⟩))
    rw [← hi]
    ext a
    simp only [mem_symmDiff]
    tauto
  exact (card_le_card hs).trans ((card_insert_le ..).trans (Nat.add_le_add_right card_image_le _))

omit [Fintype α] in
private theorem fixed (X Y : Finset α) (i j : α) (hij : i ≠ j)
    (h : (X ∆ Y).card ≤ 2) (hi : i ∈ X ∆ Y) (hj : j ∈ X ∆ Y) :
    X ∆ Y = {i,j} := by
  apply Eq.symm
  exact eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj)) (by simpa [hij] using h)

set_option maxHeartbeats 1600000 in
private theorem cube (F : Finset (Finset α)) (hk : 3 ≤ Fintype.card α)
    (h : ∀ X ∈ F, ∀ Y ∈ F, (X ∆ Y).card ≤ 2) :
    F.card ≤ Fintype.card α + 1 := by
  classical
  by_cases he : ∃ X ∈ F, ∃ Y ∈ F, (X ∆ Y).card = 2
  case neg =>
    by_cases hf : F.Nonempty
    · obtain ⟨X,hX⟩ := hf
      rw [← card_univ]
      apply near F X
      intro Z hZ
      exact ⟨Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (h X hX Z hZ) (fun e => he ⟨X,hX,Z,hZ,e⟩)),
        subset_univ _⟩
    · simp [not_nonempty_iff_eq_empty.mp hf]
  obtain ⟨X,hX,Y,hY,hxy⟩ := he
  obtain ⟨i,j,hij,eq⟩ := card_eq_two.mp hxy
  have neq : X ≠ Y := by rintro rfl; simp at hxy
  let G := (F.erase X).erase Y
  have gc : F.card = G.card + 2 := by
    have hy := mem_erase.mpr ⟨Ne.symm neq,hY⟩
    unfold G
    rw [card_erase_of_mem hy,card_erase_of_mem hX]
    have := card_pos.mpr ⟨Y,hy⟩
    rw [card_erase_of_mem hX] at this
    omega
  have sub : G ⊆ F := (erase_subset ..).trans (erase_subset ..)
  have mix (Z) (hz : Z ∈ G) : i ∈ X ∆ Z ↔ j ∉ X ∆ Z := by
    obtain ⟨zy,zx,_⟩ := by simpa only [G,mem_erase] using hz
    have aux (A B : Finset α) (ha : A ∈ F) (hab : A ∆ B = {i,j}) (hne : Z ≠ B)
        (hi : i ∈ A ∆ Z) (hj : j ∈ A ∆ Z) : False := by
      have e := (fixed A Z i j hij (h A ha Z (sub hz)) hi hj).trans hab.symm
      apply hne
      ext a
      have := Finset.ext_iff.mp e a
      simp only [mem_symmDiff] at this
      tauto
    have hi : i ∈ X ∆ Y := by simp [eq]
    have hj : j ∈ X ∆ Y := by simp [eq]
    have a := aux X Y hX eq zy
    have b := aux Y X hY (by rw [symmDiff_comm,eq]) zx
    simp only [mem_symmDiff] at hi hj a b ⊢
    grind
  have opp (Z W) (hz : Z ∈ G) (hw : W ∈ G)
      (ho : i ∈ X ∆ Z ↔ i ∉ X ∆ W) : Z ∆ W = {i,j} := by
    have a := mix Z hz
    have b := mix W hw
    apply fixed Z W i j hij (h Z (sub hz) W (sub hw))
    all_goals simp only [mem_symmDiff] at a b ho ⊢; grind
  by_cases both : ∃ Z ∈ G, ∃ W ∈ G, i ∈ X ∆ Z ∧ i ∉ X ∆ W
  · obtain ⟨Z,hz,W,hw,zi,wi⟩ := both
    have gs : G ⊆ {Z,W} := by
      intro T ht
      have e := opp Z W hz hw (by tauto)
      by_cases ti : i ∈ X ∆ T
      · have e' := (opp T W ht hw (by tauto)).trans e.symm
        apply mem_insert.mpr; left
        ext a
        have := Finset.ext_iff.mp e' a
        simp only [mem_symmDiff] at this
        tauto
      · have e' := (opp Z T hz ht (by tauto)).trans e.symm
        apply mem_insert.mpr; right; apply mem_singleton.mpr
        ext a
        have := Finset.ext_iff.mp e' a
        simp only [mem_symmDiff] at this
        tauto
    have := (card_le_card gs).trans card_le_two
    omega
  have choose : ∃ a, a ∈ ({i,j} : Finset α) ∧ ∀ Z ∈ G, a ∈ X ∆ Z := by
    by_cases ex : ∃ Z ∈ G, i ∈ X ∆ Z
    · obtain ⟨Z,hz,zi⟩ := ex
      exact ⟨i,by simp,fun W hw => Classical.byContradiction fun wi => both ⟨Z,hz,W,hw,zi,wi⟩⟩
    · exact ⟨j,by simp,fun Z hz => by
        by_contra zj
        exact ex ⟨Z,hz,(mix Z hz).mpr zj⟩⟩
  obtain ⟨a,ha,haG⟩ := choose
  have bound := near G (X ∆ {a}) (univ \ {i,j}) (by
    intro Z hz
    have az := haG Z hz
    have e : (X ∆ {a}) ∆ Z = (X ∆ Z).erase a := by
      ext b
      by_cases be : b = a
      · subst b
        simp only [mem_symmDiff,mem_singleton,mem_erase] at az ⊢
        tauto
      · simp only [mem_symmDiff,mem_singleton,mem_erase,be]; grind
    rw [e]
    refine ⟨by rw [card_erase_of_mem az]; have := h X hX Z (sub hz); omega, ?_⟩
    intro b hb
    have := mix Z hz
    simp only [mem_erase,mem_insert,mem_singleton,mem_sdiff,mem_univ] at ha hb ⊢
    grind)
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at bound
  simp [hij] at bound
  omega
end Cube

variable {n r : ℕ} {A : Family n}

private def Covers (B : Family n) := ∀ i : Fin n, ∃ X ∈ B, i ∉ X

private theorem large (h : Feasible r A) (hn : 0 < n) (B : Family n) (hs : B ⊆ A)
    (hc : Covers B) : r + 1 ≤ B.card := by
  by_contra! hh
  obtain ⟨X,hX,_⟩ := hc ⟨0,hn⟩
  letI : Nonempty B := ⟨⟨X,hX⟩⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card B ≤ Fintype.card (Fin r) by simpa using Nat.le_of_lt_succ hh)
  let f := Function.invFun e
  have hf : Function.Surjective f := (Function.leftInverse_invFun e.injective).surjective
  obtain ⟨i,hi⟩ := card_pos.mp (h.1 (fun j => (f j).val) (fun j => hs (f j).property))
  obtain ⟨Y,hY,hy⟩ := hc i
  obtain ⟨j,hj⟩ := hf ⟨Y,hY⟩
  have := (mem_filter.mp hi).2 j
  change i ∈ (f j).val at this
  rw [hj] at this
  exact hy this

private def flipMask {α : Type} [DecidableEq α] (f : Fin n → α) (S : Finset α)
    (X : PointSet n) : PointSet n := X ∆ (univ.filter fun i => f i ∈ S)

private theorem masks (B : Family n) (hs : B ⊆ A)
    (hm : ∀ D ⊆ A, Covers D → B.card ≤ D.card)
    (f : Fin n → B) (hf : ∀ i, i ∉ (f i).val)
    (X : PointSet n) (S T : Finset B)
    (hS : flipMask f S X ∈ A) (hT : flipMask f T X ∈ A) :
    (S ∆ T).card ≤ 2 := by
  let U := (univ : Finset B) \ (S ∆ T)
  let D := U.image (fun b => b.val)
  have ds : D ⊆ A := by
    intro Z hz
    obtain ⟨b,_,rfl⟩ := mem_image.mp hz
    exact hs b.property
  have hc : Covers (insert (flipMask f S X) (insert (flipMask f T X) D)) := by
    intro i
    by_cases hi : f i ∈ S ∆ T
    · have hd : i ∉ flipMask f S X ∨ i ∉ flipMask f T X := by
        simp only [flipMask,mem_symmDiff,mem_filter,mem_univ] at hi ⊢
        tauto
      rcases hd with a | a
      · exact ⟨_,mem_insert_self ..,a⟩
      · exact ⟨_,mem_insert_of_mem (mem_insert_self ..),a⟩
    · exact ⟨_,mem_insert_of_mem (mem_insert_of_mem
        (mem_image_of_mem (fun b : B => b.val) (show f i ∈ U by simp [U,hi]))),hf i⟩
  have h1 := hm _ (insert_subset hS (insert_subset hT ds)) hc
  have h2 := card_insert_le (flipMask f S X) (insert (flipMask f T X) D)
  have h3 := card_insert_le (flipMask f T X) D
  have h4 : D.card ≤ U.card := card_image_le
  have h5 : U.card = B.card - (S ∆ T).card := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_coe]
  have h6 := card_le_univ (S ∆ T)
  rw [Fintype.card_coe] at h6
  omega

private theorem average (B : Family n) (hk : 3 ≤ B.card) (hs : B ⊆ A) (hc : Covers B)
    (hm : ∀ D ⊆ A, Covers D → B.card ≤ D.card) :
    2 ^ B.card * A.card ≤ (B.card + 1) * 2 ^ n := by
  have ex (i : Fin n) : ∃ b : B, i ∉ b.val := by
    obtain ⟨X,hX,hx⟩ := hc i
    exact ⟨⟨X,hX⟩,hx⟩
  choose f hf using ex
  let G (X : PointSet n) := (univ : Finset (Finset B)).filter fun S => flipMask f S X ∈ A
  have bound (X) : (G X).card ≤ B.card + 1 := by
    simpa only [Fintype.card_coe] using cube (G X) (by simpa using hk)
      (fun S hS T hT => masks B hs hm f hf X S T (mem_filter.mp hS).2 (mem_filter.mp hT).2)
  have row (S : Finset B) :
      ∑ X : PointSet n, (if flipMask f S X ∈ A then 1 else 0 : ℕ) = A.card := by
    have inv : Function.Involutive (flipMask f S) := by
      intro X
      ext i
      simp only [flipMask,mem_symmDiff]
      tauto
    rw [← Equiv.sum_comp (Equiv.ofBijective _ inv.bijective)]
    simp [Equiv.ofBijective_apply, inv _]
  calc
    _ = ∑ S : Finset B, ∑ X : PointSet n, (if flipMask f S X ∈ A then 1 else 0 : ℕ) := by
      simp [row]
    _ = ∑ X : PointSet n, (G X).card := by
      rw [sum_comm]
      simp [G]
    _ ≤ ∑ _X : PointSet n, (B.card + 1) := sum_le_sum fun X _ => bound X
    _ = _ := by simp [Nat.mul_comm]

private theorem ratio (r k : ℕ) (hk : r + 1 ≤ k) :
    2 ^ (r + 1) * (k + 1) ≤ (r + 2) * 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => exact le_of_eq (Nat.mul_comm ..)
  | succ k _ ih =>
    rw [pow_succ 2 k, ← Nat.mul_assoc]
    exact le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega))
      (Nat.mul_le_mul_right 2 ih)

theorem half : Half := by
  intro r n hr hn A h
  classical
  let all := A.powerset.filter Covers
  have ha : A ∈ all := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h.2⟩
  obtain ⟨B,hB,hmin⟩ := exists_min_image all Finset.card ⟨A,ha⟩
  obtain ⟨hs,hc⟩ := mem_filter.mp hB
  have sub := mem_powerset.mp hs
  have hk := large h (by omega) B sub hc
  have hav := average B (by omega) sub hc (fun D hd hd' =>
    hmin D (mem_filter.mpr ⟨mem_powerset.mpr hd,hd'⟩))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ B.card by positivity)
  calc
    _ = 2 ^ (r + 1) * (2 ^ B.card * A.card) := by rw [Nat.mul_left_comm]
    _ ≤ 2 ^ (r + 1) * ((B.card + 1) * 2 ^ n) := Nat.mul_le_mul_left _ hav
    _ = (2 ^ (r + 1) * (B.card + 1)) * 2 ^ n := by rw [Nat.mul_assoc]
    _ ≤ ((r + 2) * 2 ^ B.card) * 2 ^ n := Nat.mul_le_mul_right _ (ratio r B.card hk)
    _ = _ := by rw [Nat.mul_assoc,Nat.mul_left_comm]
end Brace
