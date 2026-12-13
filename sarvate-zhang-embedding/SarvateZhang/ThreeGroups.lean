module

public import SarvateZhang.Transport

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace SarvateZhang

private def starEdges (x y : Fin 6) : ℕ :=
  if (x, y) ∈ ([(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)] : List (Fin 6 × Fin 6)) ∨
      (y, x) ∈ ([(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)] : List (Fin 6 × Fin 6)) then 1 else 0

private def starMultiplicity {n : ℕ} : Fin n ⊕ Fin 6 → Fin n ⊕ Fin 6 → ℕ
  | .inr x, .inr y => starEdges x y
  | _, _ => 1

def IsDoubleStar {n : ℕ} (B : Blocks (Fin n ⊕ Fin 6)) : Prop :=
  IsTripleSystem B ∧ ∀ x y, x ≠ y → pairMultiplicity B x y = starMultiplicity x y

private def star5 : Blocks (Fin 5 ⊕ Fin 6) :=
  ↑([{.inr 0, .inr 1, .inl 0},
    {.inr 0, .inr 2, .inl 1},
    {.inr 0, .inr 3, .inl 2},
    {.inr 0, .inl 3, .inl 4},
    {.inr 2, .inl 0, .inl 3},
    {.inr 2, .inl 2, .inl 4},
    {.inr 3, .inl 1, .inl 3},
    {.inr 3, .inl 0, .inl 4},
    {.inr 4, .inl 0, .inl 1},
    {.inr 1, .inr 4, .inl 4},
    {.inr 4, .inl 2, .inl 3},
    {.inr 1, .inr 5, .inl 3},
    {.inr 1, .inl 1, .inl 2},
    {.inr 5, .inl 0, .inl 2},
    {.inr 5, .inl 1, .inl 4}] : List (Finset (Fin 5 ⊕ Fin 6)))

theorem doubleStar5 : IsDoubleStar star5 := by
  unfold IsDoubleStar IsTripleSystem pairMultiplicity
  decide +kernel

private def star11 : Blocks (Fin 11 ⊕ Fin 6) :=
  ↑([{.inr 0, .inr 1, .inl 0},
    {.inr 0, .inr 2, .inl 1},
    {.inr 0, .inr 3, .inl 2},
    {.inr 0, .inl 3, .inl 4},
    {.inr 0, .inl 5, .inl 6},
    {.inr 0, .inl 7, .inl 8},
    {.inr 0, .inl 9, .inl 10},
    {.inr 2, .inl 0, .inl 3},
    {.inr 2, .inl 2, .inl 5},
    {.inr 2, .inl 4, .inl 7},
    {.inr 2, .inl 6, .inl 9},
    {.inr 2, .inl 8, .inl 10},
    {.inr 3, .inl 1, .inl 3},
    {.inr 3, .inl 0, .inl 6},
    {.inr 3, .inl 5, .inl 7},
    {.inr 3, .inl 4, .inl 10},
    {.inr 3, .inl 8, .inl 9},
    {.inr 4, .inl 0, .inl 7},
    {.inr 5, .inl 0, .inl 10},
    {.inl 0, .inl 1, .inl 2},
    {.inl 0, .inl 4, .inl 8},
    {.inl 0, .inl 5, .inl 9},
    {.inr 1, .inl 4, .inl 5},
    {.inr 5, .inl 1, .inl 5},
    {.inr 4, .inl 5, .inl 8},
    {.inl 3, .inl 5, .inl 10},
    {.inr 1, .inl 1, .inl 8},
    {.inr 5, .inl 2, .inl 4},
    {.inr 5, .inl 3, .inl 8},
    {.inl 2, .inl 6, .inl 8},
    {.inr 5, .inl 6, .inl 7},
    {.inr 1, .inr 5, .inl 9},
    {.inl 1, .inl 7, .inl 9},
    {.inr 4, .inl 4, .inl 9},
    {.inl 1, .inl 4, .inl 6},
    {.inr 4, .inl 1, .inl 10},
    {.inl 2, .inl 3, .inl 9},
    {.inr 1, .inr 4, .inl 2},
    {.inr 4, .inl 3, .inl 6},
    {.inr 1, .inl 3, .inl 7},
    {.inr 1, .inl 6, .inl 10},
    {.inl 2, .inl 7, .inl 10}] : List (Finset (Fin 11 ⊕ Fin 6)))

theorem doubleStar11 : IsDoubleStar star11 := by
  unfold IsDoubleStar IsTripleSystem pairMultiplicity
  decide +kernel

/-- A singleton-group design with an eleven-point hole: exactly the pairs not wholly in the hole
occur once. -/
def IsElevenHole {t : ℕ} (B : Blocks (Fin t ⊕ Fin 11)) : Prop :=
  IsTripleSystem B ∧ ∀ x y, x ≠ y → pairMultiplicity B x y =
    match x, y with
    | .inr _, .inr _ => 0
    | _, _ => 1

private theorem pairMultiplicity_relabel {V W : Type*} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (B : Blocks V) (x y : W) :
    pairMultiplicity (B.map (Finset.map e.toEmbedding)) x y =
      pairMultiplicity B (e.symm x) (e.symm y) := by
  simpa using pairMultiplicity_map e.toEmbedding B (e.symm x) (e.symm y)

private theorem rightMap_zero {V W : Type*} [DecidableEq V] [DecidableEq W]
    (B : Blocks W) (x : V) (y : V ⊕ W) :
    pairMultiplicity (B.map (Finset.map Function.Embedding.inr)) (.inl x) y = 0 := by
  apply pairMultiplicity_map_of_not_mem_range
  rintro ⟨z, hz⟩
  cases hz

theorem doubleStar_transfer {t : ℕ} {G : Blocks (Fin t ⊕ Fin 11)} (hG : IsElevenHole G) :
    ∃ B : Blocks (Fin (t + 5) ⊕ Fin 6), IsDoubleStar B := by
  let split : Fin 11 ≃ Fin 5 ⊕ Fin 6 := (finSumFinEquiv (m := 5) (n := 6)).symm
  let R : Fin t ⊕ Fin 11 ≃ Fin t ⊕ (Fin 5 ⊕ Fin 6) := Equiv.sumCongr (Equiv.refl _) split
  let E : Fin t ⊕ (Fin 5 ⊕ Fin 6) ≃ Fin (t + 5) ⊕ Fin 6 :=
    (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))
  let A : Blocks (Fin t ⊕ (Fin 5 ⊕ Fin 6)) := star5.map (Finset.map Function.Embedding.inr)
  let D := G.map (Finset.map R.toEmbedding)
  refine ⟨(A + D).map (Finset.map E.toEmbedding), ?_, ?_⟩
  · exact (isTripleSystem_map _ _).2
      (((isTripleSystem_map _ _).2 doubleStar5.1).add ((isTripleSystem_map _ _).2 hG.1))
  intro x y hxy
  obtain ⟨x, rfl⟩ := E.surjective x
  obtain ⟨y, rfl⟩ := E.surjective y
  have hne : x ≠ y := fun h => hxy (congrArg E h)
  rw [← show E.toEmbedding x = E x from rfl, ← show E.toEmbedding y = E y from rfl,
    pairMultiplicity_map, pairMultiplicity_add]
  have hd := hG.2 (R.symm x) (R.symm y) (fun h => hne (R.symm.injective h))
  rw [show pairMultiplicity D x y = _ from pairMultiplicity_relabel R G x y, hd]
  cases x with
  | inl x =>
    rw [show pairMultiplicity A (.inl x) y = 0 from rightMap_zero _ _ _]
    cases y with
    | inl y => rfl
    | inr y => cases y <;> rfl
  | inr x =>
    cases y with
    | inl y =>
      rw [pairMultiplicity_comm A, show pairMultiplicity A (.inl y) (.inr x) = 0 from rightMap_zero _ _ _]
      cases x <;> rfl
    | inr y =>
      change pairMultiplicity (star5.map (Finset.map Function.Embedding.inr))
        (Function.Embedding.inr x) (Function.Embedding.inr y) + 0 = _
      rw [pairMultiplicity_map, Nat.add_zero, doubleStar5.2 _ _ (fun h => hne (congrArg Sum.inr h))]
      cases x <;> cases y <;> rfl

private def starLabel : Fin 3 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 4, 3, 5], ![4, 2, 0, 1, 3, 5], ![4, 2, 5, 3, 0, 1]]

private theorem starLabel_bijective (i : Fin 3) : Function.Bijective (starLabel i) := by
  have h : ∀ i : Fin 3, (∀ x y, starLabel i x = starLabel i y → x = y) ∧
      (∀ y, ∃ x, starLabel i x = y) := by decide +kernel
  exact ⟨fun _ _ => (h i).1 _ _, (h i).2⟩

private theorem stars_partition (x y : Fin 6) (h : x ≠ y) :
    starEdges (starLabel 0 x) (starLabel 0 y) +
    starEdges (starLabel 1 x) (starLabel 1 y) +
    starEdges (starLabel 2 x) (starLabel 2 y) = 1 := by
  revert x y
  decide +kernel

private def groupEmbed (n : ℕ) (i : Fin 3) : Fin n ⊕ Fin 6 ↪ OldNew 3 n 6 where
  toFun
    | .inl x => .inl (i, x)
    | .inr x => .inr x
  inj' := by
    intro x y h
    cases x <;> cases y <;> simp_all

private theorem other_group_outside {n : ℕ} {i j : Fin 3} (h : j ≠ i) (x : Fin n) :
    (Sum.inl (j, x) : OldNew 3 n 6) ∉ Set.range (groupEmbed n i) := by
  rintro ⟨z, hz⟩
  cases z with
  | inl z => exact h (congrArg Prod.fst (Sum.inl.inj hz).symm)
  | inr z => cases hz

/-- The six-point construction uses the same local design, relabeled according to each group's double star. -/
theorem works_three_groups_of_doubleStar {n : ℕ} {B : Blocks (Fin n ⊕ Fin 6)}
    (hB : IsDoubleStar B) : Works 3 n 1 6 := by
  classical
  let P (i : Fin 3) := Equiv.ofBijective (starLabel i) (starLabel_bijective i)
  let R (i : Fin 3) := Equiv.sumCongr (Equiv.refl (Fin n)) (P i).symm
  let T (i : Fin 3) := B.map (Finset.map (R i).toEmbedding)
  let A (i : Fin 3) := (T i).map (Finset.map (groupEmbed n i))
  have ht (i : Fin 3) (x y : Fin n ⊕ Fin 6) (h : x ≠ y) :
      pairMultiplicity (T i) x y = starMultiplicity ((R i).symm x) ((R i).symm y) :=
    (pairMultiplicity_relabel (R i) B x y).trans (hB.2 _ _ (fun he => h ((R i).symm.injective he)))
  have htr (i : Fin 3) : IsTripleSystem (A i) :=
    (isTripleSystem_map _ _).2 ((isTripleSystem_map _ _).2 hB.1)
  have oldOld (i j k : Fin 3) (x y : Fin n) (h : (j, x) ≠ (k, y)) :
      pairMultiplicity (A i) (.inl (j,x)) (.inl (k,y)) = if j = i ∧ k = i then 1 else 0 := by
    by_cases hj : j = i
    · subst j
      by_cases hk : k = i
      · subst k
        rw [ite_eq_left ⟨rfl,rfl⟩]
        change pairMultiplicity ((T i).map (Finset.map (groupEmbed n i)))
          (groupEmbed n i (.inl x)) (groupEmbed n i (.inl y)) = 1
        rw [pairMultiplicity_map, ht _ _ _ (by simpa using h)]
        rfl
      · rw [ite_eq_right (fun h => hk h.2), pairMultiplicity_comm]
        exact pairMultiplicity_map_of_not_mem_range _ _ (other_group_outside hk y) _
    · rw [ite_eq_right (fun h => hj h.1)]
      exact pairMultiplicity_map_of_not_mem_range _ _ (other_group_outside hj x) _
  have oldNew (i j : Fin 3) (x : Fin n) (y : Fin 6) :
      pairMultiplicity (A i) (.inl (j,x)) (.inr y) = if j = i then 1 else 0 := by
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left rfl]
      change pairMultiplicity ((T i).map (Finset.map (groupEmbed n i)))
        (groupEmbed n i (.inl x)) (groupEmbed n i (.inr y)) = 1
      rw [pairMultiplicity_map, ht _ _ _ (by simp)]
      rfl
    · rw [ite_eq_right hj]
      exact pairMultiplicity_map_of_not_mem_range _ _ (other_group_outside hj x) _
  have newNew (i : Fin 3) (x y : Fin 6) (h : x ≠ y) :
      pairMultiplicity (A i) (.inr x) (.inr y) = starEdges (starLabel i x) (starLabel i y) := by
    change pairMultiplicity ((T i).map (Finset.map (groupEmbed n i)))
      (groupEmbed n i (.inr x)) (groupEmbed n i (.inr y)) = _
    rw [pairMultiplicity_map, ht _ _ _ (by simpa using h)]
    rfl
  apply works_of_leave (D := A 0 + A 1 + A 2)
  refine ⟨((htr 0).add (htr 1)).add (htr 2), ?_⟩
  intro x y h
  simp only [pairMultiplicity_add]
  rcases x with ⟨j,x⟩ | x <;> rcases y with ⟨k,y⟩ | y
  · have hp : (j,x) ≠ (k,y) := fun he => h (congrArg Sum.inl he)
    simp only [oldOld _ _ _ _ _ hp, leaveMultiplicity]
    fin_cases j <;> fin_cases k <;> rfl
  · simp only [oldNew, leaveMultiplicity]
    fin_cases j <;> decide
  · simp only [pairMultiplicity_comm (A _) (.inr x), oldNew, leaveMultiplicity]
    fin_cases k <;> decide
  · have hp : x ≠ y := fun he => h (congrArg Sum.inr he)
    simpa only [newNew _ _ _ hp, leaveMultiplicity] using stars_partition x y hp

theorem works_three_groups_of_elevenHole (hex : ∀ t, 12 ≤ t → t % 6 = 0 →
    ∃ G : Blocks (Fin t ⊕ Fin 11), IsElevenHole G) {n : ℕ} (hn : n % 6 = 5) :
    Works 3 n 1 6 := by
  by_cases hs : n < 17
  · have h : n = 5 ∨ n = 11 := by omega
    rcases h with rfl | rfl
    · exact works_three_groups_of_doubleStar doubleStar5
    · exact works_three_groups_of_doubleStar doubleStar11
  · obtain ⟨t, rfl⟩ : ∃ t, n = t + 5 := ⟨n - 5, by omega⟩
    obtain ⟨G, hG⟩ := hex t (by omega) (by omega)
    obtain ⟨B, hB⟩ := doubleStar_transfer hG
    exact works_three_groups_of_doubleStar hB

/-- Lower endpoint of the reflected pair for positive difference `d`. -/
def reflectedLower (r shift d : ℕ) : ℕ :=
  let u := r + 1 + shift
  let a := (r + 1) / 2
  let b := r / 2
  if d % 2 = 1 then u + a - (d + 1) / 2 else u + 2*a + b - d/2

private theorem reflectedLower_bounds (r s d : ℕ) (hd : 0 < d) (hle : d ≤ r) :
    let u := r + 1 + s
    let a := (r + 1) / 2
    let b := r / 2
    let p := reflectedLower r s d
    if d % 2 = 1 then
      (u ≤ p ∧ p < u+a ∧ u+a ≤ p+d ∧ p+d < u+2*a ∧ 2*p+d+1 = 2*(u+a))
    else
      (u+2*a ≤ p ∧ p < u+2*a+b ∧ u+2*a+b < p+d ∧ p+d ≤ u+2*a+2*b ∧
        2*p+d = 2*(u+2*a+b)) := by
  dsimp only [reflectedLower]
  split <;> omega

/-- The three positive cyclic distances of the starter `0, d, p+d`. -/
def reflectedDistance (r s : ℕ) (i : Fin r × Fin 3) : ℕ :=
  let d := i.1.val + 1
  if i.2 = 0 then d else
    if i.2 = 1 then reflectedLower r s d else reflectedLower r s d + d

theorem reflectedDistance_injective (r s : ℕ) : Function.Injective (reflectedDistance r s) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ he
  have hd := reflectedLower_bounds r s (i.val+1) (by omega) (by omega)
  have hd' := reflectedLower_bounds r s (i'.val+1) (by omega) (by omega)
  have hrole (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
    have h : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide +kernel
    exact h x
  by_cases hr : j = j'
  · subst j'
    refine Prod.ext ?_ ?_
    swap
    · rfl
    apply Fin.ext
    change i.val = i'.val
    rcases hrole j with rfl | rfl | rfl <;> simp [reflectedDistance] at he <;>
      split at hd <;> split at hd' <;> omega
  · exfalso
    rcases hrole j with rfl | rfl | rfl <;> rcases hrole j' with rfl | rfl | rfl <;>
      try exact hr rfl
    all_goals simp [reflectedDistance] at he
    all_goals split at hd <;> split at hd' <;> omega

/-- Exactly the midpoint and the distances outside the two reflection intervals are omitted. -/
theorem reflectedDistance_range (r s x : ℕ) :
    (∃ i, reflectedDistance r s i = x) ↔
      (0 < x ∧ x ≤ r) ∨ (r+1+s ≤ x ∧ x ≤ 3*r+1+s ∧
        x ≠ r+1+s+2*((r+1)/2)+r/2) := by
  let u := r+1+s
  let a := (r+1)/2
  let b := r/2
  rw [show 3*r+1+s = u+2*r by dsimp [u]; omega]
  change (∃ i, reflectedDistance r s i = x) ↔
    (0 < x ∧ x ≤ r) ∨ (u ≤ x ∧ x ≤ u+2*r ∧ x ≠ u+2*a+b)
  have hab : a+b = r := by dsimp [a,b]; omega
  constructor
  · rintro ⟨⟨i,j⟩, rfl⟩
    have hd := reflectedLower_bounds r s (i.val+1) (by omega) (by omega)
    change (if (i.val+1)%2 = 1 then _ else _) at hd
    have hrole : j = 0 ∨ j = 1 ∨ j = 2 := by
      have h : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide +kernel
      exact h j
    rcases hrole with rfl | rfl | rfl <;>
      simp only [reflectedDistance, Prod.fst, Prod.snd, ite_eq_left rfl,
        show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide, ite_false, ite_true] <;>
      split at hd <;> dsimp only [u,a,b] at * <;> omega
  · rintro (⟨hx,hxr⟩ | ⟨hx,hxr,hm⟩)
    · exact ⟨(⟨x-1, by omega⟩,0), by simp [reflectedDistance]; omega⟩
    have step (d : ℕ) (hd : 0 < d) (hdr : d ≤ r) (lo : reflectedLower r s d = x ∨
        reflectedLower r s d + d = x) : ∃ i, reflectedDistance r s i = x := by
      have he : (d-1)+1 = d := by omega
      rcases lo with h | h
      · exact ⟨(⟨d-1, by omega⟩,1), by simpa [reflectedDistance, he] using h⟩
      · exact ⟨(⟨d-1, by omega⟩,2), by simpa [reflectedDistance, he] using h⟩
    by_cases hodd : x < u+2*a
    · by_cases hlow : x < u+a
      · let d := 2*(u+a-x)-1
        have hd : 0 < d ∧ d ≤ r ∧ d%2 = 1 := by dsimp [d,u,a,b] at *; omega
        apply step d hd.1 hd.2.1
        left
        have hp := reflectedLower_bounds r s d hd.1 hd.2.1
        simp only [hd.2.2, ite_true] at hp
        dsimp [d,u,a,b] at *
        omega
      · let d := 2*(x+1-(u+a))-1
        have hd : 0 < d ∧ d ≤ r ∧ d%2 = 1 := by dsimp [d,u,a,b] at *; omega
        apply step d hd.1 hd.2.1
        right
        have hp := reflectedLower_bounds r s d hd.1 hd.2.1
        simp only [hd.2.2, ite_true] at hp
        dsimp [d,u,a,b] at *
        omega
    · by_cases hlow : x < u+2*a+b
      · let d := 2*(u+2*a+b-x)
        have hd : 0 < d ∧ d ≤ r ∧ d%2 ≠ 1 := by dsimp [d,u,a,b] at *; omega
        apply step d hd.1 hd.2.1
        left
        have hp := reflectedLower_bounds r s d hd.1 hd.2.1
        simp only [hd.2.2, ite_false, ite_true] at hp
        dsimp [d,u,a,b] at *
        omega
      · let d := 2*(x-(u+2*a+b))
        have hd : 0 < d ∧ d ≤ r ∧ d%2 ≠ 1 := by dsimp [d,u,a,b] at *; omega
        apply step d hd.1 hd.2.1
        right
        have hp := reflectedLower_bounds r s d hd.1 hd.2.1
        simp only [hd.2.2, ite_false, ite_true] at hp
        dsimp [d,u,a,b] at *
        omega

private def matchingBlock {t : ℕ} (i : Fin 11) (f : Fin t → Fin t) (z : Fin t) :
    Finset (Fin t ⊕ Fin 11) := {.inl z, .inl (f z), .inr i}

private def attachMatching {t : ℕ} (i : Fin 11) (f : Fin t → Fin t) :
    Blocks (Fin t ⊕ Fin 11) :=
  (Finset.univ.filter (fun z => z < f z)).val.map (matchingBlock i f)

private theorem attachMatching_triples {t : ℕ} (i : Fin 11) (f : Fin t → Fin t) :
    IsTripleSystem (attachMatching i f) := by
  apply isTripleSystem_iff_mem.mpr
  intro S hS
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hS
  change z ∈ Finset.univ.filter (fun a => a < f a) at hz
  have hlt := (Finset.mem_filter.mp hz).2
  simp [matchingBlock, ne_of_lt hlt]

private theorem matching_rep {t : ℕ} (f : Fin t → Fin t)
    (hf : Function.Involutive f) (hn : ∀ z, f z ≠ z) (x : Fin t) :
    ∃! z, z < f z ∧ (x = z ∨ x = f z) := by
  by_cases hl : x < f x
  · refine ⟨x, ⟨hl, Or.inl rfl⟩, fun z ⟨hz, he⟩ => ?_⟩
    rcases he with rfl | he
    · rfl
    · rw [he, hf] at hl
      exact (not_lt_of_ge hz.le hl).elim
  · have hl' : f x < x := lt_of_le_of_ne (le_of_not_gt hl) (hn x)
    refine ⟨f x, ⟨by rwa [hf], Or.inr (hf x).symm⟩, fun z ⟨hz, he⟩ => ?_⟩
    rcases he with rfl | he
    · exact (hl hz).elim
    · rw [he, hf]

private theorem attachMatching_count {t : ℕ} (i : Fin 11) (f : Fin t → Fin t)
    (hf : Function.Involutive f) (hn : ∀ z, f z ≠ z)
    (x y : Fin t ⊕ Fin 11) (hxy : x ≠ y) :
    pairMultiplicity (attachMatching i f) x y =
      match x, y with
      | .inl x, .inl y => if f x = y then 1 else 0
      | .inl _, .inr h | .inr h, .inl _ => if h = i then 1 else 0
      | .inr _, .inr _ => 0 := by
  unfold pairMultiplicity attachMatching
  rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val]
  have cardCount (P : Fin t → Prop) [DecidablePred P] (m : ℕ) (hm : m = 0 ∨ m = 1)
      (he : ∀ z, (x ∈ matchingBlock i f z ∧ y ∈ matchingBlock i f z) ↔ P z)
      (h1 : m = 1 → ∃! z, z < f z ∧ P z)
      (h0 : m = 0 → ∀ z, ¬ (z < f z ∧ P z)) :
      ((Finset.univ.filter (fun z => z < f z)).filter
        ((fun b => x ∈ b ∧ y ∈ b) ∘ matchingBlock i f)).card = m := by
    rcases hm with rfl | rfl
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      simpa [Finset.mem_filter, Function.comp_def, he] using h0 rfl
    · rw [Finset.card_eq_one_iff_existsUnique]
      simpa [Finset.mem_filter, Function.comp_def, he] using h1 rfl
  cases x with
  | inl x =>
    cases y with
    | inr j =>
      by_cases hj : j = i
      · subst j
        simp only [ite_eq_left rfl, ite_true]
        apply cardCount (fun z => x = z ∨ x = f z) 1 (Or.inr rfl)
        · intro z; simp [matchingBlock]
        · exact fun _ => matching_rep f hf hn x
        · simp
      · simp only [hj, ite_false, ite_true]
        apply cardCount (fun _ => False) 0 (Or.inl rfl)
        · intro z; simp [matchingBlock, hj]
        · simp
        · simp
    | inl y =>
      have hneq : x ≠ y := fun h => hxy (congrArg Sum.inl h)
      have he (z : Fin t) : (Sum.inl x ∈ matchingBlock i f z ∧
          Sum.inl y ∈ matchingBlock i f z) ↔ (x = z ∨ x = f z) ∧ f x = y := by
        simp only [matchingBlock, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
          Sum.inl_ne_inr, or_false]
        constructor
        · rintro ⟨hx | hx, hy | hy⟩
          · exact (hneq (hx.trans hy.symm)).elim
          · exact ⟨Or.inl hx, by rw [hx, hy]⟩
          · exact ⟨Or.inr hx, by rw [hx, hf, hy]⟩
          · exact (hneq (hx.trans hy.symm)).elim
        · rintro ⟨hx | hx, hy⟩
          · exact ⟨Or.inl hx, Or.inr (by rw [← hx, hy])⟩
          · exact ⟨Or.inr hx, Or.inl (by rw [← hy, hx, hf])⟩
      by_cases h : f x = y
      · simp only [h, ite_eq_left rfl]
        apply cardCount (fun z => x = z ∨ x = f z) 1 (Or.inr rfl)
        · intro z; simpa [h] using he z
        · exact fun _ => matching_rep f hf hn x
        · simp
      · simp only [h, ite_false, ite_true]
        apply cardCount (fun _ => False) 0 (Or.inl rfl)
        · intro z; simpa [h] using he z
        · simp
        · simp
  | inr i' =>
    cases y with
    | inl y =>
      by_cases hi : i' = i
      · subst i'
        simp only [ite_eq_left rfl, ite_true]
        apply cardCount (fun z => y = z ∨ y = f z) 1 (Or.inr rfl)
        · intro z; simp [matchingBlock]
        · exact fun _ => matching_rep f hf hn y
        · simp
      · simp only [hi, ite_false, ite_true]
        apply cardCount (fun _ => False) 0 (Or.inl rfl)
        · intro z; simp [matchingBlock, hi]
        · simp
        · simp
    | inr j =>
      have hneq : i' ≠ j := fun h => hxy (congrArg Sum.inr h)
      apply cardCount (fun _ => False) 0 (Or.inl rfl)
      · intro z
        simp only [matchingBlock, Finset.mem_insert, Finset.mem_singleton, Sum.inr_ne_inl,
          Sum.inr.injEq, false_or, iff_false]
        rintro ⟨h1, h2⟩
        exact hneq (h1.trans h2.symm)
      · simp
      · simp

/-- Convert an outside triangle packing and eleven remaining factors into the hole design. -/
theorem elevenHole_of_matchings {t : ℕ} (T : Blocks (Fin t)) (hT : IsTripleSystem T)
    (f : Fin 11 → Fin t → Fin t) (hf : ∀ i, Function.Involutive (f i))
    (hn : ∀ i z, f i z ≠ z)
    (hcover : ∀ x y, x ≠ y → pairMultiplicity T x y +
      ∑ i, (if f i x = y then 1 else 0) = 1) :
    ∃ G : Blocks (Fin t ⊕ Fin 11), IsElevenHole G := by
  classical
  let D (s : Finset (Fin 11)) := ∑ i ∈ s, attachMatching i (f i)
  have htr (s : Finset (Fin 11)) : IsTripleSystem (D s) := by
    induction s using Finset.induction_on with
    | empty => simp [D, IsTripleSystem]
    | @insert a s ha ih =>
      rw [show D (insert a s) = attachMatching a (f a) + D s from Finset.sum_insert ha]
      exact (attachMatching_triples _ _).add ih
  have hcount (s : Finset (Fin 11)) (x y : Fin t ⊕ Fin 11) :
      pairMultiplicity (D s) x y = ∑ i ∈ s, pairMultiplicity (attachMatching i (f i)) x y := by
    induction s using Finset.induction_on with
    | empty => simp [D, pairMultiplicity]
    | @insert a s ha ih =>
      rw [show D (insert a s) = attachMatching a (f a) + D s from Finset.sum_insert ha,
        pairMultiplicity_add, ih, Finset.sum_insert ha]
  let A := T.map (Finset.map (Function.Embedding.inl : Fin t ↪ Fin t ⊕ Fin 11))
  refine ⟨A + D Finset.univ, ((isTripleSystem_map _ _).2 hT).add (htr _), ?_⟩
  intro x y hxy
  rw [pairMultiplicity_add, hcount]
  simp only [attachMatching_count _ _ (hf _) (hn _) _ _ hxy]
  have notOld (z : Fin 11) : (Sum.inr z : Fin t ⊕ Fin 11) ∉
      Set.range (Function.Embedding.inl : Fin t ↪ Fin t ⊕ Fin 11) := by
    rintro ⟨u, hu⟩
    cases hu
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      change pairMultiplicity (T.map (Finset.map Function.Embedding.inl))
        (Function.Embedding.inl x) (Function.Embedding.inl y) + _ = _
      rw [pairMultiplicity_map]
      exact hcover x y (fun h => hxy (congrArg Sum.inl h))
    | inr y =>
      rw [pairMultiplicity_comm A, show pairMultiplicity A (.inr y) (.inl x) = 0 from
        pairMultiplicity_map_of_not_mem_range _ _ (notOld y) _]
      simp
  | inr x =>
    rw [show pairMultiplicity A (.inr x) y = 0 from
      pairMultiplicity_map_of_not_mem_range _ _ (notOld x) _]
    cases y <;> simp

section Development

variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V] [AddCommGroup V]

private def starterTriple (a b : I → V) (p : I × V) : Finset V :=
  {p.2, p.2 + a p.1, p.2 + b p.1}

private def edgeEnds (a b : I → V) (i : I) : Option Bool → V × V
  | none => (0, a i)
  | some false => (a i, b i)
  | some true => (0, b i)

private def edgeDiff (a b : I → V) (p : I × Option Bool) : V :=
  (edgeEnds a b p.1 p.2).2 - (edgeEnds a b p.1 p.2).1

private theorem starterPair {a b : I → V} {i : I} {z x y : V} (hxy : x ≠ y) :
    (x ∈ starterTriple a b (i,z) ∧ y ∈ starterTriple a b (i,z)) ↔
      ∃ j, let (l,r) := edgeEnds a b i j
           (x = z+l ∧ y = z+r) ∨ (y = z+l ∧ x = z+r) := by
  constructor
  · simp only [starterTriple, Finset.mem_insert, Finset.mem_singleton]
    rintro ⟨hx | hx | hx, hy | hy | hy⟩
    · exact (hxy (hx.trans hy.symm)).elim
    · exact ⟨none, Or.inl ⟨by simpa [edgeEnds] using hx, hy⟩⟩
    · exact ⟨some true, Or.inl ⟨by simpa [edgeEnds] using hx, hy⟩⟩
    · exact ⟨none, Or.inr ⟨by simpa [edgeEnds] using hy, hx⟩⟩
    · exact (hxy (hx.trans hy.symm)).elim
    · exact ⟨some false, Or.inl ⟨hx, hy⟩⟩
    · exact ⟨some true, Or.inr ⟨by simpa [edgeEnds] using hy, hx⟩⟩
    · exact ⟨some false, Or.inr ⟨hy, hx⟩⟩
    · exact (hxy (hx.trans hy.symm)).elim
  · rintro ⟨(_ | (_|_)), h⟩ <;> simp [edgeEnds] at h <;>
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [starterTriple]

/-- Developing a family of starters with distinct unsigned differences gives exact cyclic pair counts. -/
theorem develops_starters (a b : I → V)
    (hi : Function.Injective (edgeDiff a b))
    (hn : ∀ p q, edgeDiff a b p ≠ -(edgeDiff a b q)) :
    ∃ T : Blocks V, IsTripleSystem T ∧ ∀ x y, x ≠ y →
      pairMultiplicity T x y = if ∃ p, edgeDiff a b p = y-x ∨ edgeDiff a b p = x-y then 1 else 0 := by
  classical
  refine ⟨Finset.univ.val.map (starterTriple a b), ?_, ?_⟩
  · apply isTripleSystem_iff_mem.mpr
    intro S hS
    obtain ⟨⟨i,z⟩, _, rfl⟩ := Multiset.mem_map.mp hS
    have hz (j : Option Bool) : edgeDiff a b (i,j) ≠ 0 := by
      intro he
      exact hn (i,j) (i,j) (by simp [he])
    have h1 : a i ≠ 0 := by simpa [edgeDiff, edgeEnds] using hz none
    have h2 : b i ≠ 0 := by simpa [edgeDiff, edgeEnds] using hz (some true)
    have h3 : b i ≠ a i := by simpa [edgeDiff, edgeEnds, sub_eq_zero] using hz (some false)
    have e1 : z ≠ z + a i := by intro e; exact h1 (by simpa using (add_left_cancel (show z + a i = z + 0 by simpa using e.symm)))
    have e2 : z ≠ z + b i := by intro e; exact h2 (by simpa using (add_left_cancel (show z + b i = z + 0 by simpa using e.symm)))
    have e3 : z + a i ≠ z + b i := fun e => h3 (add_left_cancel e).symm
    simp [starterTriple, e1, e2, e3]
  intro x y hxy
  unfold pairMultiplicity
  rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val]
  let hit (p : I × V) := x ∈ starterTriple a b p ∧ y ∈ starterTriple a b p
  change (Finset.univ.filter hit).card = _
  have hitRole (i : I) (z : V) : hit (i,z) ↔ ∃ j,
      (edgeDiff a b (i,j) = y-x ∧ z = x - (edgeEnds a b i j).1) ∨
      (edgeDiff a b (i,j) = x-y ∧ z = y - (edgeEnds a b i j).1) := by
    rw [show hit (i,z) ↔ _ from starterPair hxy]
    apply exists_congr
    intro j
    let l := (edgeEnds a b i j).1
    let r := (edgeEnds a b i j).2
    change ((x = z+l ∧ y = z+r) ∨ (y = z+l ∧ x = z+r)) ↔
      ((r-l = y-x ∧ z = x-l) ∨ (r-l = x-y ∧ z = y-l))
    have cancel {l r u v : V} (h : r-l = v-u) : u-l+r = v := by
      calc
        u-l+r = u+(r-l) := by abel
        _ = u+(v-u) := by rw [h]
        _ = v := by abel
    constructor
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · left; constructor <;> abel
      · right; constructor <;> abel
    · rintro (⟨h,rfl⟩ | ⟨h,rfl⟩)
      · exact Or.inl ⟨by abel, (cancel h).symm⟩
      · exact Or.inr ⟨by abel, (cancel h).symm⟩
  by_cases h : ∃ p, edgeDiff a b p = y-x ∨ edgeDiff a b p = x-y
  · rw [ite_eq_left h, Finset.card_eq_one_iff_existsUnique]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨⟨i,j⟩, h | h⟩ := h
    · refine ⟨(i, x - (edgeEnds a b i j).1), (hitRole _ _).2 ⟨j, Or.inl ⟨h,rfl⟩⟩, ?_⟩
      rintro ⟨i',z'⟩ h'
      obtain ⟨j', ⟨he,hz⟩ | ⟨he,hz⟩⟩ := (hitRole _ _).1 h'
      · have e := hi (he.trans h.symm)
        cases e
        rw [hz]
      · exact (hn (i,j) (i',j') (by rw [h, he, neg_sub])).elim
    · refine ⟨(i, y - (edgeEnds a b i j).1), (hitRole _ _).2 ⟨j, Or.inr ⟨h,rfl⟩⟩, ?_⟩
      rintro ⟨i',z'⟩ h'
      obtain ⟨j', ⟨he,hz⟩ | ⟨he,hz⟩⟩ := (hitRole _ _).1 h'
      · exact (hn (i,j) (i',j') (by rw [h, he, neg_sub])).elim
      · have e := hi (he.trans h.symm)
        cases e
        rw [hz]
  · rw [ite_eq_right h, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨i,z⟩ hz
    obtain ⟨j, ⟨he,_⟩ | ⟨he,_⟩⟩ := (hitRole _ _).1 hz
    · exact h ⟨(i,j), Or.inl he⟩
    · exact h ⟨(i,j), Or.inr he⟩

end Development

private def roleIndex : Option Bool → Fin 3
  | none => 0
  | some false => 1
  | some true => 2

private theorem roleIndex_bijective : Function.Bijective roleIndex := by
  constructor
  · rintro (_ | (_|_)) (_ | (_|_)) <;> simp [roleIndex]
  · intro j
    have h : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide +kernel
    rcases h j with rfl | rfl | rfl
    · exact ⟨none, rfl⟩
    · exact ⟨some false, rfl⟩
    · exact ⟨some true, rfl⟩

/-- The reflected starters decompose exactly the represented cyclic distance classes. -/
theorem reflectedTrianglePacking (k s : ℕ) (hk : 2 ≤ k) (hs : s ≤ 1) :
    ∃ T : Blocks (ZMod (6*k)), IsTripleSystem T ∧ ∀ x y, x ≠ y →
      pairMultiplicity T x y = if ∃ p : Fin (k-2) × Fin 3,
        (reflectedDistance (k-2) s p : ZMod (6*k)) = y-x ∨
        (reflectedDistance (k-2) s p : ZMod (6*k)) = x-y then 1 else 0 := by
  classical
  letI : NeZero (6*k) := ⟨by omega⟩
  let r := k-2
  let a (i : Fin r) : ZMod (6*k) := (i.val+1 : ℕ)
  let b (i : Fin r) : ZMod (6*k) := (reflectedLower r s (i.val+1)+(i.val+1) : ℕ)
  let key (p : Fin r × Option Bool) : Fin r × Fin 3 := (p.1, roleIndex p.2)
  have e (p : Fin r × Option Bool) :
      edgeDiff a b p = (reflectedDistance r s (key p) : ZMod (6*k)) := by
    rcases p with ⟨i,(_ | (_|_))⟩ <;>
      simp [edgeDiff, edgeEnds, reflectedDistance, key, roleIndex, a, b]
  have bounds (p : Fin r × Fin 3) :
      0 < reflectedDistance r s p ∧ reflectedDistance r s p < 3*k := by
    have hb := (reflectedDistance_range r s _).mp ⟨p,rfl⟩
    dsimp only [r] at hb ⊢
    rcases hb with ⟨hp,hq⟩ | ⟨hp,hq,hr⟩ <;> constructor <;> omega
  have uniq : Function.Injective (edgeDiff a b) := by
    intro p q he
    rw [e, e] at he
    have he' := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by have := (bounds (key p)).2; omega),
      ZMod.val_natCast_of_lt (by have := (bounds (key q)).2; omega)] at he'
    have hh := reflectedDistance_injective r s he'
    apply Prod.ext
    · change (key p).1 = (key q).1
      exact congrArg Prod.fst hh
    · exact roleIndex_bijective.1 (congrArg Prod.snd hh)
  have noOpposite (p q : Fin r × Option Bool) : edgeDiff a b p ≠ -edgeDiff a b q := by
    intro he
    have hzero : (↑(reflectedDistance r s (key p) + reflectedDistance r s (key q)) : ZMod (6*k)) = 0 := by
      rw [Nat.cast_add, ← e, ← e, he, neg_add_cancel]
    have hh := congrArg ZMod.val hzero
    rw [ZMod.val_natCast_of_lt (by have := (bounds (key p)).2; have := (bounds (key q)).2; omega),
      ZMod.val_zero] at hh
    have := (bounds (key p)).1
    omega
  obtain ⟨T,hT,hcnt⟩ := develops_starters a b uniq noOpposite
  refine ⟨T,hT,fun x y hxy => ?_⟩
  rw [hcnt x y hxy]
  have he : (∃ p, edgeDiff a b p = y-x ∨ edgeDiff a b p = x-y) ↔
      (∃ p, (reflectedDistance r s p : ZMod (6*k)) = y-x ∨
        (reflectedDistance r s p : ZMod (6*k)) = x-y) := by
    constructor
    · rintro ⟨p,hp⟩
      exact ⟨key p, by simpa only [e] using hp⟩
    · rintro ⟨⟨i,j⟩,hp⟩
      obtain ⟨j',rfl⟩ := roleIndex_bijective.2 j
      exact ⟨(i,j'), by simpa only [e, key] using hp⟩
  simp only [he, r]

private theorem thirdColor (x y : Fin 3) (h : x ≠ y) : ∃! z : Fin 3, z ≠ x ∧ z ≠ y := by
  have hh : ∀ x y : Fin 3, x ≠ y → ∃ z : Fin 3, (z ≠ x ∧ z ≠ y) ∧
      (∀ w : Fin 3, w ≠ x ∧ w ≠ y → w = z) := by decide +kernel
  exact hh x y h

private theorem cycleColors {A : Type*} [Fintype A] (p : Equiv.Perm A) (hfix : ∀ x, p x ≠ x) :
    ∃ c : A → Fin 3, ∀ x, c (p x) ≠ c x := by
  classical
  have onlyTwo : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide +kernel
  have hc (s : Finset A) : ∃ c : A → Fin 3, ∀ x ∈ s, p x ∈ s → c (p x) ≠ c x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨c,hc⟩ := ih
      obtain ⟨k,hk,hk'⟩ := onlyTwo (c (p a)) (c (p.symm a))
      refine ⟨fun x => if x = a then k else c x, ?_⟩
      intro x hx hy
      by_cases hxa : x = a
      · subst x
        simpa [hfix a] using hk.symm
      · by_cases hya : p x = a
        · have he : x = p.symm a := by rw [← hya, p.symm_apply_apply]
          have hn : p.symm a ≠ a := he ▸ hxa
          simpa [hya,he,hn] using hk'
        · simpa [hxa,hya] using hc x (Finset.mem_of_mem_insert_of_ne hx hxa)
              (Finset.mem_of_mem_insert_of_ne hy hya)
  obtain ⟨c,hc⟩ := hc Finset.univ
  exact ⟨c,fun x => hc x (Finset.mem_univ _) (Finset.mem_univ _)⟩

private noncomputable def prismMate {A : Type*} (p : Equiv.Perm A) (c : A → Fin 3) (i : Fin 3)
    (x : A × Bool) : A × Bool :=
  if c x.1 = i then (p x.1, x.2)
  else if c (p.symm x.1) = i then (p.symm x.1, x.2)
  else (x.1, !x.2)

/-- Two copies of permutation cycles, joined by the identity matching, split into three factors. -/
theorem prism_factors {A : Type*} [Fintype A] (p : Equiv.Perm A) (h₂ : ∀ x, p (p x) ≠ x) :
    ∃ f : Fin 3 → A × Bool → A × Bool,
    (∀ i, Function.Involutive (f i)) ∧ (∀ i x, f i x ≠ x) ∧
    (∀ x y, (∃! i, f i x = y) ↔ y = (p x.1,x.2) ∨ y = (p.symm x.1,x.2) ∨ y = (x.1,!x.2)) ∧
    (∀ x i, f i x = (p x.1,x.2) ∨ f i x = (p.symm x.1,x.2) ∨ f i x = (x.1,!x.2)) := by
  classical
  have hp (x : A) : p x ≠ x := fun h => h₂ x (by simp [h])
  have hpi (x : A) : p.symm x ≠ x := fun h => hp x (by rw [← h, p.apply_symm_apply, h])
  have hsep (x : A) : p x ≠ p.symm x := fun h => h₂ x (by rw [h, p.apply_symm_apply])
  obtain ⟨c,hc⟩ := cycleColors p hp
  have hcol (x : A) : c x ≠ c (p.symm x) := by simpa using hc (p.symm x)
  refine ⟨prismMate p c, ?_, ?_, ?_, ?_⟩
  · rintro i ⟨x,b⟩
    by_cases he : c x = i
    · have hn : c (p x) ≠ i := by simpa [←he] using hc x
      simp [prismMate, he, hn]
    · by_cases ge : c (p.symm x) = i <;> simp [prismMate, he, ge]
  · rintro i ⟨x,b⟩
    by_cases he : c x = i
    · simp [prismMate, he, hp]
    · by_cases ge : c (p.symm x) = i <;> simp [prismMate, he, ge, hpi]
  · rintro ⟨x,b⟩ y
    have hh (i : Fin 3) : prismMate p c i (x,b) = y ↔
        (c x = i ∧ y = (p x,b)) ∨
        (c (p.symm x) = i ∧ y = (p.symm x,b)) ∨
        (i ≠ c x ∧ i ≠ c (p.symm x) ∧ y = (x,!b)) := by
      by_cases he : c x = i
      · have hne : c (p.symm x) ≠ i := fun h => hcol x (he.trans h.symm)
        simp [prismMate, he, hne, eq_comm]
      · by_cases ge : c (p.symm x) = i
        · simp [prismMate, he, ge, eq_comm]
        · simp [prismMate, he, ge, Ne.symm he, Ne.symm ge, eq_comm]
    change (∃! i, prismMate p c i (x,b) = y) ↔ _
    constructor
    · rintro ⟨i,hi,_⟩
      rcases (hh i).1 hi with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,_,h⟩ <;> tauto
    · rintro (rfl | rfl | rfl)
      · have hR : (p x,b) ≠ (x,!b) := fun h => hp x (congrArg Prod.fst h)
        have hL : (p x,b) ≠ (p.symm x,b) := fun h => hsep x (congrArg Prod.fst h)
        simpa [hh, hR, hL] using (show ∃! i, c x = i from ⟨c x,rfl,fun _ h => h.symm⟩)
      · have hR : (p.symm x,b) ≠ (x,!b) := fun h => hpi x (congrArg Prod.fst h)
        have hL : (p.symm x,b) ≠ (p x,b) := fun h => hsep x (congrArg Prod.fst h).symm
        simpa [hh, hR, hL] using (show ∃! i, c (p.symm x) = i from ⟨_,rfl,fun _ h => h.symm⟩)
      · have hR : (x,!b) ≠ (p x,b) := fun h => hp x (congrArg Prod.fst h).symm
        have hL : (x,!b) ≠ (p.symm x,b) := fun h => hpi x (congrArg Prod.fst h).symm
        simpa [hh, hR, hL] using thirdColor (c x) (c (p.symm x)) (hcol x)

  · intro x i
    unfold prismMate
    split_ifs <;> simp

private def cyclicShift (k : ℕ) : ℕ :=
  if k % 2 = 0 ∧ ((k-2)+1+2*((k-2+1)/2)+(k-2)/2) % 2 = 0 then 1 else 0

/-- For distances below the antipode, the two cases of the cyclic construction's leave. -/
theorem reflectedResidual (k d : ℕ) (hk : 2 ≤ k) (hd : 0 < d) (hmax : d < 3*k) :
    let r := k-2
    let s := cyclicShift k
    let mid := r+1+s+2*((r+1)/2)+r/2
    (¬ ∃ p, reflectedDistance r s p = d) ↔
      if s = 0 then d = mid ∨ 3*k-4 ≤ d
      else d = r+1 ∨ d = mid ∨ 3*k-3 ≤ d := by
  dsimp only
  rw [reflectedDistance_range]
  have hs : cyclicShift k = 0 ∨ cyclicShift k = 1 := by unfold cyclicShift; split <;> simp
  rcases hs with hs | hs <;> rw [hs] <;> simp <;> omega

private abbrev cyclicParity {N : ℕ} (h : 2 ∣ N) : ZMod N →+* ZMod 2 := ZMod.castHom h _

private def parityMate {N : ℕ} (h : 2 ∣ N) (e : ZMod N) (x : ZMod N) : ZMod N :=
  if cyclicParity h x = 0 then x+e else x-e

private theorem parity_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide +kernel
  exact h x

theorem parityMate_involutive {N : ℕ} (h : 2 ∣ N) (e : ZMod N) (he : cyclicParity h e = 1) :
    Function.Involutive (parityMate h e) := by
  intro x
  rcases parity_cases (cyclicParity h x) with hx | hx
  · simp [parityMate, hx, he, -ZMod.castHom_apply]
  · have hp : cyclicParity h (x-e) = 0 := by rw [map_sub, hx, he] <;> rfl
    simp [parityMate, hx, hp, -ZMod.castHom_apply]

theorem parityMate_ne {N : ℕ} (h : 2 ∣ N) (e : ZMod N) (he : cyclicParity h e = 1) (x : ZMod N) :
    parityMate h e x ≠ x := by
  have hn : e ≠ 0 := by
    intro he0
    simpa [he0] using he
  unfold parityMate
  split_ifs <;> simp [hn]

/-- Interpret a cyclic even distance and one odd orientation as a collection of prisms. -/
theorem cyclic_prism_factors {N : ℕ} [NeZero N] (hN : 2 ∣ N) (d e : ZMod N)
    (hd : cyclicParity hN d = 0) (he : cyclicParity hN e = 1) (hnd : d+d ≠ 0) :
    ∃ f : Fin 3 → ZMod N → ZMod N, (∀ i, Function.Involutive (f i)) ∧
      (∀ i x, f i x ≠ x) ∧
      (∀ x y, (∃! i, f i x = y) ↔ y = x+d ∨ y = x-d ∨ y = parityMate hN e x) ∧
      (∀ x i, f i x = x+d ∨ f i x = x-d ∨ f i x = parityMate hN e x) := by
  classical
  let A := {x : ZMod N // cyclicParity hN x = 0}
  let p : Equiv.Perm A :=
    { toFun := fun x => ⟨x.val+d, by simp [x.property, hd, -ZMod.castHom_apply]⟩
      invFun := fun x => ⟨x.val-d, by rw [map_sub, x.property, hd] <;> rfl⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun x => Subtype.ext (by simp) }
  let phi (x : A × Bool) := x.1.val + if x.2 then e else 0
  have phiP (x : A × Bool) : cyclicParity hN (phi x) = if x.2 then 1 else 0 := by
    rcases x with ⟨x,_ | _⟩ <;> simp [phi, x.property, he, -ZMod.castHom_apply]
  let E : A × Bool ≃ ZMod N := Equiv.ofBijective phi ⟨by
    rintro ⟨x,b⟩ ⟨y,c⟩ h
    have hpar := congrArg (cyclicParity hN) h
    rw [phiP, phiP] at hpar
    have hbc : b = c := by cases b <;> cases c <;> simp_all
    subst c
    have hf : x.val = y.val := add_right_cancel h
    cases Subtype.ext hf
    rfl, by
    intro x
    rcases parity_cases (cyclicParity hN x) with hx | hx
    · exact ⟨(⟨x,hx⟩,false),by simp [phi]⟩
    · exact ⟨(⟨x-e,by rw [map_sub, hx, he] <;> rfl⟩,true),by simp [phi]⟩⟩
  have fwd (x : A × Bool) : E (p x.1,x.2) = E x+d := by
    change (x.1.val+d) + (if x.2 then e else 0) = (x.1.val + (if x.2 then e else 0))+d
    abel
  have bwd (x : A × Bool) : E (p.symm x.1,x.2) = E x-d := by
    change (x.1.val-d) + (if x.2 then e else 0) = (x.1.val + (if x.2 then e else 0))-d
    abel
  have flip (x : A × Bool) : E (x.1,!x.2) = parityMate hN e (E x) := by
    rcases x with ⟨x,_|_⟩
    · change phi (x,true) = parityMate hN e (phi (x,false))
      simp [parityMate, phi, x.property, -ZMod.castHom_apply]
    · change phi (x,false) = parityMate hN e (phi (x,true))
      simp [parityMate, phi, x.property, he, -ZMod.castHom_apply]
  have h₂ (x : A) : p (p x) ≠ x := by
    intro heq
    have hh : x.val + d + d = x.val := congrArg Subtype.val heq
    exact hnd (add_left_cancel (show x.val+(d+d) = x.val+0 by simpa [add_assoc] using hh))
  obtain ⟨f, hf, hn, hc, hall⟩ := prism_factors p h₂
  refine ⟨fun i x => E (f i (E.symm x)), ?_, ?_, ?_, ?_⟩
  · intro i x
    simp only [Equiv.symm_apply_apply, hf i (E.symm x), Equiv.apply_symm_apply]
  · intro i x hh
    exact hn i (E.symm x) (E.injective (hh.trans (E.apply_symm_apply x).symm))
  · intro x y
    obtain ⟨u,rfl⟩ := E.surjective x
    obtain ⟨v,rfl⟩ := E.surjective y
    rw [← fwd, ← bwd, ← flip]
    simp only [Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
    exact hc u v
  · intro x i
    obtain ⟨u,rfl⟩ := E.surjective x
    rw [← fwd, ← bwd, ← flip]
    simpa only [Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq] using hall u i

section ElevenFactors

private def Factors (V : Type*) [DecidableEq V] (n : ℕ) (C : V → V → ℕ) : Prop :=
  ∃ f : Fin n → V → V, (∀ i, Function.Involutive (f i)) ∧
    (∀ i x, f i x ≠ x) ∧ ∀ x y, (∑ i, if f i x = y then 1 else 0) = C x y

private theorem factors_add {V : Type*} [DecidableEq V] {a b : ℕ} {A B : V → V → ℕ}
    (hA : Factors V a A) (hB : Factors V b B) : Factors V (a+b) (fun x y => A x y+B x y) := by
  obtain ⟨f,hf,hn,hc⟩ := hA
  obtain ⟨g,hg,hm,hd⟩ := hB
  refine ⟨Fin.addCases f g, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (motive := fun i => Function.Involutive (Fin.addCases f g i)) ?_ ?_ i <;>
      intro j <;> simpa using (by first | exact hf j | exact hg j)
  · intro i
    refine Fin.addCases (motive := fun i => ∀ x : V, Fin.addCases f g i x ≠ x) ?_ ?_ i <;>
      intro j <;> simpa using (by first | exact hn j | exact hm j)
  · intro x y
    rw [Fin.sum_univ_add]
    simpa using congrArg₂ Nat.add (hc x y) (hd x y)

private theorem factors_one {V : Type*} [DecidableEq V] (f : V → V)
    (hf : Function.Involutive f) (hn : ∀ x, f x ≠ x) :
    Factors V 1 (fun x y => if f x = y then 1 else 0) := by
  exact ⟨fun _ => f, fun _ => hf, fun _ => hn, by simp⟩

variable {k : ℕ} [NeZero (6*k)]

private def unsignedDist (x y : ZMod (6*k)) : ℕ := min (y-x).val (x-y).val

private theorem opposite_val (z : ZMod (6*k)) (hz : z ≠ 0) : (-z).val = 6*k-z.val := by
  have hp : 0 < z.val := by
    by_contra! h
    exact hz (by simpa [Nat.eq_zero_of_le_zero h] using (ZMod.natCast_zmod_val z).symm)
  have hlt := ZMod.val_lt z
  have hc : ((6*k-z.val : ℕ) : ZMod (6*k)) = -z := by
    apply eq_neg_of_add_eq_zero_left
    calc
      ((6*k-z.val : ℕ) : ZMod (6*k)) + z = ((6*k-z.val : ℕ) : ZMod (6*k)) + (z.val : ZMod (6*k)) :=
        congrArg _ (ZMod.natCast_zmod_val z).symm
      _ = 0 := by rw [← Nat.cast_add, Nat.sub_add_cancel hlt.le, ZMod.natCast_self]
  rw [← hc, ZMod.val_natCast_of_lt (by omega)]

private theorem unsigned_bounds (x y : ZMod (6*k)) (hxy : x ≠ y) :
    0 < unsignedDist x y ∧ unsignedDist x y ≤ 3*k := by
  have h := opposite_val (y-x) (sub_ne_zero.mpr hxy.symm)
  rw [neg_sub] at h
  have hl := ZMod.val_lt (y-x)
  have hp : 0 < (y-x).val := by
    by_contra! h
    exact (sub_ne_zero.mpr hxy.symm) (by simpa [Nat.eq_zero_of_le_zero h] using (ZMod.natCast_zmod_val (y-x)).symm)
  unfold unsignedDist
  omega

private theorem unsigned_iff (x y : ZMod (6*k)) (d : ℕ) (hd : 0 < d) (hm : d ≤ 3*k) :
    unsignedDist x y = d ↔ y = x+(d : ZMod (6*k)) ∨ y = x-(d : ZMod (6*k)) := by
  have hlt : d < 6*k := by omega
  have hk : 0 < 6*k := by omega
  have castVal (z : ZMod (6*k)) : z.val = d ↔ z = (d : ZMod (6*k)) := by
    constructor
    · intro h; rw [← ZMod.natCast_zmod_val z, h]
    · rintro rfl; exact ZMod.val_natCast_of_lt hlt
  have h₁ : (y-x).val = d ↔ y = x+(d : ZMod (6*k)) := by
    rw [castVal, sub_eq_iff_eq_add, add_comm]
  have h₂ : (x-y).val = d ↔ y = x-(d : ZMod (6*k)) := by
    rw [castVal, eq_sub_iff_add_eq, sub_eq_iff_eq_add, eq_comm, add_comm]
  rw [← h₁, ← h₂]
  by_cases h : y-x = 0
  · rw [sub_eq_zero.mp h, sub_self, ZMod.val_zero]
    simp [Nat.ne_of_lt hd, unsignedDist]
  · have ho := opposite_val _ h
    rw [neg_sub] at ho
    unfold unsignedDist
    have hl := ZMod.val_lt (y-x)
    omega

private theorem natCyclicParity (h : 2 ∣ 6*k) (d : ℕ) (i : ZMod 2) (hd : d % 2 = i.val) :
    cyclicParity h (d : ZMod (6*k)) = i := by
  rw [map_natCast, ← ZMod.natCast_zmod_val i, ← hd]
  exact (ZMod.natCast_zmod_val (d : ZMod 2)).symm

private theorem short_double_ne (d : ℕ) (hd : 0 < d) (hm : d < 3*k) :
    (d : ZMod (6*k))+(d : ZMod (6*k)) ≠ 0 := by
  rw [← Nat.cast_add]
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
  omega

private theorem antipode_double : ((3*k : ℕ) : ZMod (6*k)) + ((3*k : ℕ) : ZMod (6*k)) = 0 := by
  rw [← Nat.cast_add, show 3*k+3*k = 6*k by omega, ZMod.natCast_self]

private theorem antipode_neg : -((3*k : ℕ) : ZMod (6*k)) = ((3*k : ℕ) : ZMod (6*k)) :=
  (eq_neg_of_add_eq_zero_left antipode_double).symm

private theorem mate_orientations (h : 2 ∣ 6*k) (e : ZMod (6*k)) (x y : ZMod (6*k)) :
    (parityMate h e x = y ∨ parityMate h (-e) x = y) ↔ y = x+e ∨ y = x-e := by
  by_cases hx : cyclicParity h x = 0 <;>
    simp only [parityMate, hx, ite_true, ite_false, sub_eq_add_neg, neg_neg, eq_comm] <;> tauto

private theorem mate_disjoint (h : 2 ∣ 6*k) (e : ZMod (6*k)) (he : e+e ≠ 0) (x y : ZMod (6*k)) :
    ¬ (parityMate h e x = y ∧ parityMate h (-e) x = y) := by
  rintro ⟨h₁,h₂⟩
  have heq := h₁.trans h₂.symm
  apply he
  by_cases hx : cyclicParity h x = 0 <;>
    simp only [parityMate, hx, ite_true, ite_false, sub_eq_add_neg, neg_neg, add_left_cancel_iff] at heq
  · exact eq_neg_iff_add_eq_zero.mp heq
  · exact eq_neg_iff_add_eq_zero.mp heq.symm

private theorem mate_sum (h : 2 ∣ 6*k) (e : ℕ) (he : 0 < e) (hm : e < 3*k)
    (x y : ZMod (6*k)) :
    (if parityMate h (e : ZMod (6*k)) x = y then 1 else 0) +
    (if parityMate h (-(e : ZMod (6*k))) x = y then 1 else 0) =
    if unsignedDist x y = e then 1 else 0 := by
  simp only [unsigned_iff _ _ _ he hm.le, ← mate_orientations h]
  have hn := mate_disjoint h _ (short_double_ne e he hm) x y
  split_ifs <;> tauto

private theorem antipode_mate (h : 2 ∣ 6*k) (hk : 0 < k) (x y : ZMod (6*k)) :
    parityMate h ((3*k : ℕ) : ZMod (6*k)) x = y ↔ unsignedDist x y = 3*k := by
  rw [unsigned_iff _ _ _ (by omega) le_rfl, ← mate_orientations h, antipode_neg, or_self]

private theorem oddFactors (h : 2 ∣ 6*k) (e : ℕ) (he : 0 < e) (hm : e < 3*k) (ho : e%2 = 1) :
    Factors (ZMod (6*k)) 2 (fun x y => if unsignedDist x y = e then 1 else 0) := by
  have hp := natCyclicParity h e 1 (by change e % 2 = 1; exact ho)
  have hn : cyclicParity h (-(e : ZMod (6*k))) = 1 := by rw [map_neg, hp]; decide
  have H := factors_add
    (factors_one _ (parityMate_involutive h _ hp) (parityMate_ne h _ hp))
    (factors_one _ (parityMate_involutive h _ hn) (parityMate_ne h _ hn))
  simpa only [mate_sum h e he hm] using H

private theorem antipodeFactors (hk : 0 < k) :
    Factors (ZMod (6*k)) 1 (fun x y => if unsignedDist x y = 3*k then 1 else 0) := by
  let e : ZMod (6*k) := (3*k : ℕ)
  have hn : e ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    dsimp [e] at hv
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  have hf : Function.Involutive (fun x : ZMod (6*k) => x+e) := by
    intro x; change x+e+e = x; rw [add_assoc, antipode_double, add_zero]
  have H := factors_one _ hf (fun x h => hn (add_left_cancel (show x+e = x+0 by simpa using h)))
  have hh (x y : ZMod (6*k)) : x+e = y ↔ unsignedDist x y = 3*k := by
    rw [unsigned_iff _ _ _ (by omega) le_rfl, sub_eq_add_neg, antipode_neg, or_self, eq_comm]
  simpa only [hh] using H

private theorem prismCount (h : 2 ∣ 6*k) (d e : ℕ) (hd : 0 < d) (hm : d < 3*k)
    (hd₂ : d%2 = 0) (he₂ : e%2 = 1) :
    Factors (ZMod (6*k)) 3 (fun x y => if unsignedDist x y = d ∨
      parityMate h (e : ZMod (6*k)) x = y then 1 else 0) := by
  classical
  obtain ⟨f,hf,hn,hc,ha⟩ := cyclic_prism_factors h _ _
    (natCyclicParity h d 0 (by simpa using hd₂))
    (natCyclicParity h e 1 (by change e % 2 = 1; exact he₂)) (short_double_ne d hd hm)
  refine ⟨f,hf,hn,fun x y => ?_⟩
  have H (x y : ZMod (6*k)) : (unsignedDist x y = d ∨ parityMate h (e : ZMod (6*k)) x = y) ↔
      ∃! i, f i x = y := by
    rw [hc, unsigned_iff _ _ _ hd hm.le]
    aesop
  have hs : (∑ i, if f i x = y then 1 else 0) = (Finset.univ.filter (fun i => f i x = y)).card := by
    simp [Finset.sum_ite]
  dsimp only
  rw [hs]
  split_ifs with hh
  · rw [Finset.card_eq_one_iff_existsUnique]
    simpa using (H x y).1 hh
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hy := (Finset.mem_filter.mp hi).2
    exact hh ((H x y).2 ((hc x y).2 (by simpa only [hy] using (ha x i))))

private theorem pairedShortFactors (h : 2 ∣ 6*k) (d e : ℕ) (hd : 0 < d) (hm : d < 3*k)
    (he : 0 < e) (hem : e < 3*k) (hd₂ : d%2 = 0) (he₂ : e%2 = 1) :
    Factors (ZMod (6*k)) 4 (fun x y => (if unsignedDist x y = d then 1 else 0) +
      (if unsignedDist x y = e then 1 else 0)) := by
  have hp := natCyclicParity h e 1 (by change e % 2 = 1; exact he₂)
  have hn : cyclicParity h (-(e : ZMod (6*k))) = 1 := by rw [map_neg, hp]; decide
  have H := factors_add (prismCount h d e hd hm hd₂ he₂)
    (factors_one _ (parityMate_involutive h _ hn) (parityMate_ne h _ hn))
  have hh (x y : ZMod (6*k)) : ¬ (unsignedDist x y = d ∧ parityMate h (e : ZMod (6*k)) x = y) := by
    rintro ⟨ha,hb⟩
    have hc : unsignedDist x y = e := (unsigned_iff _ _ _ he hem.le).2 ((mate_orientations h _ _ _).1 (Or.inl hb))
    omega
  have heq (x y : ZMod (6*k)) :
      (if unsignedDist x y = d ∨ parityMate h (e : ZMod (6*k)) x = y then 1 else 0) =
      (if unsignedDist x y = d then 1 else 0) + (if parityMate h (e : ZMod (6*k)) x = y then 1 else 0) := by
    have := hh x y
    split_ifs <;> first | rfl | tauto
  simpa only [heq, Nat.add_assoc, mate_sum h e he hem] using H

private theorem pairedAntipodeFactors (h : 2 ∣ 6*k) (d : ℕ) (hd : 0 < d) (hm : d < 3*k)
    (hd₂ : d%2 = 0) (he₂ : (3*k)%2 = 1) :
    Factors (ZMod (6*k)) 3 (fun x y => (if unsignedDist x y = d then 1 else 0) +
      (if unsignedDist x y = 3*k then 1 else 0)) := by
  have hh (x y : ZMod (6*k)) :
      (if unsignedDist x y = d ∨ unsignedDist x y = 3*k then 1 else 0) =
      (if unsignedDist x y = d then 1 else 0) + (if unsignedDist x y = 3*k then 1 else 0) := by
    split_ifs <;> omega
  simpa only [antipode_mate h (by omega), hh] using prismCount h d (3*k) hd hm hd₂ he₂

private theorem adjacentFactors (h : 2 ∣ 6*k) (d : ℕ) (hd : 0 < d) (hm : d+1 < 3*k) :
    Factors (ZMod (6*k)) 4 (fun x y => (if unsignedDist x y = d then 1 else 0) +
      (if unsignedDist x y = d+1 then 1 else 0)) := by
  by_cases hp : d%2 = 0
  · exact pairedShortFactors h d (d+1) hd (by omega) (by omega) hm hp (by omega)
  · simpa only [Nat.add_comm] using
      pairedShortFactors h (d+1) d (by omega) hm hd (by omega) (by omega) (by omega)

set_option maxHeartbeats 1000000 in
/-- Factor the exact complement of the reflected starter distances, including the antipode. -/
private theorem reflectedComplement (hk : 2 ≤ k) :
    ∃ f : Fin 11 → ZMod (6*k) → ZMod (6*k), (∀ i, Function.Involutive (f i)) ∧
      (∀ i x, f i x ≠ x) ∧ ∀ x y, x ≠ y →
        (∑ i, if f i x = y then 1 else 0) =
          if ∃ p, reflectedDistance (k-2) (cyclicShift k) p = unsignedDist x y then 0 else 1 := by
  classical
  let h : 2 ∣ 6*k := ⟨3*k, by omega⟩
  let s := cyclicShift k
  let mid := k-2+1+s+2*((k-2+1)/2)+(k-2)/2
  have hs : s = (if k%2 = 0 ∧ (k-2+1+2*((k-2+1)/2)+(k-2)/2)%2 = 0 then 1 else 0) := rfl
  have hsmax : s ≤ 1 := by rw [hs]; split <;> omega
  have hm₁ : k-2+1 ≤ mid := by dsimp only [mid]; omega
  have hm₂ : mid ≤ 3*k-5+s := by dsimp only [mid]; omega
  have residual (d : ℕ) (hd : 0 < d) (hm : d ≤ 3*k) :
      (¬ ∃ p, reflectedDistance (k-2) s p = d) ↔ d = 3*k ∨
        (if s = 0 then d = mid ∨ 3*k-4 ≤ d else d = k-2+1 ∨ d = mid ∨ 3*k-3 ≤ d) := by
    by_cases he : d = 3*k
    · subst d
      simp only [true_or, iff_true]
      rw [reflectedDistance_range]
      omega
    · simpa only [he, false_or] using reflectedResidual k d hk hd (by omega)
  have finish {C : ZMod (6*k) → ZMod (6*k) → ℕ} (H : Factors (ZMod (6*k)) 11 C)
      (HC : ∀ x y, x ≠ y → C x y =
        if ¬ ∃ p, reflectedDistance (k-2) s p = unsignedDist x y then 1 else 0) :
      ∃ f : Fin 11 → ZMod (6*k) → ZMod (6*k), (∀ i, Function.Involutive (f i)) ∧
        (∀ i x, f i x ≠ x) ∧ ∀ x y, x ≠ y →
          (∑ i, if f i x = y then 1 else 0) =
            if ∃ p, reflectedDistance (k-2) s p = unsignedDist x y then 0 else 1 := by
    obtain ⟨f,hf,hn,hc⟩ := H
    refine ⟨f,hf,hn,fun x y hxy => ?_⟩
    rw [hc, HC x y hxy]
    by_cases H : ∃ p, reflectedDistance (k-2) s p = unsignedDist x y <;> simp [H]
  by_cases hzero : s = 0
  · have top := factors_add (adjacentFactors h (3*k-4) (by omega) (by omega))
      (adjacentFactors h (3*k-2) (by omega) (by omega))
    have tail : Factors (ZMod (6*k)) 3 (fun x y =>
        (if unsignedDist x y = mid then 1 else 0) +
        (if unsignedDist x y = 3*k then 1 else 0)) := by
      by_cases hodd : mid % 2 = 1
      · exact factors_add (oddFactors h mid (by omega) (by omega) hodd) (antipodeFactors (by omega))
      · have hp : k%2 = 1 := by
          have H : mid = k-2+1+2*((k-2+1)/2)+(k-2)/2 := by dsimp only [mid]; omega
          split at hs <;> omega
        exact pairedAntipodeFactors h mid (by omega) (by omega) (by omega) (by omega)
    apply finish (factors_add top tail)
    intro x y hxy
    obtain ⟨hd,hm⟩ := unsigned_bounds x y hxy
    simp only [residual _ hd hm, if_pos hzero]
    split_ifs <;> omega
  · have hs₁ : s = 1 := by omega
    have hp : k%2 = 0 ∧ (k-2+1+2*((k-2+1)/2)+(k-2)/2)%2 = 0 := by
      split at hs <;> aesop
    have hm₃ : k-2+1 < mid := by dsimp only [mid]; omega
    have top := pairedShortFactors h (3*k-2) (3*k-3) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have mids := factors_add (oddFactors h (k-2+1) (by omega) (by omega) (by omega))
      (oddFactors h mid (by omega) (by omega) (by dsimp only [mid]; omega))
    apply finish (factors_add top (factors_add mids
      (factors_add (oddFactors h (3*k-1) (by omega) (by omega) (by omega)) (antipodeFactors (by omega)))))
    intro x y hxy
    obtain ⟨hd,hm⟩ := unsigned_bounds x y hxy
    simp only [residual _ hd hm, if_neg hzero]
    split_ifs <;> omega

/-- The eleven-point hole design on `6*k` outside points. -/
theorem elevenHole_cyclic (k : ℕ) (hk : 2 ≤ k) :
    ∃ G : Blocks (Fin (6*k) ⊕ Fin 11), IsElevenHole G := by
  classical
  letI : NeZero (6*k) := ⟨by omega⟩
  let s := cyclicShift k
  have hs : s ≤ 1 := by unfold s cyclicShift; split <;> omega
  obtain ⟨T,hT,hcount⟩ := reflectedTrianglePacking k s hk hs
  obtain ⟨f,hf,hn,hcomp⟩ := reflectedComplement hk
  let E : Fin (6*k) ≃ ZMod (6*k) := (ZMod.finEquiv _).toEquiv
  apply elevenHole_of_matchings (T.map (Finset.map E.symm.toEmbedding)) ((isTripleSystem_map _ _).2 hT)
    (fun i x => E.symm (f i (E x)))
  · intro i x
    simp only [Equiv.apply_symm_apply, hf i (E x), Equiv.symm_apply_apply]
  · intro i x he
    exact hn i (E x) (E.symm_apply_eq.mp he)
  · intro x y hxy
    have hne := fun he => hxy (E.injective he)
    rw [pairMultiplicity_relabel, Equiv.symm_symm, hcount _ _ hne]
    simp only [Equiv.symm_apply_eq, hcomp _ _ hne]
    have H : (∃ p, (reflectedDistance (k-2) s p : ZMod (6*k)) = E y-E x ∨
        (reflectedDistance (k-2) s p : ZMod (6*k)) = E x-E y) ↔
        ∃ p, reflectedDistance (k-2) s p = unsignedDist (E x) (E y) := by
      apply exists_congr
      intro p
      let d := reflectedDistance (k-2) s p
      have hb : 0 < d ∧ d ≤ 3*k := by
        have hr := (reflectedDistance_range (k-2) s d).mp ⟨p,rfl⟩
        omega
      change ((d : ZMod (6*k)) = E y-E x ∨ (d : ZMod (6*k)) = E x-E y) ↔ _
      rw [eq_comm (a := d), unsigned_iff _ _ _ hb.1 hb.2]
      constructor
      · rintro (h | h)
        · left; rw [h]; abel
        · right; rw [h]; abel
      · rintro (h | h)
        · left; rw [h]; abel
        · right; rw [h]; abel
    by_cases h : ∃ p, reflectedDistance (k-2) s p = unsignedDist (E x) (E y)
    · rw [if_pos (H.mpr h), if_pos h]
    · rw [if_neg (h ∘ H.mp), if_neg h]

end ElevenFactors

/-- Existence in the form required by the double-star transfer. -/
theorem elevenHole_exists (t : ℕ) (ht : 12 ≤ t) (hm : t % 6 = 0) :
    ∃ G : Blocks (Fin t ⊕ Fin 11), IsElevenHole G := by
  obtain ⟨k,rfl⟩ : ∃ k, t = 6*k := ⟨t/6, by omega⟩
  exact elevenHole_cyclic k (by omega)

/-- An index-one double-star fill for every old group size `n ≡ 5 (mod 6)`. -/
theorem doubleStar_exists {n : ℕ} (hn : n % 6 = 5) :
    ∃ B : Blocks (Fin n ⊕ Fin 6), IsDoubleStar B := by
  by_cases hs : n < 17
  · have h : n = 5 ∨ n = 11 := by omega
    rcases h with rfl | rfl
    · exact ⟨star5, doubleStar5⟩
    · exact ⟨star11, doubleStar11⟩
  · obtain ⟨t,rfl⟩ : ∃ t, n = t+5 := ⟨n-5, by omega⟩
    obtain ⟨G,hG⟩ := elevenHole_exists t (by omega) (by omega)
    exact doubleStar_transfer hG

/-- Six extra points suffice for three groups at index one (the upper bound for the six-point
minimum). -/
theorem works_three_groups {n : ℕ} (hn : n % 6 = 5) : Works 3 n 1 6 := by
  obtain ⟨_,hB⟩ := doubleStar_exists hn
  exact works_three_groups_of_doubleStar hB

#print axioms elevenHole_cyclic
#print axioms elevenHole_exists
#print axioms doubleStar_exists
#print axioms works_three_groups

#print axioms cyclic_prism_factors
#print axioms parityMate_involutive
#print axioms reflectedResidual
#print axioms prism_factors
#print axioms reflectedTrianglePacking
#print axioms develops_starters
#print axioms elevenHole_of_matchings
#print axioms reflectedDistance_injective
#print axioms reflectedDistance_range
#print axioms doubleStar5
#print axioms doubleStar11
#print axioms doubleStar_transfer
#print axioms works_three_groups_of_doubleStar
#print axioms works_three_groups_of_elevenHole

end SarvateZhang
