module

public import Joined.Window.Ranks

@[expose] public section

/-! §28.2: moving a selected label of an inside slab to a vacant label of an outside slab.
Acceptance of a shifted family increases between the corresponding count classes. -/

open Finset Window
open scoped BigOperators

namespace WindowShort

variable {a : Parameters}

/-- Rows of offset `j` with prescribed counts in the two slabs. -/
def countClass (b : Split a) (I O : Row a.n) (j : ℤ) (x y : ℕ) : Family a.n :=
  (b.rank j).filter fun X => (X ∩ I).card = x ∧ (X ∩ O).card = y

theorem mem_countClass {b : Split a} {I O : Row a.n} {j : ℤ} {x y : ℕ} {X : Row a.n} :
    X ∈ countClass b I O j x y ↔ X.card = a.d ∧ b.offset X = j ∧
      (X ∩ I).card = x ∧ (X ∩ O).card = y := by
  simp only [countClass, Split.rank, mem_filter, mem_slice, and_assoc]

private theorem card_swap_inter {n : ℕ} {X J : Row n} {u v : Fin n} (hu : u ∈ X) (hv : v ∉ X) :
    ((rightShift X u v ∩ J).card : ℤ) = (X ∩ J).card - (if u ∈ J then 1 else 0) +
      (if v ∈ J then 1 else 0) := by
  have huv : u ≠ v := fun h => hv (h ▸ hu)
  unfold rightShift
  by_cases h₁ : v ∈ J
  · have e : (insert v (X.erase u)) ∩ J = insert v ((X ∩ J).erase u) := by
      ext z; simp only [mem_inter, mem_insert, mem_erase]
      by_cases hz : z = v
      · subst hz; simp [h₁]
      · simp [hz, and_assoc]
    have hn : v ∉ (X ∩ J).erase u := fun h => hv (mem_inter.mp (mem_erase.mp h).2).1
    rw [e, card_insert_of_notMem hn]
    by_cases h₂ : u ∈ J
    · have hm : u ∈ X ∩ J := mem_inter.mpr ⟨hu, h₂⟩
      rw [card_erase_of_mem hm, if_pos h₁, if_pos h₂]
      have := card_pos.mpr ⟨u, hm⟩
      omega
    · rw [erase_eq_of_notMem (fun h => h₂ (mem_inter.mp h).2), if_pos h₁, if_neg h₂]
      push_cast; ring
  · have e : (insert v (X.erase u)) ∩ J = (X ∩ J).erase u := by
      ext z; simp only [mem_inter, mem_insert, mem_erase]
      by_cases hz : z = v
      · subst hz; simp [h₁]
      · simp [hz, and_assoc]
    rw [e]
    by_cases h₂ : u ∈ J
    · have hm : u ∈ X ∩ J := mem_inter.mpr ⟨hu, h₂⟩
      rw [card_erase_of_mem hm, if_neg h₁, if_pos h₂]
      have := card_pos.mpr ⟨u, hm⟩
      omega
    · rw [erase_eq_of_notMem (fun h => h₂ (mem_inter.mp h).2), if_neg h₁, if_neg h₂]
      ring

theorem swap_mem_countClass {b : Split a} {I O : Row a.n}
    (hI : I ⊆ initialSegment a.n b.m) (hO : O ⊆ (initialSegment a.n b.m)ᶜ)
    {j : ℤ} {x y : ℕ} {X : Row a.n} (hX : X ∈ countClass b I O j (x + 1) y)
    {u v : Fin a.n} (hu : u ∈ X ∩ I) (hv : v ∈ O \ X) :
    rightShift X u v ∈ countClass b I O (j - 1) x (y + 1) ∧ u < v := by
  obtain ⟨hu₁, hu₂⟩ := mem_inter.mp hu
  obtain ⟨hv₁, hv₂⟩ := mem_sdiff.mp hv
  have huM := hI hu₂
  have hvM : v ∉ initialSegment a.n b.m := mem_compl.mp (hO hv₁)
  have huO : u ∉ O := fun h => mem_compl.mp (hO h) huM
  have hvI : v ∉ I := fun h => hvM (hI h)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_countClass.mp hX
  refine ⟨mem_countClass.mpr ⟨(card_rightShift hu₁ hv₂).trans h₁, ?_, ?_, ?_⟩, ?_⟩
  · have h := card_swap_inter (J := initialSegment a.n b.m) hu₁ hv₂
    rw [if_pos huM, if_neg hvM] at h
    change ((X ∩ initialSegment a.n b.m).card : ℤ) - b.K = j at h₂
    change ((rightShift X u v ∩ initialSegment a.n b.m).card : ℤ) - b.K = j - 1
    omega
  · have h := card_swap_inter (J := I) hu₁ hv₂
    rw [if_pos hu₂, if_neg hvI] at h
    omega
  · have h := card_swap_inter (J := O) hu₁ hv₂
    rw [if_neg huO, if_pos hv₁] at h
    omega
  · have h₁ := mem_initialSegment.mp huM
    have h₂ : ¬ v.val < b.m := fun h => hvM (mem_initialSegment.mpr h)
    exact Fin.lt_def.mpr (by omega)

private theorem swap_back {n : ℕ} {X : Row n} {u v : Fin n} (hu : u ∈ X) (hv : v ∉ X) :
    insert u ((rightShift X u v).erase v) = X := by
  have huv : u ≠ v := fun h => hv (h ▸ hu)
  unfold rightShift
  rw [erase_insert (fun h => hv (mem_erase.mp h).2), insert_erase hu]

/-- Pairs of a row and a swap, counted from either end. -/
theorem swap_count {b : Split a} {I O : Row a.n}
    (hI : I ⊆ initialSegment a.n b.m) (hO : O ⊆ (initialSegment a.n b.m)ᶜ)
    (F G : Row a.n → Prop) [DecidablePred F] [DecidablePred G]
    (hFG : ∀ X u v, F X → u ∈ X → v ∉ X → u < v → G (rightShift X u v)) (j : ℤ) (x y : ℕ) :
    ((countClass b I O j (x + 1) y).filter F).card * ((x + 1) * (O.card - y)) ≤
      ((countClass b I O (j - 1) x (y + 1)).filter G).card * ((y + 1) * (I.card - x)) := by
  classical
  have h₁ : ((countClass b I O j (x + 1) y).filter F).card * ((x + 1) * (O.card - y)) =
      (((countClass b I O j (x + 1) y).filter F).sigma fun X => (X ∩ I) ×ˢ (O \ X)).card := by
    rw [card_sigma, sum_congr rfl (g := fun _ => (x + 1) * (O.card - y)), sum_const, smul_eq_mul]
    intro X hX
    obtain ⟨_, _, h₃, h₄⟩ := mem_countClass.mp (mem_filter.mp hX).1
    rw [card_product, h₃, card_sdiff, h₄]
  have h₂ : ((countClass b I O (j - 1) x (y + 1)).filter G).card * ((y + 1) * (I.card - x)) =
      (((countClass b I O (j - 1) x (y + 1)).filter G).sigma fun Y => (I \ Y) ×ˢ (Y ∩ O)).card := by
    rw [card_sigma, sum_congr rfl (g := fun _ => (y + 1) * (I.card - x)), sum_const, smul_eq_mul]
    intro Y hY
    obtain ⟨_, _, h₃, h₄⟩ := mem_countClass.mp (mem_filter.mp hY).1
    rw [card_product, h₄, card_sdiff, h₃, mul_comm]
  rw [h₁, h₂]
  refine card_le_card_of_injOn (fun p => ⟨rightShift p.1 p.2.1 p.2.2, p.2⟩) ?_ ?_
  · rintro ⟨X, u, v⟩ hp
    obtain ⟨hX, hp⟩ := mem_sigma.mp hp
    obtain ⟨hu, hv⟩ := mem_product.mp hp
    obtain ⟨hXc, hXF⟩ := mem_filter.mp hX
    obtain ⟨hs, hlt⟩ := swap_mem_countClass hI hO hXc hu hv
    have hu₁ := (mem_inter.mp hu).1
    have hv₂ := (mem_sdiff.mp hv).2
    have huv : u ≠ v := hlt.ne
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨hs, hFG X u v hXF hu₁ hv₂ hlt⟩, mem_product.mpr
      ⟨mem_sdiff.mpr ⟨(mem_inter.mp hu).2, ?_⟩, mem_inter.mpr ⟨?_, (mem_sdiff.mp hv).1⟩⟩⟩
    · simp [rightShift, huv]
    · simp [rightShift]
  · rintro ⟨X, u, v⟩ hp ⟨X', u', v'⟩ hp' he
    obtain ⟨_, hp⟩ := mem_sigma.mp hp
    obtain ⟨hu, hv⟩ := mem_product.mp hp
    obtain ⟨_, hp'⟩ := mem_sigma.mp hp'
    obtain ⟨hu', hv'⟩ := mem_product.mp hp'
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at he
    obtain ⟨he, rfl, rfl⟩ := he
    have : X = X' := (swap_back (X := X) (mem_inter.mp hu).1 (mem_sdiff.mp hv).2).symm.trans
      ((congrArg (fun Z => insert u (Z.erase v)) he).trans
        (swap_back (X := X') (mem_inter.mp hu').1 (mem_sdiff.mp hv').2))
    rw [this]

/-- One swap: the acceptance density increases. -/
theorem swap_density {b : Split a} {I O : Row a.n} {D : Family a.n} (hD : Shifted D)
    (hI : I ⊆ initialSegment a.n b.m) (hO : O ⊆ (initialSegment a.n b.m)ᶜ)
    (j : ℤ) {x y : ℕ} (hx : x < I.card) (hy : y < O.card) :
    density (countClass b I O (j - 1) x (y + 1)) (fun X => X ∉ D) ≤
      density (countClass b I O j (x + 1) y) (fun X => X ∉ D) := by
  classical
  have hall := swap_count hI hO (fun _ => True) (fun _ => True) (fun _ _ _ _ _ _ _ => trivial) j x y
  have hacc := swap_count hI hO (fun X => X ∈ D) (fun X => X ∈ D)
    (fun X u v h₁ h₂ h₃ h₄ => hD X u v h₁ h₂ h₃ h₄) j x y
  -- the reverse count of all pairs
  have hrev : (countClass b I O (j - 1) x (y + 1)).card * ((y + 1) * (I.card - x)) ≤
      (countClass b I O j (x + 1) y).card * ((x + 1) * (O.card - y)) := by
    have e₁ : (countClass b I O (j - 1) x (y + 1)).card * ((y + 1) * (I.card - x)) =
      ((countClass b I O (j - 1) x (y + 1)).sigma fun Y => (I \ Y) ×ˢ (Y ∩ O)).card := by
      rw [card_sigma, sum_congr rfl (g := fun _ => (y + 1) * (I.card - x)), sum_const, smul_eq_mul]
      intro Y hY
      obtain ⟨_, _, h₃, h₄⟩ := mem_countClass.mp hY
      rw [card_product, h₄, card_sdiff, h₃, mul_comm]
    have e₂ : (countClass b I O j (x + 1) y).card * ((x + 1) * (O.card - y)) =
      ((countClass b I O j (x + 1) y).sigma fun X => (X ∩ I) ×ˢ (O \ X)).card := by
      rw [card_sigma, sum_congr rfl (g := fun _ => (x + 1) * (O.card - y)), sum_const, smul_eq_mul]
      intro X hX
      obtain ⟨_, _, h₃, h₄⟩ := mem_countClass.mp hX
      rw [card_product, h₃, card_sdiff, h₄]
    rw [e₁, e₂]
    refine card_le_card_of_injOn (fun p => ⟨insert p.2.1 (p.1.erase p.2.2), p.2⟩) ?_ ?_
    · rintro ⟨Y, u, v⟩ hp
      obtain ⟨hY, hp⟩ := mem_sigma.mp hp
      obtain ⟨hu, hv⟩ := mem_product.mp hp
      obtain ⟨hu₁, hu₂⟩ := mem_sdiff.mp hu
      obtain ⟨hv₁, hv₂⟩ := mem_inter.mp hv
      have huM := hI hu₁
      have hvM : v ∉ initialSegment a.n b.m := mem_compl.mp (hO hv₂)
      have huO : u ∉ O := fun h => mem_compl.mp (hO h) huM
      have hvI : v ∉ I := fun h => hvM (hI h)
      have huv : u ≠ v := fun h => hvM (h ▸ huM)
      obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_countClass.mp hY
      dsimp only at h₁ h₂ h₃ h₄
      have hc : (insert u (Y.erase v)).card = Y.card := card_rightShift hv₁ hu₂
      have sw (J : Row a.n) : (((insert u (Y.erase v)) ∩ J).card : ℤ) =
          (Y ∩ J).card - (if v ∈ J then 1 else 0) + (if u ∈ J then 1 else 0) :=
        card_swap_inter (J := J) hv₁ hu₂
      dsimp only
      refine mem_sigma.mpr ⟨mem_countClass.mpr ⟨hc.trans h₁, ?_, ?_, ?_⟩, mem_product.mpr
        ⟨mem_inter.mpr ⟨mem_insert_self _ _, hu₁⟩, mem_sdiff.mpr ⟨hv₂, ?_⟩⟩⟩ <;> dsimp only
      · have h := sw (initialSegment a.n b.m)
        rw [if_neg hvM, if_pos huM] at h
        change ((Y ∩ initialSegment a.n b.m).card : ℤ) - b.K = j - 1 at h₂
        change ((insert u (Y.erase v) ∩ initialSegment a.n b.m).card : ℤ) - b.K = j
        omega
      · have h := sw I
        rw [if_neg hvI, if_pos hu₁] at h
        omega
      · have h := sw O
        rw [if_pos hv₂, if_neg huO] at h
        omega
      · simp [huv.symm]
    · rintro ⟨X, u, v⟩ hp ⟨X', u', v'⟩ hp' he
      obtain ⟨_, hp⟩ := mem_sigma.mp hp
      obtain ⟨hu, hv⟩ := mem_product.mp hp
      obtain ⟨_, hp'⟩ := mem_sigma.mp hp'
      obtain ⟨hu', hv'⟩ := mem_product.mp hp'
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at he
      obtain ⟨he, rfl, rfl⟩ := he
      have : X = X' := (swap_back (X := X) (mem_inter.mp hv).1 (mem_sdiff.mp hu).2).symm.trans
        ((congrArg (fun Z => insert v (Z.erase u)) he).trans
          (swap_back (X := X') (mem_inter.mp hv').1 (mem_sdiff.mp hu').2))
      rw [this]
  simp only [filter_true] at hall
  have heq := le_antisymm hall hrev
  let X := countClass b I O j (x + 1) y
  let Y := countClass b I O (j - 1) x (y + 1)
  let p := (x + 1) * (O.card - y)
  let q := (y + 1) * (I.card - x)
  have hp : 0 < p := Nat.mul_pos (Nat.succ_pos _) (Nat.sub_pos_of_lt hy)
  have hq : 0 < q := Nat.mul_pos (Nat.succ_pos _) (Nat.sub_pos_of_lt hx)
  change X.card * p = Y.card * q at heq
  change (X.filter fun Z => Z ∈ D).card * p ≤ (Y.filter fun Z => Z ∈ D).card * q at hacc
  change density Y _ ≤ density X _
  have cX := card_filter_add_card_filter_not (s := X) (fun Z => Z ∈ D)
  have cY := card_filter_add_card_filter_not (s := Y) (fun Z => Z ∈ D)
  have hrej : (Y.filter fun Z => Z ∉ D).card * q ≤ (X.filter fun Z => Z ∉ D).card * p := by
    have e₁ : (X.filter fun Z => Z ∈ D).card * p + (X.filter fun Z => Z ∉ D).card * p =
      X.card * p := by rw [← add_mul, cX]
    have e₂ : (Y.filter fun Z => Z ∈ D).card * q + (Y.filter fun Z => Z ∉ D).card * q =
      Y.card * q := by rw [← add_mul, cY]
    omega
  unfold density
  rcases Nat.eq_zero_or_pos Y.card with h0 | h0
  · rw [h0, Nat.cast_zero, div_zero]; positivity
  · have hX0 : 0 < X.card := by
      by_contra h
      have : X.card = 0 := by omega
      rw [this, zero_mul] at heq
      exact absurd heq.symm (Nat.mul_pos h0 hq).ne'
    rw [div_le_div_iff₀ (by exact_mod_cast h0) (by exact_mod_cast hX0)]
    have hfin : (Y.filter fun Z => Z ∉ D).card * X.card * (p * q) ≤
        (X.filter fun Z => Z ∉ D).card * Y.card * (p * q) := by
      calc
        _ = ((Y.filter fun Z => Z ∉ D).card * q) * (X.card * p) := by ring
        _ ≤ ((X.filter fun Z => Z ∉ D).card * p) * (X.card * p) := Nat.mul_le_mul_right _ hrej
        _ = _ := by rw [heq]; ring
    exact_mod_cast Nat.le_of_mul_le_mul_right hfin (Nat.mul_pos hp hq)

/-- `k` swaps. -/
theorem swaps_density {b : Split a} {I O : Row a.n} {D : Family a.n} (hD : Shifted D)
    (hI : I ⊆ initialSegment a.n b.m) (hO : O ⊆ (initialSegment a.n b.m)ᶜ)
    (j : ℤ) (k : ℕ) {x y : ℕ} (hx : x + k ≤ I.card) (hy : y + k ≤ O.card) :
    density (countClass b I O (j - k) x (y + k)) (fun X => X ∉ D) ≤
      density (countClass b I O j (x + k) y) (fun X => X ∉ D) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have h₁ := swap_density (b := b) hD hI hO (j - k) (x := x) (y := y + k) (by omega) (by omega)
    have h₂ := ih (x := x + 1) (by omega) (by omega)
    have e₁ : j - ((k + 1 : ℕ) : ℤ) = j - k - 1 := by push_cast; ring
    have e₂ : x + (k + 1) = x + 1 + k := by ring
    rw [e₁, e₂, ← add_assoc y]
    exact h₁.trans h₂

end WindowShort
