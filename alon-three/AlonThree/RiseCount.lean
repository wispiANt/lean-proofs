module

public import AlonThree.Block
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! # Counting the sites of a raised block

A silent choice stays silent on every nonsender block. Count the loss
there before deducting the entire cost of the omitted units.
-/

namespace AlonThree.Rise

variable {C V : Type} [DecidableEq C] [DecidableEq V] [Fintype V]
    {D s L loss : ℕ} {G : SimpleGraph V}

def part (I : Finset (C × Fin D × V)) (c : C) (d : Fin D) : Finset V :=
  Finset.univ.filter fun v => (c,d,v) ∈ I

@[simp] theorem mem_part {I : Finset (C × Fin D × V)} {c : C} {d : Fin D} {v : V} :
    v ∈ part I c d ↔ (c,d,v) ∈ I := by simp [part]

variable [Fintype C]

theorem card_eq_sum_part (I : Finset (C × Fin D × V)) :
    I.card = ∑ c, ∑ d, (part I c d).card := by
  let π : C × Fin D × V → C × Fin D := fun x => (x.1, x.2.1)
  rw [Finset.card_eq_sum_card_fiberwise
    (show (I : Set (C × Fin D × V)).MapsTo π (Finset.univ : Finset (C × Fin D))
      from fun _ _ => Finset.mem_univ _), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  symm
  apply Finset.card_bij (fun v _ => (c,d,v))
  · exact fun _ hv => Finset.mem_filter.mpr ⟨mem_part.mp hv, rfl⟩
  · exact fun _ _ _ _ h => congrArg (fun x => x.2.2) h
  · rintro ⟨i,j,v⟩ hx
    obtain ⟨hv, eq⟩ := Finset.mem_filter.mp hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (i,j) = (c,d) from eq)
    exact ⟨v, mem_part.mpr hv, rfl⟩

theorem balanced (B : Block V G s L loss) (c d : Fin 3) :
    ((Finset.univ : Finset (C × Fin D × V)).filter fun x => B.color x.2.2 = c).card =
    ((Finset.univ : Finset (C × Fin D × V)).filter fun x => B.color x.2.2 = d).card := by
  rw [card_eq_sum_part, card_eq_sum_part]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simpa [part] using B.balanced c d

theorem card_of_parts (I : Finset (C × Fin D × V)) (kept : Finset C)
    (h : ∀ c d, (part I c d).card = if c ∈ kept then s else 0) :
    I.card = kept.card * (D * s) := by
  rw [card_eq_sum_part]
  have eq (c : C) : (∑ d, (part I c d).card) = if c ∈ kept then D * s else 0 := by
    by_cases hc : c ∈ kept <;> simp [h, hc]
  simp_rw [eq]
  rw [← Finset.sum_filter]
  simp

theorem silent_bound (B : Block V G s L loss) (senders : Finset C)
    (I : Finset (C × Fin D × V)) {H loss' : ℕ}
    (hi : ∀ c d, G.IsIndepSet (part I c d))
    (hs : Silent (fun x => B.color x.2.2)
      (fun x => if x.1 ∈ senders then none else B.mark x.2.2) I)
    (h : loss' + H * D * s ≤ (Fintype.card C - senders.card) * D * loss) :
    I.card + loss' ≤ (Fintype.card C - H) * (D * s) := by
  have each (c : C) (d : Fin D) :
      (part I c d).card + (if c ∉ senders then loss else 0) ≤ s := by
    by_cases hc : c ∈ senders
    · simpa [hc] using B.cap _ (hi c d)
    rw [ite_eq_left hc]
    apply B.silent _ (hi c d)
    intro j rep
    obtain ⟨x, hx, y, hy, hne, mx, my⟩ := rep
    exact hs j ⟨(c,d,x), mem_part.mp hx, (c,d,y), mem_part.mp hy, hne,
      by simp [hc, mx], by simp [hc, my]⟩
  have unitBound (c : C) : (∑ d, (part I c d).card) +
      (if c ∉ senders then D * loss else 0) ≤ D * s := by
    have hu := Finset.sum_le_sum (s := Finset.univ) (fun d _ => each c d)
    by_cases hc : c ∈ senders <;> simpa [Finset.sum_add_distrib, hc] using hu
  have total := Finset.sum_le_sum (s := Finset.univ) (fun c _ => unitBound c)
  have eq : (Finset.univ.filter fun c => c ∉ senders) = Finset.univ \ senders := by
    ext c
    simp
  rw [Finset.sum_add_distrib, ← card_eq_sum_part, ← Finset.sum_filter, eq,
    Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, smul_eq_mul, Finset.sum_const, Finset.card_univ, smul_eq_mul] at total
  rw [Nat.sub_mul]
  rw [Nat.mul_assoc, Nat.mul_assoc] at h
  omega

end AlonThree.Rise
