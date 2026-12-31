module

public import AlonThree.Block

@[expose] public section

/-!
# Disjoint copies of a block

Multiply the silence penalty without reducing the deletion allowance.
The same witness works in all copies by projecting the extra deletions
to the base block before requesting the message.
-/

namespace AlonThree

variable {V : Type*} {u s L loss : ℕ}

/-- Disjoint union of a fixed number of copies of one graph. -/
def copyGraph (u : ℕ) (G : SimpleGraph V) : SimpleGraph (Fin u × V) where
  Adj x y := x.1 = y.1 ∧ G.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

variable {G : SimpleGraph V} [Fintype V]

noncomputable def copyPart (I : Finset (Fin u × V)) (i : Fin u) : Finset V := by
  classical
  exact Finset.univ.filter fun x => (i,x) ∈ I

@[simp] theorem mem_copyPart {I : Finset (Fin u × V)} {i : Fin u} {x : V} :
    x ∈ copyPart I i ↔ (i,x) ∈ I := by
  classical
  simp [copyPart]

theorem card_eq_sum_copyPart (I : Finset (Fin u × V)) :
    I.card = ∑ i, (copyPart I i).card := by
  rw [Finset.card_eq_sum_card_fiberwise
    (show (I : Set (Fin u × V)).MapsTo Prod.fst (Finset.univ : Finset (Fin u))
      from fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  symm
  apply Finset.card_bij (fun x _ => (i,x))
  · exact fun _ hx => Finset.mem_filter.mpr ⟨mem_copyPart.mp hx, rfl⟩
  · exact fun _ _ _ _ h => congrArg Prod.snd h
  · rintro ⟨j,x⟩ hx
    obtain ⟨hj, eq⟩ := Finset.mem_filter.mp hx
    change j = i at eq
    subst j
    exact ⟨x, mem_copyPart.mpr hj, rfl⟩

theorem copyPart_indep {I : Finset (Fin u × V)}
    (hi : (copyGraph u G).IsIndepSet I) (i : Fin u) : G.IsIndepSet (copyPart I i) := by
  intro x hx y hy hne e
  exact hi (mem_copyPart.mp hx) (mem_copyPart.mp hy)
    (fun eq => hne (congrArg Prod.snd eq)) ⟨rfl, e⟩

theorem copyPart_silent {I : Finset (Fin u × V)}
    {c : V → Fin 3} {a : V → Option (Fin 4)}
    (hs : Silent (fun p => c p.2) (fun p => a p.2) I) (i : Fin u) :
    Silent c a (copyPart I i) := by
  intro j rep
  obtain ⟨x, hx, y, hy, hne, mx, my⟩ := rep
  exact hs j ⟨(i,x), mem_copyPart.mp hx, (i,y), mem_copyPart.mp hy, hne, mx, my⟩

theorem copy_color_card (u : ℕ) (c : V → Fin 3) (j : Fin 3) :
    ((Finset.univ : Finset (Fin u × V)).filter fun p => c p.2 = j).card =
      u * (Finset.univ.filter fun x => c x = j).card := by
  have e : ((Finset.univ : Finset (Fin u × V)).filter fun p => c p.2 = j) =
      (Finset.univ : Finset (Fin u)) ×ˢ (Finset.univ.filter fun x => c x = j) := by
    ext p
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [e, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- Disjoint copies preserve the tolerance of a block, multiply its cap and
penalty by the number of copies, and declare every nonempty erasure bad. -/
def Block.copies (B : Block V G s L loss) (u : ℕ) (hu : 0 < u) :
    Block (Fin u × V) (copyGraph u G) (u * s) L (u * loss) where
  color p := B.color p.2
  proper _ _ h := B.proper h.2
  balanced c d := by rw [copy_color_card, copy_color_card, B.balanced c d]
  mark p := B.mark p.2
  bad E := E.Nonempty
  increasing _ _ h he := he.mono h
  good_empty := by simp
  positive := Nat.mul_pos hu B.positive
  cap I hi := by
    rw [card_eq_sum_copyPart]
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => B.cap _ (copyPart_indep hi i)))
  silent I hi hs := by
    rw [card_eq_sum_copyPart]
    have hh := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => B.silent _ (copyPart_indep hi i) (copyPart_silent hs i))
    simpa [Finset.sum_add_distrib] using hh
  select E he D hd j := by
    classical
    obtain ⟨J, hj, _, havoid, hm⟩ := B.select ∅ B.good_empty
      (D.image Prod.snd) (Finset.card_image_le.trans hd) j
    refine ⟨Finset.univ ×ˢ J, ⟨?_, ?_⟩, Finset.disjoint_left.mpr ?_,
      Finset.disjoint_left.mpr ?_, ?_⟩
    · intro x hx y hy _ e
      exact hj.isIndepSet (Finset.mem_product.mp hx).2 (Finset.mem_product.mp hy).2 e.2.ne e.2
    · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, hj.card_eq]
    · exact fun x _ hx => he ⟨x, hx⟩
    · exact fun x hx hxD => Finset.disjoint_left.mp havoid (Finset.mem_product.mp hx).2
        (Finset.mem_image.mpr ⟨x, hxD, rfl⟩)
    · exact fun x hx => hm _ (Finset.mem_product.mp hx).2

@[simp] theorem Block.copies_bad (B : Block V G s L loss) (hu : 0 < u)
    (E : Finset (Fin u × V)) : (B.copies u hu).bad E ↔ E.Nonempty := Iff.rfl

end AlonThree
