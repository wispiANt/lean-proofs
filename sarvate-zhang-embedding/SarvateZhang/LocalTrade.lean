module

public import SarvateZhang.ConsLocal
public import SarvateZhang.Trade

@[expose] public section

namespace SarvateZhang

/-- Apply the triangle trade to a local fill, reducing the quota by one on
the three edges of the indicated new-point triangle. -/
theorem IsLocalFill.removeNewTriangle {n s k : ℕ} {quota : Fin s → Fin s → ℕ}
    {D : Blocks (Fin n ⊕ Fin s)} (hD : IsLocalFill k quota D)
    (a b c : Fin n) (x y z : Fin s)
    (hDistinct : ([Sum.inl a, Sum.inl b, Sum.inl c, Sum.inr x, Sum.inr y, Sum.inr z] :
      List (Fin n ⊕ Fin s)).Nodup)
    (hOld : tradeOld (.inl a) (.inl b) (.inl c) (.inr x) (.inr y) (.inr z) ≤ D) :
    IsLocalFill k (fun p q => quota p q - tradeFreed x y z p q)
      (D - tradeOld (.inl a) (.inl b) (.inl c) (.inr x) (.inr y) (.inr z) +
        tradeNew (.inl a) (.inl b) (.inl c) (.inr x) (.inr y) (.inr z)) := by
  refine ⟨hD.1.applyTrade hDistinct, fun p q hpq => ?_⟩
  have hcount := pairMultiplicity_applyTrade hDistinct hOld hpq
  rw [hD.2 p q hpq] at hcount
  have he := Nat.eq_sub_of_add_eq hcount
  cases p <;> cases q <;> simpa [localMultiplicity, tradeFreed] using he

/-- A new pair in a matching fill lies in a block with an old hub. A third
new vertex would force a second partner for the first endpoint. -/
theorem IsLocalFill.matchingAnchor {n s k : ℕ} {p : Fin s → Fin s}
    {D : Blocks (Fin n ⊕ Fin s)} (hD : IsLocalFill k (fun x y => if p x = y then 1 else 0) D)
    {x y : Fin s} (hne : x ≠ y) (hmatch : p x = y) :
    ∃ a : Fin n, ({.inl a, .inr x, .inr y} : Finset (Fin n ⊕ Fin s)) ∈ D := by
  let X : Fin n ⊕ Fin s := .inr x
  let Y : Fin n ⊕ Fin s := .inr y
  have hXY : X ≠ Y := fun h => hne (Sum.inr.inj h)
  have hp : 0 < pairMultiplicity D X Y := by
    rw [hD.2 X Y hXY]
    simp [X, Y, localMultiplicity, hmatch]
  obtain ⟨t, ht⟩ := Multiset.card_pos_iff_exists_mem.mp hp
  obtain ⟨htD, hx, hy⟩ := Multiset.mem_filter.mp ht
  let pair : Finset (Fin n ⊕ Fin s) := {X, Y}
  have hsub : pair ⊆ t := by
    intro v hv
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hx
    · exact hy
  have hcard := isTripleSystem_iff_mem.mp hD.1 t htD
  have hr : (t \ pair).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hcard]
    simp [pair, hXY]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hr
  have hmem : z ∈ t \ pair := by rw [hz]; simp
  obtain ⟨hzt, hzpair⟩ := Finset.mem_sdiff.mp hmem
  have htform : ({z, X, Y} : Finset (Fin n ⊕ Fin s)) = t := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact hzt
      · exact hx
      · exact hy
    · rw [hcard, Finset.card_insert_of_notMem hzpair, Finset.card_pair hXY]
  rcases z with a | z
  · exact ⟨a, htform.symm ▸ htD⟩
  · have hxz : x ≠ z := by
      intro he
      apply hzpair
      simp [pair, X, he]
    have hyz : y ≠ z := by
      intro he
      apply hzpair
      simp [pair, Y, he]
    have hc : pairMultiplicity D X (.inr z) = 0 := by
      rw [hD.2 _ _ (fun he => hxz (Sum.inr.inj he))]
      simp [localMultiplicity, hmatch, hyz]
    have hpos : 0 < pairMultiplicity D X (.inr z) :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨t, Multiset.mem_filter.mpr ⟨htD, hx, hzt⟩⟩
    exact (not_lt_of_ge hc.le hpos).elim

/-- Two extra copies of one unordered pair. -/
def doubleEdgeQuota {s : ℕ} (a b x y : Fin s) : ℕ :=
  if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then 2 else 0

theorem IsLocalFill.relabelBoth {n s k : ℕ} {quota quota' : Fin s → Fin s → ℕ}
    {D : Blocks (Fin n ⊕ Fin s)} (hD : IsLocalFill k quota D)
    (e : Equiv.Perm (Fin n)) (f : Equiv.Perm (Fin s))
    (hq : ∀ x y, quota' (f x) (f y) = quota x y) :
    IsLocalFill k quota' (D.map (Finset.map (Equiv.sumCongr e f).toEmbedding)) := by
  let E := Equiv.sumCongr e f
  refine ⟨(isTripleSystem_map E.toEmbedding D).mpr hD.1, fun x y hxy => ?_⟩
  obtain ⟨x, rfl⟩ := E.surjective x
  obtain ⟨y, rfl⟩ := E.surjective y
  change pairMultiplicity (D.map (Finset.map E.toEmbedding)) (E.toEmbedding x) (E.toEmbedding y) =
    localMultiplicity k quota' (E x) (E y)
  rw [pairMultiplicity_map, hD.2 _ _ (fun h => hxy (congrArg E h))]
  cases x <;> cases y <;> simp [E, localMultiplicity, hq]

#print axioms IsLocalFill.removeNewTriangle
#print axioms IsLocalFill.matchingAnchor

end SarvateZhang
