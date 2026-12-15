module

public import Brualdi.Packing

@[expose] public section

namespace BipartiteFeedback

open Finset

variable {r c : ℕ} {R : Type}

/-- A nonempty closed walk in a subrelation supplies one simple cycle
entirely within that subrelation. Repeated vertices are allowed in the walk. -/
private theorem cycle_in_subrelation (P N : Fin c → Finset (Fin r))
    (H : (Fin r ⊕ Fin c) → (Fin r ⊕ Fin c) → Prop)
    (hsub : ∀ u v, H u v → Arc P N u v)
    (m : ℕ) (w : ℕ → (Fin r ⊕ Fin c)) (hm : 0 < m) (hw : w m = w 0)
    (ha : ∀ t < m, H (w t) (w (t+1))) :
    ∃ S ∈ cycleFamily P N, S.Nonempty ∧ ∀ e ∈ S, H e.1 e.2 := by
  classical
  have hloop (u) : ¬ H u u := by
    intro h
    have h' := hsub u u h
    cases u <;> exact h'
  by_contra h
  have hcost := closed_walk_bound (L := fun _ _ => (0 : ℝ))
    hloop (fun _ _ _ => le_rfl) (by
      intro n v hn hv hi hv'
      apply False.elim
      apply h
      refine ⟨(range n).image (fun j => (v j, v (j+1))), ?_, ?_, ?_⟩
      · exact mem_filter.mpr ⟨mem_univ _, n, v, hn, hv, hi,
          fun t ht => hsub _ _ (hv' t ht), rfl⟩
      · exact ⟨_, mem_image_of_mem _ (mem_range.mpr (by omega : 0 < n))⟩
      · intro e he
        obtain ⟨j, hj, rfl⟩ := mem_image.mp he
        exact hv' j (mem_range.mp hj)) m w hm hw ha
  norm_num at hcost

/-- The directed arcs used by one request after assigning its pairs to columns. -/
private def passageArc (pairs : Finset (Fin r × Fin r)) (col : Fin r × Fin r → Fin c) :
    (Fin r ⊕ Fin c) → (Fin r ⊕ Fin c) → Prop
  | .inl u, .inr x => ∃ a ∈ pairs, u = a.1 ∧ x = col a
  | .inr x, .inl v => ∃ a ∈ pairs, v = a.2 ∧ x = col a
  | _, _ => False

private theorem cycle_of_request (P N : Fin c → Finset (Fin r))
    (pairs : Finset (Fin r × Fin r)) (col : Fin r × Fin r → Fin c)
    (hwalk : ∃ (k : ℕ) (a : ℕ → Fin r), 0 < k ∧ a k = a 0 ∧
      ∀ t < k, (a t, a (t+1)) ∈ pairs)
    (harc : ∀ a ∈ pairs, a.1 ∈ P (col a) ∧ a.2 ∈ N (col a)) :
    ∃ S ∈ cycleFamily P N, S.Nonempty ∧ ∀ e ∈ S, passageArc pairs col e.1 e.2 := by
  have hsub (u v) : passageArc pairs col u v → Arc P N u v := by
    cases u <;> cases v
    · exact id
    · rintro ⟨a, ha, rfl, rfl⟩
      exact (harc a ha).1
    · rintro ⟨a, ha, rfl, rfl⟩
      exact (harc a ha).2
    · exact id
  obtain ⟨k, a, hk, hclose, hstep⟩ := hwalk
  let w : ℕ → (Fin r ⊕ Fin c) := fun t =>
    if t % 2 = 0 then .inl (a (t/2)) else .inr (col (a (t/2), a (t/2+1)))
  have even (t : ℕ) : w (2*t) = .inl (a t) := by simp [w]
  have odd (t : ℕ) : w (2*t+1) = .inr (col (a t, a (t+1))) := by
    simp [w, show (2*t+1) / 2 = t by omega]
  apply cycle_in_subrelation P N _ hsub (2*k) w (by omega)
  · rw [even, hclose]
    rfl
  · intro s hs
    let t := s / 2
    have ht : t < k := by unfold t; omega
    have hcases : s = 2*t ∨ s = 2*t+1 := by unfold t; omega
    rcases hcases with he | ho
    · rw [he, even, odd]
      exact ⟨_, hstep t ht, rfl, rfl⟩
    · rw [ho, odd, show 2*t+1+1 = 2*(t+1) by omega, even]
      exact ⟨_, hstep t ht, rfl, rfl⟩

/-- Choose one simple cycle from each lifted request. A column may recur
within a lifted walk. Only arcs shared by distinct requests are excluded. -/
theorem lift_requests (P N : Fin c → Finset (Fin r))
    (req : R → Finset (Fin r × Fin r)) (T : Finset R)
    (f : R → (Fin r × Fin r) → Fin c)
    (hwalk : ∀ i, ∃ (k : ℕ) (a : ℕ → Fin r), 0 < k ∧ a k = a 0 ∧
      ∀ t < k, (a t,a (t+1)) ∈ req i)
    (harc : ∀ i ∈ T, ∀ a ∈ req i, a.1 ∈ P (f i a) ∧ a.2 ∈ N (f i a))
    (huniq : ∀ i ∈ T, ∀ j ∈ T, ∀ a ∈ req i, ∀ b ∈ req j,
      f i a = f j b → (a.1 = b.1 ∨ a.2 = b.2) → i = j) :
    ∃ Z : Finset (Finset ((Fin r ⊕ Fin c) × (Fin r ⊕ Fin c))),
      Z ⊆ cycleFamily P N ∧ (Z : Set (Finset ((Fin r ⊕ Fin c) × (Fin r ⊕ Fin c)))).Pairwise Disjoint ∧
      T.card ≤ Z.card := by
  classical
  have h (i : ↥T) := cycle_of_request P N (req i) (f i) (hwalk i) (harc i i.property)
  choose S hS hne hs using h
  have unique (i j : ↥T) (e) (hi : e ∈ S i) (hj : e ∈ S j) : i = j := by
    have h1 := hs i e hi
    have h2 := hs j e hj
    apply Subtype.ext
    rcases e with ⟨u | x, v | y⟩
    · exact False.elim h1
    · obtain ⟨a, ha, hu, hy⟩ := h1
      obtain ⟨b, hb, hu', hy'⟩ := h2
      exact huniq i i.property j j.property a ha b hb (hy.symm.trans hy') (Or.inl (hu.symm.trans hu'))
    · obtain ⟨a, ha, hv, hx⟩ := h1
      obtain ⟨b, hb, hv', hx'⟩ := h2
      exact huniq i i.property j j.property a ha b hb (hx.symm.trans hx') (Or.inr (hv.symm.trans hv'))
    · exact False.elim h1
  have hinj : Function.Injective S := by
    intro i j hij
    obtain ⟨e,he⟩ := hne i
    exact unique i j e he (hij ▸ he)
  refine ⟨univ.image S, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨i, _, rfl⟩ := mem_image.mp hC
    exact hS i
  · intro C hC D hD hne'
    obtain ⟨i, _, rfl⟩ := mem_image.mp hC
    obtain ⟨j, _, rfl⟩ := mem_image.mp hD
    exact disjoint_left.mpr fun e hi hj => hne' (congrArg S (unique i j e hi hj))
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe]

end BipartiteFeedback
