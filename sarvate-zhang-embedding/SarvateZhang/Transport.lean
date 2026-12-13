module

public import SarvateZhang.Defs

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace SarvateZhang

variable {V W X : Type*}

theorem isTripleSystem_iff_mem {B : Blocks V} :
    IsTripleSystem B ↔ ∀ b ∈ B, b.card = 3 := by
  classical
  rw [IsTripleSystem, Multiset.filter_eq_nil]
  simp

@[simp] theorem pairMultiplicity_add [DecidableEq V] (A B : Blocks V) (x y : V) :
    pairMultiplicity (A + B) x y = pairMultiplicity A x y + pairMultiplicity B x y := by
  simp [pairMultiplicity]

@[simp] theorem pairMultiplicity_nsmul [DecidableEq V] (k : ℕ) (B : Blocks V) (x y : V) :
    pairMultiplicity (k • B) x y = k * pairMultiplicity B x y := by
  induction k with
  | zero => simp [pairMultiplicity]
  | succ k ih => rw [succ_nsmul, pairMultiplicity_add, ih, Nat.succ_mul]

theorem pairMultiplicity_sub [DecidableEq V] {A B : Blocks V} (h : A ≤ B) (x y : V) :
    pairMultiplicity (B - A) x y = pairMultiplicity B x y - pairMultiplicity A x y := by
  have he : B - A + A = B := tsub_add_cancel_of_le h
  have hc := congrArg (fun D => pairMultiplicity D x y) he
  rw [pairMultiplicity_add] at hc
  omega

theorem IsTripleSystem.add {A B : Blocks V} (hA : IsTripleSystem A) (hB : IsTripleSystem B) :
    IsTripleSystem (A + B) := by
  rw [IsTripleSystem] at *
  rw [Multiset.filter_add, hA, hB, zero_add]

theorem IsTripleSystem.of_le {A B : Blocks V} (hB : IsTripleSystem B) (h : A ≤ B) :
    IsTripleSystem A := by
  exact isTripleSystem_iff_mem.mpr fun b hb =>
    isTripleSystem_iff_mem.mp hB b (Multiset.mem_of_le h hb)

theorem IsTripleSystem.nsmul {B : Blocks V} (hB : IsTripleSystem B) (k : ℕ) :
    IsTripleSystem (k • B) := by
  induction k with
  | zero => simp [IsTripleSystem]
  | succ k ih => rw [succ_nsmul]; exact ih.add hB

@[simp] theorem isTripleSystem_map (f : V ↪ W) (B : Blocks V) :
    IsTripleSystem (B.map (Finset.map f)) ↔ IsTripleSystem B := by
  rw [isTripleSystem_iff_mem, isTripleSystem_iff_mem]
  constructor
  · intro h b hb
    simpa using h (b.map f) (Multiset.mem_map.mpr ⟨b, hb, rfl⟩)
  · intro h b hb
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
    simpa using h a ha

@[simp] theorem pairMultiplicity_map [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) (B : Blocks V) (x y : V) :
    pairMultiplicity (B.map (Finset.map f)) (f x) (f y) = pairMultiplicity B x y := by
  simp [pairMultiplicity, Multiset.filter_map]

theorem pairMultiplicity_comm [DecidableEq V] (B : Blocks V) (x y : V) :
    pairMultiplicity B x y = pairMultiplicity B y x := by
  simp only [pairMultiplicity, and_comm]

theorem pairMultiplicity_map_of_not_mem_range [DecidableEq W]
    (f : V ↪ W) (B : Blocks V) {x : W} (hx : x ∉ Set.range f) (y : W) :
    pairMultiplicity (B.map (Finset.map f)) x y = 0 := by
  rw [pairMultiplicity, Multiset.filter_map]
  have hz : (B.filter ((fun b : Finset W => x ∈ b ∧ y ∈ b) ∘ Finset.map f)) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro b _ hb
    obtain ⟨z, _, hz⟩ := Finset.mem_map.mp hb.1
    exact hx ⟨z, hz⟩
  rw [hz, Multiset.map_zero, Multiset.card_zero]

theorem mapBlocks_comp (f : V ↪ W) (g : W ↪ X) (B : Blocks V) :
    (B.map (Finset.map f)).map (Finset.map g) = B.map (Finset.map (f.trans g)) := by
  simp [Multiset.map_map, Finset.map_map]

abbrev OldNew (m n s : ℕ) := (Fin m × Fin n) ⊕ Fin s

/-- Relabel the target without moving the embedded old points. -/
theorem exists_equiv_extending {m n s : ℕ} (f : (Fin m × Fin n) ↪ Fin (m * n + s)) :
    ∃ e : OldNew m n s ≃ Fin (m * n + s), ∀ x, e (.inl x) = f x := by
  classical
  let r := Equiv.ofInjective f f.injective
  have hr : Fintype.card {y // y ∈ Set.range f} = m * n := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using (Fintype.card_congr r).symm
  have hc : Fintype.card ((Set.range f)ᶜ : Set _) = s := by
    change Fintype.card {y // y ∉ Set.range f} = s
    rw [Fintype.card_subtype_compl (· ∈ Set.range f)]
    rw [Fintype.card_fin, hr, Nat.add_sub_cancel_left]
  let t : Fin s ≃ ((Set.range f)ᶜ : Set _) :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using hc.symm)
  exact ⟨(Equiv.sumCongr r t).trans (Equiv.Set.sumCompl (Set.range f)), fun _ => rfl⟩

/-- Multiplicities needed at distinct pairs after the input has been removed. -/
def leaveMultiplicity {m n s : ℕ} (lam : ℕ) : OldNew m n s → OldNew m n s → ℕ
  | .inl x, .inl y => if x.1 = y.1 then lam else 0
  | .inl _, .inr _ | .inr _, .inl _ | .inr _, .inr _ => lam

def IsLeave {m n s : ℕ} (lam : ℕ) (D : Blocks (OldNew m n s)) : Prop :=
  IsTripleSystem D ∧ ∀ x y, x ≠ y → pairMultiplicity D x y = leaveMultiplicity lam x y

private theorem old_add_leaveMultiplicity {m n s lam : ℕ}
    {B : Blocks (Fin m × Fin n)} (hB : IsGDD m n lam B)
    {x y : OldNew m n s} (hxy : x ≠ y) :
    pairMultiplicity (B.map (Finset.map (Function.Embedding.inl))) x y +
      leaveMultiplicity lam x y = lam := by
  have hn (z : Fin s) : (Sum.inr z : OldNew m n s) ∉
      Set.range (Function.Embedding.inl : (Fin m × Fin n) ↪ OldNew m n s) := by
    rintro ⟨a, ha⟩
    cases ha
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      change pairMultiplicity (B.map (Finset.map Function.Embedding.inl))
        (Function.Embedding.inl x) (Function.Embedding.inl y) + _ = _
      rw [pairMultiplicity_map, hB.2 x y (fun h => hxy (congrArg Sum.inl h))]
      by_cases h : x.1 = y.1 <;> simp [leaveMultiplicity, h]
    | inr y =>
      rw [pairMultiplicity_comm _ (Sum.inl x : OldNew m n s),
        pairMultiplicity_map_of_not_mem_range _ _ (hn y)]
      simp [leaveMultiplicity]
  | inr x =>
    rw [pairMultiplicity_map_of_not_mem_range _ _ (hn x)]
    cases y <;> simp [leaveMultiplicity]

theorem exists_leave_of_embeds {m n s lam : ℕ} {B : Blocks (Fin m × Fin n)}
    {C : Blocks (Fin (m * n + s))} (hB : IsGDD m n lam B)
    (hC : IsBIBD (m * n + s) lam C) (hBC : Embeds B C) :
    ∃ D : Blocks (OldNew m n s), IsLeave lam D := by
  classical
  obtain ⟨f, h⟩ := hBC
  obtain ⟨e, he⟩ := exists_equiv_extending f
  let A := B.map (Finset.map (Function.Embedding.inl : (Fin m × Fin n) ↪ OldNew m n s))
  let T := C.map (Finset.map e.symm.toEmbedding)
  have hf : f.trans e.symm.toEmbedding = (Function.Embedding.inl : _ ↪ OldNew m n s) := by
    apply Function.Embedding.ext
    intro x
    change e.symm (f x) = Sum.inl x
    rw [← he, e.symm_apply_apply]
  have hAT : A ≤ T := by
    have hm := Multiset.map_le_map (f := Finset.map e.symm.toEmbedding) h
    rwa [mapBlocks_comp, hf] at hm
  refine ⟨T - A, (isTripleSystem_map _ _ |>.2 hC.1).of_le tsub_le_self, ?_⟩
  intro x y hxy
  have ht : pairMultiplicity T x y = lam := by
    have hp := pairMultiplicity_map e.symm.toEmbedding C (e x) (e y)
    simpa [T] using hp.trans (hC.2 (e x) (e y) (fun h => hxy (e.injective h)))
  have ha := old_add_leaveMultiplicity (s := s) hB hxy
  rw [pairMultiplicity_sub hAT, ht]
  change pairMultiplicity A x y + _ = _ at ha
  omega

theorem works_of_leave {m n s lam : ℕ} {D : Blocks (OldNew m n s)}
    (hD : IsLeave lam D) : Works m n lam s := by
  intro B hB
  let e : OldNew m n s ≃ Fin (m * n + s) :=
    Fintype.equivOfCardEq (by simp)
  let i : (Fin m × Fin n) ↪ OldNew m n s := Function.Embedding.inl
  let A := B.map (Finset.map i)
  refine ⟨(A + D).map (Finset.map e.toEmbedding), ⟨?_, ?_⟩, i.trans e.toEmbedding, ?_⟩
  · exact (isTripleSystem_map _ _).2 (((isTripleSystem_map _ _).2 hB.1).add hD.1)
  · intro x y hxy
    have hp := pairMultiplicity_map e.toEmbedding (A + D) (e.symm x) (e.symm y)
    rw [pairMultiplicity_add, hD.2 _ _ (fun h => hxy (e.symm.injective h))] at hp
    simpa using hp.trans (old_add_leaveMultiplicity hB (fun h => hxy (e.symm.injective h)))
  · rw [← mapBlocks_comp]
    exact Multiset.map_le_map (le_self_add : A ≤ A + D)

theorem works_iff_exists_leave {m n s lam : ℕ}
    (hinput : ∃ B, IsGDD m n lam B) : Works m n lam s ↔ ∃ D : Blocks (OldNew m n s), IsLeave lam D := by
  constructor
  · intro hw
    obtain ⟨B, hB⟩ := hinput
    obtain ⟨C, hC, hBC⟩ := hw B hB
    exact exists_leave_of_embeds hB hC hBC
  · rintro ⟨D, hD⟩
    exact works_of_leave hD

#print axioms pairMultiplicity_map
#print axioms pairMultiplicity_map_of_not_mem_range
#print axioms pairMultiplicity_nsmul
#print axioms pairMultiplicity_sub
#print axioms exists_equiv_extending
#print axioms works_iff_exists_leave

end SarvateZhang
