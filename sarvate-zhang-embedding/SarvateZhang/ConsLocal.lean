module

public import SarvateZhang.HoleGDD

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace SarvateZhang

open scoped BigOperators

/-- A single old group: k on pairs touching it, and quota on pairs of new points. -/
def localMultiplicity {n s : ℕ} (k : ℕ) (quota : Fin s → Fin s → ℕ) :
    Fin n ⊕ Fin s → Fin n ⊕ Fin s → ℕ
  | .inr x, .inr y => quota x y
  | _, _ => k

def IsLocalFill {n s : ℕ} (k : ℕ) (quota : Fin s → Fin s → ℕ)
    (B : Blocks (Fin n ⊕ Fin s)) : Prop :=
  IsTripleSystem B ∧ ∀ x y, x ≠ y → pairMultiplicity B x y = localMultiplicity k quota x y

/-- Keep the local fill inside the hole and add k copies of the outside design. -/
theorem oneHoleTransfer {n n₀ t s k : ℕ} {quota : Fin s → Fin s → ℕ}
    {A : Blocks (Fin n₀ ⊕ Fin s)} (hA : IsLocalFill k quota A) (hn : t + n₀ = n)
    (hw : (n₀+s) % 6 = 1 ∨ (n₀+s) % 6 = 3)
    (hv : (t+(n₀+s)) % 6 = 1 ∨ (t+(n₀+s)) % 6 = 3) (ht : n₀+s+1 ≤ t) :
    ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill k quota B := by
  obtain ⟨D, hD⟩ := singletonHoleGDD_exists hw hv ht
  let e : (Fin t ⊕ (Fin n₀ ⊕ Fin s)) ≃ Fin n ⊕ Fin s :=
    (Equiv.sumAssoc (Fin t) (Fin n₀) (Fin s)).symm.trans
      (Equiv.sumCongr (finSumFinEquiv.trans (finCongr hn)) (Equiv.refl _))
  let f : (Fin t ⊕ Fin (n₀+s)) ≃ Fin t ⊕ (Fin n₀ ⊕ Fin s) :=
    Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm
  let A' : Blocks (Fin t ⊕ (Fin n₀ ⊕ Fin s)) := A.map (Finset.map Function.Embedding.inr)
  let D' := D.map (Finset.map f.toEmbedding)
  have hzero (a : Fin t) (y : Fin t ⊕ (Fin n₀ ⊕ Fin s)) :
      pairMultiplicity A' (.inl a) y = 0 :=
    pairMultiplicity_map_of_not_mem_range _ _ (by rintro ⟨z, hz⟩; cases hz) _
  have hd (x y : Fin t ⊕ (Fin n₀ ⊕ Fin s)) (hxy : x ≠ y) :
      pairMultiplicity D' x y = match x, y with
        | .inr _, .inr _ => 0
        | _, _ => 1 := by
    have hp := pairMultiplicity_map f.toEmbedding D (f.symm x) (f.symm y)
    simp only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] at hp
    dsimp only [D']
    rw [hp, hD.2 _ _ (fun h => hxy (f.symm.injective h))]
    cases x <;> cases y <;> rfl
  refine ⟨(A' + k • D').map (Finset.map e.toEmbedding), ?_, ?_⟩
  · exact (isTripleSystem_map _ _).2 (((isTripleSystem_map _ _).2 hA.1).add
      (((isTripleSystem_map _ _).2 hD.1).nsmul k))
  · intro x y hxy
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    have hne : x ≠ y := fun h => hxy (congrArg e h)
    rw [show e x = e.toEmbedding x from rfl, show e y = e.toEmbedding y from rfl,
      pairMultiplicity_map, pairMultiplicity_add, pairMultiplicity_nsmul, hd _ _ hne]
    cases x with
    | inl a => cases y <;> simp only [hzero, mul_one, zero_add] <;> rfl
    | inr a =>
      cases y with
      | inl b =>
        rw [pairMultiplicity_comm A', hzero, mul_one, zero_add]
        cases a <;> rfl
      | inr b =>
        change pairMultiplicity A' (Function.Embedding.inr a) (Function.Embedding.inr b) +
          k * 0 = _
        dsimp only [A']
        rw [pairMultiplicity_map, hA.2 _ _ (fun h => hne (congrArg Sum.inr h)),
          mul_zero, add_zero]
        cases a <;> cases b <;> rfl

/-- Pair filtering commutes with a finite sum of block multisets. -/
theorem pairMultiplicity_sum {I V : Type*} [DecidableEq V] (S : Finset I)
    (B : I → Blocks V) (x y : V) :
    pairMultiplicity (∑ i ∈ S, B i) x y = ∑ i ∈ S, pairMultiplicity (B i) x y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pairMultiplicity]
  | insert i S hi ih => simp [hi, ih]

theorem isTripleSystem_sum {I V : Type*} (S : Finset I) (B : I → Blocks V)
    (hB : ∀ i ∈ S, IsTripleSystem (B i)) : IsTripleSystem (∑ i ∈ S, B i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [IsTripleSystem]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hB i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hB j (Finset.mem_insert_of_mem hj))

/-- A finite set of triples in which exactly one triple contains the pair. -/
private theorem pair_eq_one {V : Type*} [DecidableEq V] (S : Finset (Finset V)) (x y : V)
    (b : Finset V) (hb : b ∈ S) (hx : x ∈ b) (hy : y ∈ b)
    (hu : ∀ c ∈ S, x ∈ c → y ∈ c → c = b) : pairMultiplicity S.val x y = 1 := by
  change (S.filter fun c => x ∈ c ∧ y ∈ c).card = 1
  rw [Finset.card_eq_one]
  exact ⟨b, Finset.ext fun c => by
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => hu c h.1 h.2.1 h.2.2, fun h => h ▸ ⟨hb, hx, hy⟩⟩⟩

/-- Every new vertex chooses its partner, a fixed-point-free involution. -/
private theorem matchingHub {s : ℕ} (p : Fin s → Fin s) (pp : Function.Involutive p)
    (hp : ∀ x, p x ≠ x) : ∃ A : Blocks (Fin 1 ⊕ Fin s),
    IsLocalFill 1 (fun x y => if p x = y then 1 else 0) A := by
  let hub : Fin 1 ⊕ Fin s := .inl 0
  let tri (x : Fin s) : Finset (Fin 1 ⊕ Fin s) := {hub, .inr x, .inr (p x)}
  let S := Finset.univ.image tri
  have htri (x : Fin s) : tri (p x) = tri x := by
    ext z
    simp [tri, pp x, or_left_comm, or_comm]
  have ht (x : Fin s) : tri x ∈ S := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
  have hm (x z : Fin s) : (Sum.inr x : Fin 1 ⊕ Fin s) ∈ tri z ↔ x = z ∨ x = p z := by
    simp [tri, hub]
  have huniq (x : Fin s) (c : Finset (Fin 1 ⊕ Fin s)) (hc : c ∈ S)
      (hx : Sum.inr x ∈ c) : c = tri x := by
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hc
    rcases (hm x z).mp hx with rfl | h
    · rfl
    · rw [h, htri]
  have hone (x : Fin s) : pairMultiplicity S.val hub (.inr x) = 1 :=
    pair_eq_one S hub (.inr x) (tri x) (ht x) (by simp [tri]) (by simp [hm])
      (fun c hc _ hx => huniq x c hc hx)
  refine ⟨S.val, isTripleSystem_iff_mem.mpr ?_, ?_⟩
  · intro b hb
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp (show b ∈ S from hb)
    simp [tri, hub, Finset.card_insert_of_notMem, hp z, Ne.symm (hp z)]
  · intro x y hxy
    cases x with
    | inl a =>
      have ha : a = 0 := Subsingleton.elim _ _
      subst a
      cases y with
      | inl b => exact (hxy (congrArg Sum.inl (Subsingleton.elim _ _))).elim
      | inr b => exact hone b
    | inr a =>
      cases y with
      | inl b =>
        have hb : b = 0 := Subsingleton.elim _ _
        subst b
        rw [pairMultiplicity_comm]
        exact hone a
      | inr b =>
        have hab : b ≠ a := fun h => hxy (congrArg Sum.inr h.symm)
        change pairMultiplicity S.val (.inr a) (.inr b) = if p a = b then 1 else 0
        by_cases h : p a = b
        · rw [if_pos h]
          exact pair_eq_one S _ _ (tri a) (ht a) (by simp [hm]) (by simp [hm, h])
            (fun c hc hx _ => huniq a c hc hx)
        · rw [if_neg h]
          apply Multiset.card_eq_zero.mpr
          apply Multiset.filter_eq_nil.mpr
          intro c hc hcxy
          have he := huniq a c hc hcxy.1
          have hy := hcxy.2
          rw [he, hm] at hy
          exact hy.elim hab (fun h' => h h'.symm)

/-- All edges of the prescribed perfect matching go through one hub. -/
theorem oneMatching {n s : ℕ} (hn : n % 6 = 5) (hs : s % 6 = 2) (hns : s+3 ≤ n)
    (p : Fin s → Fin s) (pp : Function.Involutive p) (hp : ∀ x, p x ≠ x) :
    ∃ A : Blocks (Fin n ⊕ Fin s), IsLocalFill 1 (fun x y => if p x = y then 1 else 0) A := by
  obtain ⟨A, hA⟩ := matchingHub p pp hp
  exact oneHoleTransfer (t := n-1) hA (by omega) (by omega) (by omega) (by omega)

/-- At size two every perfect matching is the full new clique. The general
construction already applies since n is at least five. -/
theorem twoPointMatching {n : ℕ} (hn : n % 6 = 5) :
    ∃ A : Blocks (Fin n ⊕ Fin 2), IsLocalFill 1 (fun _ _ => 1) A := by
  let p : Fin 2 → Fin 2 := fun x => if x = 0 then 1 else 0
  have pp : ∀ x : Fin 2, p (p x) = x := by unfold p; decide +kernel
  have hp : ∀ x : Fin 2, p x ≠ x := by unfold p; decide +kernel
  have hpair : ∀ x y : Fin 2, x ≠ y → p x = y := by unfold p; decide +kernel
  obtain ⟨A, hA⟩ := oneMatching hn (s := 2) (by omega) (by omega) p pp hp
  refine ⟨A, hA.1, fun x y hxy => ?_⟩
  rw [hA.2 _ _ hxy]
  cases x with
  | inl a => cases y <;> rfl
  | inr a =>
    cases y with
    | inl b => rfl
    | inr b => exact if_pos (hpair a b (fun h => hxy (congrArg Sum.inr h)))

#print axioms oneHoleTransfer
#print axioms oneMatching
#print axioms twoPointMatching

end SarvateZhang
