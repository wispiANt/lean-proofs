module

public import FranklWangUniform.Tail

@[expose] public section

namespace FranklWangUniform

open Finset

noncomputable section

variable {p : EndpointParameters} (T : TailData p)

abbrev Atom (p : EndpointParameters) := Finset (Fin p.n) × Finset (Fin p.n)

/-- An ordered complementary partition attached to a forbidden base-rank set.
An atom stores the forbidden set and the first part of the partition. -/
def baseAtoms : Finset (Atom p) :=
  ((T.forbidden (p.l + 1)).product (T.tail.powersetCard (p.d - 1))).filter
    fun z => Disjoint z.1 z.2

private def otherPart (z : Atom p) : Finset (Fin p.n) :=
  (T.tail \ z.1) \ z.2

def baseFirst : Finset (Atom p) := (baseAtoms T).filter fun z => z.2 ∈ T.single

private def baseSecond : Finset (Atom p) := (baseAtoms T).filter fun z => otherPart T z ∈ T.single

def baseCliques : Finset (Atom p) :=
  ((T.tail.powersetCard (p.l + 1)).product T.single).filter
    fun z => z.1 ∈ cliqueLayer (T.tail \ z.2) p.l (T.legalComplements (T.tail \ z.2))

private theorem atom_components {z : Atom p} (hz : z ∈ baseAtoms T) :
    z.1 ∈ T.forbidden (p.l + 1) ∧ z.2 ⊆ T.tail \ z.1 ∧ z.2.card = p.d - 1 := by
  obtain ⟨h, hd⟩ := mem_filter.mp hz
  obtain ⟨hR, hx⟩ := mem_product.mp h
  obtain ⟨hxt, hxc⟩ := mem_powersetCard.mp hx
  exact ⟨hR, fun v hv => mem_sdiff.mpr ⟨hxt hv, fun hb => disjoint_left.mp hd hb hv⟩, hxc⟩

private theorem swap_atom_mem {z : Atom p} (hz : z ∈ baseAtoms T) :
    (z.1, otherPart T z) ∈ baseAtoms T := by
  obtain ⟨hR, hx, hxc⟩ := atom_components T hz
  have hRt := mem_powersetCard.mp (mem_sdiff.mp hR).1
  have hs : (otherPart T z).card = p.d - 1 := by
    rw [otherPart, card_sdiff_of_subset hx, card_sdiff_of_subset hRt.1, T.tail_card, hRt.2, hxc]
    change p.d + p.l + p.d + 1 - 2 - (p.l + 1) - (p.d - 1) = p.d - 1
    have := p.two_le_d
    omega
  refine mem_filter.mpr ⟨mem_product.mpr
    ⟨hR, mem_powersetCard.mpr ⟨sdiff_subset.trans sdiff_subset, hs⟩⟩, ?_⟩
  exact disjoint_left.mpr fun v hv hv' => (mem_sdiff.mp (mem_sdiff.mp hv').1).2 hv

private theorem swap_atom_twice {z : Atom p} (hz : z ∈ baseAtoms T) :
    otherPart T (z.1, otherPart T z) = z.2 := by
  have hx := (atom_components T hz).2.1
  ext v
  simp only [otherPart, mem_sdiff]
  have h := fun (h : v ∈ z.2) => mem_sdiff.mp (hx h)
  tauto

private theorem same_card_first_second : (baseFirst T).card = (baseSecond T).card := by
  apply card_bij' (fun z _ => (z.1, otherPart T z)) (fun z _ => (z.1, otherPart T z))
  · intro z hz
    obtain ⟨hz, hx⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨swap_atom_mem T hz, by rwa [swap_atom_twice T hz]⟩
  · intro z hz
    obtain ⟨hz, hx⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨swap_atom_mem T hz, hx⟩
  all_goals
    intro z hz
    obtain ⟨hz, _⟩ := mem_filter.mp hz
    rw [swap_atom_twice T hz]

private theorem overlap_is_clique :
    baseFirst T ∩ baseSecond T ⊆ baseCliques T := by
  intro z hz
  obtain ⟨h1, h2⟩ := mem_inter.mp hz
  obtain ⟨hz, hx⟩ := mem_filter.mp h1
  have hs := (mem_filter.mp h2).2
  obtain ⟨hR, hxt, _⟩ := atom_components T hz
  have hRt := mem_powersetCard.mp (mem_sdiff.mp hR).1
  have hRQ : z.1 ⊆ T.tail \ z.2 := by
    intro v hv
    exact mem_sdiff.mpr ⟨hRt.1 hv, fun hx => (mem_sdiff.mp (hxt hx)).2 hv⟩
  refine mem_filter.mpr ⟨mem_product.mpr ⟨(mem_sdiff.mp hR).1, hx⟩, ?_⟩
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hRQ, hRt.2⟩, ?_⟩
  intro v hv
  refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hRQ), ?_⟩
  have hvS : v ∈ T.tail \ otherPart T z := by
    exact mem_sdiff.mpr ⟨hRt.1 hv, fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 hv⟩
  have hlegal := T.single_extension_legal hs hvS
  convert hlegal using 1
  ext i
  have hsub : i ∈ z.1 → i ∈ T.tail \ z.2 := fun h => hRQ h
  have hvt := hRQ hv
  simp only [otherPart, mem_sdiff, mem_erase, mem_insert] at *
  by_cases he : i = v
  · subst i; simp [hvt]
  · tauto

/-- The exact base overlap count and its partition equality condition, in finite
counts before dividing by the size of the space of atoms. -/
theorem base_overlap_count :
    2 * (baseFirst T).card ≤ (baseAtoms T).card + (baseCliques T).card ∧
    (2 * (baseFirst T).card = (baseAtoms T).card + (baseCliques T).card → T.BasePartition) := by
  have hu : baseFirst T ∪ baseSecond T ⊆ baseAtoms T :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have huc := card_le_card hu
  have hic := card_le_card (overlap_is_clique T)
  have hc := card_union_add_card_inter (baseFirst T) (baseSecond T)
  rw [← same_card_first_second T] at hc
  refine ⟨by omega, fun heq => ?_⟩
  have hfull := eq_of_subset_of_card_le hu (by omega)
  intro R hR x S hxc hsc hd hp
  have hxt : x ⊆ T.tail \ R := hp ▸ subset_union_left
  have hdis : Disjoint R x := disjoint_left.mpr fun v hv hvx => (mem_sdiff.mp (hxt hvx)).2 hv
  have ha : (R, x) ∈ baseAtoms T := mem_filter.mpr
    ⟨mem_product.mpr ⟨hR, mem_powersetCard.mpr ⟨hxt.trans sdiff_subset, hxc⟩⟩, hdis⟩
  have hs : otherPart T (R, x) = S := by
    dsimp [otherPart]
    rw [← hp, union_sdiff_cancel_left hd]
  have h := mem_union.mp (hfull ▸ ha : (R, x) ∈ baseFirst T ∪ baseSecond T)
  rcases h with h | h
  · exact Or.inl (mem_filter.mp h).2
  · exact Or.inr (hs ▸ (mem_filter.mp h).2)

private theorem card_fiber_first (R : Finset (Fin p.n)) (hR : R ∈ T.forbidden (p.l + 1)) :
    ((baseAtoms T).filter (fun z => z.1 = R)).card =
      ((T.tail \ R).powersetCard (p.d - 1)).card := by
  refine card_bij' (fun z _ => z.2) (fun x _ => (R, x)) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨h, he⟩ := mem_filter.mp hz
    obtain ⟨_, hx, hc⟩ := atom_components T h
    exact mem_powersetCard.mpr ⟨he ▸ hx, hc⟩
  · intro x hx
    obtain ⟨h, hcard⟩ := mem_powersetCard.mp hx
    have hd : Disjoint R x := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (h hj)).2 hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨hR, mem_powersetCard.mpr ⟨h.trans sdiff_subset, hcard⟩⟩, hd⟩, rfl⟩
  · intro z hz
    exact Prod.ext (mem_filter.mp hz).2.symm rfl
  · intro x _
    rfl

theorem base_atoms_card :
    (baseAtoms T).card = (T.forbidden (p.l + 1)).card * (2 * (p.d - 1)).choose (p.d - 1) := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst)
    (fun z hz => (atom_components T (show z ∈ baseAtoms T from hz)).1)]
  have hcard (R : Finset (Fin p.n)) (hR : R ∈ T.forbidden (p.l + 1)) :
      ((baseAtoms T).filter fun z => z.1 = R).card = (2 * (p.d - 1)).choose (p.d - 1) := by
    obtain ⟨hRt, hRc⟩ := mem_powersetCard.mp (mem_sdiff.mp hR).1
    rw [card_fiber_first T R hR, card_powersetCard, card_sdiff_of_subset hRt, T.tail_card, hRc]
    congr 1
    change p.d + p.l + p.d + 1 - 2 - (p.l + 1) = 2 * (p.d - 1)
    have := p.two_le_d
    omega
  rw [sum_congr rfl hcard, sum_const, smul_eq_mul]

def localForbidden (x : Finset (Fin p.n)) : Family p.n :=
  (T.tail \ x).powersetCard (p.l + 1) \ T.legal

def localCliques (x : Finset (Fin p.n)) : Family p.n :=
  cliqueLayer (T.tail \ x) p.l (T.legalComplements (T.tail \ x))

private theorem first_fiber_card (x : Finset (Fin p.n)) (hx : x ∈ T.single) :
    ((baseFirst T).filter fun z => z.2 = x).card = (localForbidden T x).card := by
  refine card_bij' (fun z _ => z.1) (fun R _ => (R, x)) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hz, he⟩ := mem_filter.mp hz
    obtain ⟨hz, _⟩ := mem_filter.mp hz
    obtain ⟨hR, hxR, _⟩ := atom_components T hz
    obtain ⟨hRd, hRi⟩ := mem_sdiff.mp hR
    obtain ⟨ht, hRc⟩ := mem_powersetCard.mp hRd
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨?_, hRc⟩, hRi⟩
    intro v hv
    exact mem_sdiff.mpr ⟨ht hv, fun hvx => (mem_sdiff.mp (hxR (he.symm ▸ hvx))).2 hv⟩
  · intro R hR
    obtain ⟨hm, hRi⟩ := mem_sdiff.mp hR
    obtain ⟨hRt, hRc⟩ := mem_powersetCard.mp hm
    have hbad : R ∈ T.forbidden (p.l + 1) :=
      mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hRt.trans sdiff_subset, hRc⟩, hRi⟩
    have hd : Disjoint R x := disjoint_left.mpr fun _ hv hx => (mem_sdiff.mp (hRt hv)).2 hx
    have hp : (R, x) ∈ (T.forbidden (p.l + 1)).product (T.tail.powersetCard (p.d - 1)) :=
      mem_product.mpr ⟨hbad, (mem_filter.mp hx).1⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hp, hd⟩, hx⟩, rfl⟩
  · intro z hz
    exact Prod.ext rfl (mem_filter.mp hz).2.symm
  · intro R _
    rfl

private theorem clique_fiber_card (x : Finset (Fin p.n)) (hx : x ∈ T.single) :
    ((baseCliques T).filter fun z => z.2 = x).card = (localCliques T x).card := by
  refine card_bij' (fun z _ => z.1) (fun R _ => (R, x)) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hz, he⟩ := mem_filter.mp hz
    exact he ▸ (mem_filter.mp hz).2
  · intro R hR
    have hr := mem_powersetCard.mp (mem_filter.mp hR).1
    have hRt : R ∈ T.tail.powersetCard (p.l + 1) := mem_powersetCard.mpr
      ⟨hr.1.trans sdiff_subset, hr.2⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hRt, hx⟩, hR⟩, rfl⟩
  · intro z hz
    exact Prod.ext rfl (mem_filter.mp hz).2.symm
  · intro R _
    rfl

/-- The base inequality with all counts expressed as sums over active tails.
The layers are not yet normalized. -/
theorem base_overlap_by_active :
    2 * (∑ x ∈ T.single, (localForbidden T x).card) ≤
      (T.forbidden (p.l + 1)).card * (2 * (p.d - 1)).choose (p.d - 1) +
        ∑ x ∈ T.single, (localCliques T x).card ∧
    (2 * (∑ x ∈ T.single, (localForbidden T x).card) =
      (T.forbidden (p.l + 1)).card * (2 * (p.d - 1)).choose (p.d - 1) +
        ∑ x ∈ T.single, (localCliques T x).card → T.BasePartition) := by
  have hfirst :
      (baseFirst T).card = ∑ x ∈ T.single, (localForbidden T x).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (fun z hz =>
      (mem_filter.mp (show z ∈ baseFirst T from hz)).2)]
    exact sum_congr rfl (first_fiber_card T)
  have hcli :
      (baseCliques T).card = ∑ x ∈ T.single, (localCliques T x).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (fun z hz =>
      (mem_product.mp (mem_filter.mp (show z ∈ baseCliques T from hz)).1).2)]
    exact sum_congr rfl (clique_fiber_card T)
  simpa only [hfirst, base_atoms_card, hcli] using base_overlap_count T

private theorem base_layer_ratio :
    (p.n - 2).choose (p.l + 1) * (2 * (p.d - 1)).choose (p.d - 1) =
      (p.n - 2).choose (p.d - 1) * p.q.choose (p.l + 1) := by
  let N := p.n - 2
  let a := p.l + 1
  let b := p.d - 1
  have hb : 1 ≤ b := by have := p.two_le_d; dsimp [b]; omega
  have hN : N = a + 2 * b := by
    change p.d + p.l + p.d + 1 - 2 = p.l + 1 + 2 * (p.d - 1)
    have := p.two_le_d
    omega
  have hq : N - b = p.q := by
    change p.q + p.d + 1 - 2 - (p.d - 1) = p.q
    have := p.two_le_d
    omega
  have hb' : N - a = 2 * b := by omega
  have e₁ := Nat.choose_mul (n := N) (k := a + b) (s := a) (by omega)
  have e₂ := Nat.choose_mul (n := N) (k := a + b) (s := b) (by omega)
  rw [Nat.add_sub_cancel_left, hb'] at e₁
  rw [Nat.add_sub_cancel, hq] at e₂
  change N.choose a * (2 * b).choose b = N.choose b * p.q.choose a
  rw [← e₁, ← e₂, Nat.choose_symm_add]

/-- The normalized base estimate, with the uniform partition factor
moved from the sum over active tails to the other side. -/
theorem normalized_base_overlap_with_eq :
    ((∑ x ∈ T.single,
        (2 * (localForbidden T x).card / (p.q.choose (p.l + 1) : ℚ) -
          density (T.tail \ x) (p.l + 1) (localCliques T x))) ≤
      ((p.n - 2).choose (p.d - 1) : ℚ) * (T.forbidden (p.l + 1)).card /
        ((p.n - 2).choose (p.l + 1) : ℚ)) ∧
    ((∑ x ∈ T.single,
        (2 * (localForbidden T x).card / (p.q.choose (p.l + 1) : ℚ) -
          density (T.tail \ x) (p.l + 1) (localCliques T x))) =
      ((p.n - 2).choose (p.d - 1) : ℚ) * (T.forbidden (p.l + 1)).card /
        ((p.n - 2).choose (p.l + 1) : ℚ) → T.BasePartition) := by
  have hq : (0 : ℚ) < p.q.choose (p.l + 1) := by
    exact_mod_cast Nat.choose_pos (by unfold EndpointParameters.q; have := p.two_le_d; omega :
      p.l + 1 ≤ p.q)
  have hN : (0 : ℚ) < (p.n - 2).choose (p.l + 1) := by
    exact_mod_cast Nat.choose_pos (by
      unfold EndpointParameters.n EndpointParameters.q
      have := p.two_le_d
      omega : p.l + 1 ≤ p.n - 2)
  have hclique (x : Finset (Fin p.n)) (hx : x ∈ T.single) :
      density (T.tail \ x) (p.l + 1) (localCliques T x) =
        (localCliques T x).card / (p.q.choose (p.l + 1) : ℚ) := by
    unfold density
    rw [T.active_card hx, inter_eq_left.mpr]
    exact filter_subset _ _
  have hs :
      (∑ x ∈ T.single,
        (2 * (localForbidden T x).card / (p.q.choose (p.l + 1) : ℚ) -
          density (T.tail \ x) (p.l + 1) (localCliques T x))) =
      (2 * ∑ x ∈ T.single, ((localForbidden T x).card : ℚ)) /
        (p.q.choose (p.l + 1) : ℚ) -
        (∑ x ∈ T.single, ((localCliques T x).card : ℚ)) / (p.q.choose (p.l + 1) : ℚ) := by
    simp only [sum_sub_distrib, ← sum_div, ← mul_sum]
    congr 1
    rw [sum_div]
    exact sum_congr rfl hclique
  have hcount :
      (2 : ℚ) * (∑ x ∈ T.single, ((localForbidden T x).card : ℚ)) ≤
        (T.forbidden (p.l + 1)).card * ((2 * (p.d - 1)).choose (p.d - 1) : ℚ) +
          ∑ x ∈ T.single, ((localCliques T x).card : ℚ) := by exact_mod_cast (base_overlap_by_active T).1
  have he :
      ((2 * (p.d - 1)).choose (p.d - 1) : ℚ) / p.q.choose (p.l + 1) =
      ((p.n - 2).choose (p.d - 1) : ℚ) / (p.n - 2).choose (p.l + 1) := by
    apply (div_eq_div_iff hq.ne' hN.ne').mpr
    rw [mul_comm]
    exact_mod_cast (base_layer_ratio (p := p))
  have ht : ((p.n - 2).choose (p.d - 1) : ℚ) * (T.forbidden (p.l + 1)).card /
        ((p.n - 2).choose (p.l + 1) : ℚ) =
        ((T.forbidden (p.l + 1)).card * ((2 * (p.d - 1)).choose (p.d - 1) : ℚ)) /
        p.q.choose (p.l + 1) := by
    rw [mul_div_assoc _ _ (↑(p.q.choose (p.l + 1)) : ℚ), he]
    ring
  rw [hs, ← sub_div, ht]
  constructor
  · exact div_le_div_of_nonneg_right (by linarith only [hcount]) hq.le
  · intro eq
    apply (base_overlap_by_active T).2
    have h := sub_eq_iff_eq_add.mp ((div_left_inj₀ hq.ne').mp eq)
    exact_mod_cast h

theorem normalized_base_overlap :
    (∑ x ∈ T.single,
        (2 * (localForbidden T x).card / (p.q.choose (p.l + 1) : ℚ) -
          density (T.tail \ x) (p.l + 1) (localCliques T x))) ≤
      ((p.n - 2).choose (p.d - 1) : ℚ) * (T.forbidden (p.l + 1)).card /
        ((p.n - 2).choose (p.l + 1) : ℚ) :=
  (normalized_base_overlap_with_eq T).1

end

end FranklWangUniform
