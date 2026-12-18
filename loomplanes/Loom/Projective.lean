module
public import Loom.Duality

public section
namespace Loom
open Finset

variable {V : Type} [DecidableEq V] {r m : ℕ} {L : Family V}

/-- Lines through a point, with that point removed, partition the other points. -/
theorem Plane.degree (h : Plane r L) (hr : 2 ≤ r) {v : V} (hv : v ∈ active L) :
    (L.filter (v ∈ ·)).card = r := by
  let S := L.filter (v ∈ ·)
  let F := fun e : Finset V => e.erase v
  have hd : (S : Set (Finset V)).PairwiseDisjoint F := by
    intro e he f hf hne
    apply disjoint_left.mpr
    intro x hxe hxf
    obtain ⟨he, hve⟩ := mem_filter.mp he
    obtain ⟨hf, hvf⟩ := mem_filter.mp hf
    have h1 := (h.2.2.2.1 e he f hf hne).le
    exact (mem_erase.mp hxe).1 (card_le_one_iff.mp h1
      (mem_inter.mpr ⟨(mem_erase.mp hxe).2, (mem_erase.mp hxf).2⟩)
      (mem_inter.mpr ⟨hve, hvf⟩))
  have heq : S.biUnion F = (active L).erase v := by
    ext x
    constructor
    · intro hx
      obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
      obtain ⟨hne, hm⟩ := mem_erase.mp hxe
      exact mem_erase.mpr ⟨hne, mem_biUnion.mpr ⟨e, (mem_filter.mp he).1, hm⟩⟩
    · intro hx
      obtain ⟨hne, hm⟩ := mem_erase.mp hx
      obtain ⟨e, ⟨he, hve, hxe⟩, _⟩ := h.2.2.2.2 v hv x hm hne.symm
      exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨he, hve⟩, mem_erase.mpr ⟨hne, hxe⟩⟩
  have hc (e) (he : e ∈ S) : (F e).card = r - 1 := by
    obtain ⟨he, hve⟩ := mem_filter.mp he
    exact (card_erase_of_mem hve).trans (by rw [h.2.2.1 e he])
  have count := congrArg Finset.card heq
  rw [card_biUnion hd, sum_congr rfl hc, sum_const, smul_eq_mul,
    card_erase_of_mem hv, h.1, Nat.add_sub_cancel] at count
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r-1) count

/-- Uniform weights attain the claimed threshold, including the triangle. -/
theorem Plane.matching (h : Plane r L) (hr : 2 ≤ r) :
    Match L (threshold r) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  refine ⟨fun _ => 1 / r, fun _ _ => by positivity, ?_, ?_⟩
  · intro v
    unfold load
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    by_cases hv : v ∈ active L
    · rw [h.degree hr hv]
      exact le_of_eq (by field_simp)
    · have hz : L.filter (v ∈ ·) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro e he
        obtain ⟨he, hve⟩ := mem_filter.mp he
        exact hv (mem_biUnion.mpr ⟨e, he, hve⟩)
      simp [hz]
  · rw [sum_const, nsmul_eq_mul, h.2.1]
    unfold threshold
    push_cast [Nat.cast_sub (by omega : 1 ≤ r)]
    exact le_of_eq (by field_simp)

theorem Plane.lower [Fintype V] (h : Plane r L) (hr : 2 ≤ r) :
    Lower L (threshold r) :=
  weak (h.matching hr)

theorem HasPlane.mem_values (h : HasPlane r) (hr : 2 ≤ r) (m : ℕ) :
    threshold r ∈ values r m := by
  obtain ⟨n, L, h⟩ := h
  refine ⟨n, fun _ => L, ⟨fun _ => h.2.2.1, ?_⟩, fun _ => h.lower hr⟩
  intro i j _ e he f hf
  by_cases hef : e = f
  · subst f
    rw [inter_self]
    exact card_pos.mp (by rw [h.2.2.1 e he]; omega)
  exact card_pos.mp (by rw [h.2.2.2.1 e he f hf hef]; omega)

/-- Any blocking set of size r is itself a line. Through any active point
outside the set, the r lines must use r different points of the set. Hence
a line through two of the set's points cannot contain an outside point. -/
theorem Plane.blocker (h : Plane r L) (hr : 2 ≤ r) (s : Finset V)
    (hs : s.card = r) (hit : ∀ e ∈ L, (s ∩ e).Nonempty) : s ∈ L := by
  have through (v) (hv : v ∈ active L) (hn : v ∉ s) :
      s ⊆ active L ∧ ∀ e ∈ L, v ∈ e → (s ∩ e).card = 1 := by
    let S := L.filter (v ∈ ·)
    let F := fun e : Finset V => s ∩ e
    have hd : (S : Set (Finset V)).PairwiseDisjoint F := by
      intro e he f hf hne
      apply disjoint_left.mpr
      intro x hxe hxf
      obtain ⟨he, hve⟩ := mem_filter.mp he
      obtain ⟨hf, hvf⟩ := mem_filter.mp hf
      have h1 := (h.2.2.2.1 e he f hf hne).le
      have eq : x = v := card_le_one_iff.mp h1
        (mem_inter.mpr ⟨(mem_inter.mp hxe).2, (mem_inter.mp hxf).2⟩)
        (mem_inter.mpr ⟨hve, hvf⟩)
      exact hn (eq ▸ (mem_inter.mp hxe).1)
    have sub : S.biUnion F ⊆ s := by
      intro x hx
      obtain ⟨e, _, hxe⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp hxe).1
    have hle (e) (he : e ∈ S) : 1 ≤ (F e).card :=
      card_pos.mpr (hit e (mem_filter.mp he).1)
    have lo : s.card = ∑ _ ∈ S, 1 := by
      rw [sum_const, smul_eq_mul, mul_one, hs, h.degree hr hv]
    have eq : S.biUnion F = s := by
      apply eq_of_subset_of_card_le sub
      rw [lo, card_biUnion hd]
      exact sum_le_sum hle
    constructor
    · intro x hx
      obtain ⟨e, he, hxe⟩ := mem_biUnion.mp (show x ∈ S.biUnion F by rwa [eq])
      exact mem_biUnion.mpr ⟨e, (mem_filter.mp he).1, (mem_inter.mp hxe).2⟩
    · intro e he hve
      have hi := (congrArg Finset.card eq).trans lo
      rw [card_biUnion hd] at hi
      exact ((sum_eq_sum_iff_of_le hle).mp hi.symm e (mem_filter.mpr ⟨he, hve⟩)).symm
  obtain ⟨v, hv, hn⟩ := exists_mem_notMem_of_card_lt_card
    (show s.card < (active L).card by
      rw [hs, h.1]
      have := Nat.mul_le_mul_left r (show 1 ≤ r-1 by omega)
      omega)
  have sub := (through v hv hn).1
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < s.card by omega)
  obtain ⟨e, ⟨he, hxe, hye⟩, _⟩ := h.2.2.2.2 x (sub hx) y (sub hy) hxy
  have es : e ⊆ s := by
    intro z hz
    by_contra hnz
    have ha : z ∈ active L := mem_biUnion.mpr ⟨e, he, hz⟩
    have hc := (through z ha hnz).2 e he hz
    exact hxy (card_le_one_iff.mp hc.le (mem_inter.mpr ⟨hx, hxe⟩) (mem_inter.mpr ⟨hy, hye⟩))
  rwa [← eq_of_subset_of_card_le es (by rw [hs, h.2.2.1 e he])]

theorem Plane.recover (h : Plane r L) (hr : 2 ≤ r) (hm : 2 ≤ m)
    {H : Fin m → Family V} (hs : System r H) (inc : ∀ i, L ⊆ H i) :
    ∀ i, H i = L := by
  intro i
  obtain ⟨j, hij⟩ : ∃ j : Fin m, i ≠ j := by
    by_cases hi : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by simp [hi]⟩
    · exact ⟨_, hi⟩
  exact Subset.antisymm (fun e he => h.blocker hr e (hs.1 i e he)
    (fun f hf => hs.2 i j hij e he f (inc j hf))) (inc i)

end Loom
