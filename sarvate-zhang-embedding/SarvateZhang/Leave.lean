module

public import SarvateZhang.Transport

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace SarvateZhang

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

def vertexMultiplicity (B : Blocks V) (x : V) : ℕ :=
  (B.filter fun b => x ∈ b).card

private theorem pairMultiplicity_singleton (b : Finset V) (x y : V) :
    pairMultiplicity ({b} : Blocks V) x y = if x ∈ b ∧ y ∈ b then 1 else 0 := by
  by_cases h : x ∈ b ∧ y ∈ b <;> simp [pairMultiplicity, Multiset.filter_singleton, h]

/-- Only the blocks through x need to be contained in the chosen region. -/
theorem sum_pairMultiplicity_erase (B : Blocks V) (hB : IsTripleSystem B)
    (S : Finset V) (x : V) (hS : ∀ b ∈ B, x ∈ b → b ⊆ S) :
    (∑ y ∈ S.erase x, pairMultiplicity B x y) = 2 * vertexMultiplicity B x := by
  induction B using Multiset.induction_on with
  | empty => simp [pairMultiplicity, vertexMultiplicity]
  | cons b B ih =>
    have hb := isTripleSystem_iff_mem.mp hB b (by simp)
    have ih' := ih (hB.of_le (Multiset.le_cons_self B b)) (fun c hc => hS c (by simp [hc]))
    have hsingle : (∑ y ∈ S.erase x, pairMultiplicity ({b} : Blocks V) x y) =
        if x ∈ b then 2 else 0 := by
      by_cases hx : x ∈ b
      · have hsub := hS b (by simp) hx
        have he : (S.erase x).filter (· ∈ b) = b.erase x := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hsub h.2⟩, h.2⟩⟩
        simp only [pairMultiplicity_singleton, hx, true_and, ite_true]
        rw [← Finset.sum_filter, he]
        simp [Finset.card_erase_of_mem hx, hb]
      · simp [pairMultiplicity_singleton, hx]
    change (∑ y ∈ S.erase x, pairMultiplicity ({b} + B) x y) =
      2 * vertexMultiplicity ({b} + B) x
    rw [show (∑ y ∈ S.erase x, pairMultiplicity ({b} + B) x y) =
        (∑ y ∈ S.erase x, pairMultiplicity ({b} : Blocks V) x y) +
        ∑ y ∈ S.erase x, pairMultiplicity B x y by
          simp only [pairMultiplicity_add, Finset.sum_add_distrib], hsingle, ih']
    by_cases hx : x ∈ b <;>
      simp [vertexMultiplicity, hx, Nat.mul_add, Nat.add_comm]

/-- Each triple contributes six incidences with ordered pairs of distinct points. -/
theorem sum_pairMultiplicity_ordered (B : Blocks V) (hB : IsTripleSystem B)
    (S : Finset V) (hS : ∀ b ∈ B, b ⊆ S) :
    (∑ x ∈ S, ∑ y ∈ S.erase x, pairMultiplicity B x y) = 6 * B.card := by
  have hvertices : (∑ x ∈ S, vertexMultiplicity B x) = 3 * B.card := by
    induction B using Multiset.induction_on with
    | empty => simp [vertexMultiplicity]
    | cons b B ih =>
      have hb := isTripleSystem_iff_mem.mp hB b (by simp)
      have hsub := hS b (by simp)
      have ih' := ih (hB.of_le (Multiset.le_cons_self B b)) (fun c hc => hS c (by simp [hc]))
      have hf : S.filter (· ∈ b) = b := by
        ext x
        simp only [Finset.mem_filter]
        exact ⟨And.right, fun hx => ⟨hsub hx, hx⟩⟩
      have hsum : (∑ x ∈ S, if x ∈ b then 1 else 0) = 3 := by
        rw [← Finset.sum_filter, hf]
        simpa using hb
      change (∑ x ∈ S, vertexMultiplicity ({b} + B) x) = _
      have he (x : V) : vertexMultiplicity ({b} + B) x =
          (if x ∈ b then 1 else 0) + vertexMultiplicity B x := by
        by_cases hx : x ∈ b <;> simp [vertexMultiplicity, hx, Nat.add_comm]
      simp only [he, Finset.sum_add_distrib, hsum, ih', Multiset.card_cons, Nat.mul_succ]
      omega
  simp_rw [sum_pairMultiplicity_erase B hB S _ (fun b hb _ => hS b hb)]
  rw [← Finset.mul_sum, hvertices]
  omega

/-- The ordered pair count for a region in which all distinct pairs have index lam. -/
theorem ordered_pair_total_of_constant {B : Blocks V} (hB : IsTripleSystem B)
    (S : Finset V) (hS : ∀ b ∈ B, b ⊆ S) (lam : ℕ)
    (hp : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → pairMultiplicity B x y = lam) :
    lam * (S.card * (S.card - 1)) = 6 * B.card := by
  have hinner (x : V) (hx : x ∈ S) :
      (∑ y ∈ S.erase x, pairMultiplicity B x y) = (S.card - 1) * lam := by
    rw [Finset.sum_const_nat (fun y hy => hp x hx y (Finset.mem_erase.mp hy).2
      (Finset.mem_erase.mp hy).1.symm), Finset.card_erase_of_mem hx]
  rw [← sum_pairMultiplicity_ordered B hB S hS, Finset.sum_const_nat hinner]
  ring

/-- Every old point in the block lies in the same group as any given old point. -/
theorem same_group_of_mem_leave {m n s lam : ℕ} {D : Blocks (OldNew m n s)}
    (hD : IsLeave lam D) {b : Finset (OldNew m n s)} (hb : b ∈ D)
    {x y : Fin m × Fin n} (hx : Sum.inl x ∈ b) (hy : Sum.inl y ∈ b) : x.1 = y.1 := by
  by_contra h
  have hf : b ∈ D.filter (fun c => Sum.inl x ∈ c ∧ Sum.inl y ∈ c) := by simp [hb, hx, hy]
  have hc := Multiset.card_pos_iff_exists_mem.mpr ⟨b, hf⟩
  change 0 < pairMultiplicity D (.inl x) (.inl y) at hc
  rw [hD.2 _ _ (fun he => h (congrArg Prod.fst (Sum.inl.inj he)))] at hc
  simp [leaveMultiplicity, h] at hc

/-- The region accessible to a block through an old point of group i. -/
def oldRegion {m n s : ℕ} (i : Fin m) : Finset (OldNew m n s) :=
  Finset.univ.map (⟨fun j : Fin n => Sum.inl (i, j), by simp [Function.Injective]⟩) ∪
    Finset.univ.map Function.Embedding.inr

@[simp] theorem inl_mem_oldRegion {m n s : ℕ} (i : Fin m) (x : Fin m × Fin n) :
    (Sum.inl x : OldNew m n s) ∈ oldRegion i ↔ x.1 = i := by
  rcases x with ⟨g, j⟩
  simpa [oldRegion, Finset.mem_map] using (eq_comm : i = g ↔ g = i)

@[simp] theorem inr_mem_oldRegion {m n s : ℕ} (i : Fin m) (j : Fin s) :
    (Sum.inr j : OldNew m n s) ∈ oldRegion i := by
  simp [oldRegion, Finset.mem_map]

@[simp] theorem card_oldRegion {m n s : ℕ} (i : Fin m) :
    (oldRegion (n := n) (s := s) i).card = n + s := by
  unfold oldRegion
  rw [Finset.card_union_of_disjoint]
  · simp
  · simp [Finset.disjoint_left, Finset.mem_map]

theorem subset_oldRegion_of_mem_leave {m n s lam : ℕ} {D : Blocks (OldNew m n s)}
    (hD : IsLeave lam D) {b : Finset (OldNew m n s)} (hb : b ∈ D)
    {x : Fin m × Fin n} (hx : Sum.inl x ∈ b) : b ⊆ oldRegion x.1 := by
  intro y hy
  cases y with
  | inl y => exact (inl_mem_oldRegion _ _).2 (same_group_of_mem_leave hD hb hy hx)
  | inr y => exact inr_mem_oldRegion _ _

/-- The degree at an old point counts twice its incident blocks. -/
theorem old_vertex_degree {m n s lam : ℕ} {D : Blocks (OldNew m n s)}
    (hD : IsLeave lam D) (x : Fin m × Fin n) :
    lam * (n - 1 + s) = 2 * vertexMultiplicity D (Sum.inl x) := by
  let S := oldRegion (n := n) (s := s) x.1
  have hx : Sum.inl x ∈ S := by simp [S]
  have hsum := sum_pairMultiplicity_erase D hD.1 S (Sum.inl x)
    (fun _ hb h => subset_oldRegion_of_mem_leave hD hb h)
  have hc (y : OldNew m n s) (hy : y ∈ S.erase (Sum.inl x)) : pairMultiplicity D (.inl x) y = lam := by
    obtain ⟨hne, hy⟩ := Finset.mem_erase.mp hy
    rw [hD.2 _ _ hne.symm]
    cases y with
    | inl y => simp [leaveMultiplicity, ((inl_mem_oldRegion _ _).1 hy).symm]
    | inr y => rfl
  rw [Finset.sum_const_nat hc, Finset.card_erase_of_mem hx, card_oldRegion] at hsum
  have hn : 0 < n := Nat.zero_lt_of_lt x.2.isLt
  have hsize : n + s - 1 = n - 1 + s := by omega
  rw [hsize, Nat.mul_comm _ lam] at hsum
  exact hsum

theorem even_extra_of_leave {m n s lam : ℕ} {D : Blocks (OldNew m n s)}
    (hD : IsLeave lam D) (h : OpenClass m n lam) : s % 2 = 0 := by
  obtain ⟨hm, _, hn, hl⟩ := h
  have hn0 : 0 < n := by omega
  have he : (lam * (n - 1 + s)) % 2 = 0 := by
    rw [old_vertex_degree hD (⟨0, by omega⟩, ⟨0, hn0⟩)]
    omega
  have hl' : lam % 2 = 1 := by omega
  rw [Nat.mul_mod, hl', one_mul, Nat.mod_mod] at he
  omega

private theorem mod_three_order {v lam : ℕ} (hl : lam % 3 ≠ 0)
    (hp : 3 ∣ lam * (v * (v - 1))) : v % 3 = 0 ∨ v % 3 = 1 := by
  by_contra h
  have hv : v % 3 = 2 := by omega
  have hv' : (v - 1) % 3 = 1 := by omega
  have hz := Nat.dvd_iff_mod_eq_zero.mp hp
  rw [Nat.mul_mod lam, Nat.mul_mod v, hv, hv'] at hz
  simp at hz
  omega

private theorem bibd_ordered_pair_total {v lam : ℕ} {C : Blocks (Fin v)}
    (hC : IsBIBD v lam C) : lam * (v * (v - 1)) = 6 * C.card := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    ordered_pair_total_of_constant hC.1 Finset.univ (fun _ _ => Finset.subset_univ _) lam
      (fun x _ y _ hxy => hC.2 x y hxy)

/-- Divisibility of the full design's unordered pair total. -/
theorem three_dvd_pair_total {v lam : ℕ} {C : Blocks (Fin v)}
    (hC : IsBIBD v lam C) : 3 ∣ lam * v.choose 2 := by
  have ht := bibd_ordered_pair_total hC
  have he : (v * (v - 1)) % 2 = 0 := by
    rw [Nat.mul_mod]
    rcases (show v % 2 = 0 ∨ v % 2 = 1 by omega) with h | h
    · simp [h]
    · have : (v - 1) % 2 = 0 := by omega
      simp [this]
  have hc : 2 * v.choose 2 = v * (v - 1) := by
    rw [Nat.choose_two_right]
    omega
  have hh : 2 * (lam * v.choose 2) = 6 * C.card := by
    calc
      2 * (lam * v.choose 2) = lam * (2 * v.choose 2) := by ring
      _ = _ := by rw [hc]; exact ht
  exact ⟨C.card, by omega⟩

theorem extra_residues_of_leave {m n s lam : ℕ} {D : Blocks (OldNew m n s)}
    (hD : IsLeave lam D) (h : OpenClass m n lam) (hinput : ∃ B, IsGDD m n lam B) :
    (m % 6 = 3 → s % 6 = 0 ∨ s % 6 = 4) ∧
    (m % 6 = 1 → s % 6 = 2 ∨ s % 6 = 4) := by
  obtain ⟨B, hB⟩ := hinput
  obtain ⟨C, hC, _⟩ := works_of_leave hD B hB
  have he := even_extra_of_leave hD h
  obtain ⟨_, hm, hn, hl⟩ := h
  let v := m * n + s
  have ht := bibd_ordered_pair_total hC
  have hd : 3 ∣ lam * (v * (v - 1)) := ⟨2 * C.card, ht.trans (by ring)⟩
  have h3 := mod_three_order (by omega) hd
  have hv (k : ℕ) : v % k = ((m % k * (n % k)) % k + s % k) % k := by
    unfold v
    rw [Nat.add_mod, Nat.mul_mod m n]
  have h2 : v % 2 = 1 := by
    rw [hv, show m % 2 = 1 by omega, show n % 2 = 1 by omega, he]
  have h6 : v % 6 = 1 ∨ v % 6 = 3 := by omega
  constructor <;> intro hgroup <;> rw [hv, hgroup, hn] at h6 <;> omega

/-- At zero, one group alone would have an inadmissible pair total. -/
theorem not_isLeave_zero {m n lam : ℕ} {D : Blocks (OldNew m n 0)}
    (h : OpenClass m n lam) : ¬ IsLeave lam D := by
  intro hD
  obtain ⟨hm, _, hn, hl⟩ := h
  let i : Fin m := ⟨0, by omega⟩
  let S : Finset (OldNew m n 0) := oldRegion i
  let A := D.filter (· ⊆ S)
  have hA : IsTripleSystem A := hD.1.of_le (Multiset.filter_le _ _)
  have hs : S.card = n := by simp [S]
  have hp (x : OldNew m n 0) (hx : x ∈ S) (y : OldNew m n 0) (_ : y ∈ S) (hne : x ≠ y) :
      pairMultiplicity A x y = lam := by
    cases x with
    | inr x => exact Fin.elim0 x
    | inl x =>
      cases y with
      | inr y => exact Fin.elim0 y
      | inl y =>
        have hx' := (inl_mem_oldRegion i x).mp hx
        have hy' := (inl_mem_oldRegion i y).mp ‹Sum.inl y ∈ S›
        have he : pairMultiplicity A (.inl x) (.inl y) = pairMultiplicity D (.inl x) (.inl y) := by
          unfold A pairMultiplicity
          rw [Multiset.filter_filter]
          apply congrArg Multiset.card
          apply Multiset.filter_congr
          intro b hb
          exact ⟨And.left, fun hb' => ⟨hb', by
            simpa only [S, hx'] using subset_oldRegion_of_mem_leave hD hb hb'.1⟩⟩
        rw [he, hD.2 _ _ hne]
        simp [leaveMultiplicity, hx'.trans hy'.symm]
  have ht := ordered_pair_total_of_constant hA S
    (fun b hb => (Multiset.mem_filter.mp hb).2) lam hp
  rw [hs] at ht
  have hd : 3 ∣ lam * (n * (n - 1)) := ⟨2 * A.card, by omega⟩
  have hc := mod_three_order (by omega) hd
  omega

#print axioms same_group_of_mem_leave
#print axioms old_vertex_degree
#print axioms even_extra_of_leave
#print axioms sum_pairMultiplicity_ordered
#print axioms three_dvd_pair_total
#print axioms extra_residues_of_leave
#print axioms not_isLeave_zero

end SarvateZhang
