module
public import Ekns.Base

@[expose] public section
namespace EKNS
open MulAction Finset

theorem sylow_transitive (G : Type) [Group G] [Finite G] [MulAction G I]
    [IsPretransitive G I] (P : Sylow 2 G) : IsPretransitive P I := by
  constructor
  intro i j
  have d := Subgroup.index_dvd_of_le
    (show stabilizer G i ⊓ P.toSubgroup ≤ stabilizer G i from inf_le_left)
  rw [index_stabilizer_of_transitive, Subgroup.index_inf,
    show Nat.card I = 8 by simp [I]] at d
  have cp : Nat.Coprime 8 P.toSubgroup.index :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left 3
  have h : 8 ∣ (stabilizer P i).index := cp.dvd_of_dvd_mul_right d
  have le := Nat.le_of_dvd Subgroup.index_pos h
  rw [index_stabilizer] at le
  have hu : orbit P i = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    simpa [I] using le
  exact show j ∈ orbit P i from hu.symm ▸ Set.mem_univ j

theorem central (G : Type) [Group G] [Finite G] [MulAction G I]
    [FaithfulSMul G I] [IsPretransitive G I] (hp : IsPGroup 2 G) :
    ∃ z : G, z ^ 2 = 1 ∧ (∀ i : I, z • i ≠ i) ∧ ∀ g, g * z = z * g := by
  obtain ⟨g, hg⟩ := exists_smul_eq G (0 : I) 1
  have : Nontrivial G := ⟨g, 1, by intro e; rw [e, one_smul] at hg; exact absurd hg (by decide)⟩
  have := hp.center_nontrivial
  have hd := (hp.to_subgroup (Subgroup.center G)).card_eq_or_dvd.resolve_left
    (ne_of_gt (Finite.one_lt_card))
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 2 hd
  have hc := Subgroup.mem_center_iff.mp z.property
  refine ⟨z.val, ?_, ?_, hc⟩
  · exact congrArg Subtype.val (show z ^ 2 = 1 by rw [← hz, pow_orderOf_eq_one])
  intro i hi
  have he : z.val = 1 := by
    apply eq_of_smul_eq_smul (α := I)
    intro j
    obtain ⟨u, rfl⟩ := exists_smul_eq G i j
    rw [← mul_smul, ← hc, mul_smul, hi, one_smul]
  have : z = 1 := Subtype.ext he
  simp [this] at hz

/-- Incidences in a translate, summed first over the group, then over points. -/
theorem move (G : Type) [Group G] [Finite G] [MulAction G I] [IsPretransitive G I]
    (t : Mask) (ht : t.card ≤ 4)
    (z : G) (hz : ∀ i : I, z • i ≠ i) (hc : ∀ g, g * z = z * g)
    (stable : ∀ i ∈ t, z • i ∈ t) :
    ¬ ∀ g : G, ∃ i ∈ t, g • i ∈ t := by
  classical
  let :=  Fintype.ofFinite G
  intro hit
  let f (i : I) := ∑ g : G, if g • i ∈ t then 1 else 0
  have const (i : I) : f i = f 0 := by
    obtain ⟨g, rfl⟩ := exists_smul_eq G (0 : I) i
    exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun u => by simp [mul_smul]
  have total : 8 * f 0 = Fintype.card G * t.card := calc
    _ = ∑ i : I, f i := by simp [const, I]
    _ = _ := by
      unfold f
      rw [sum_comm]
      have row (g : G) : (∑ i : I, if g • i ∈ t then 1 else 0) = t.card := calc
        _ = ∑ i : I, if i ∈ t then 1 else 0 :=
          Fintype.sum_equiv (toPerm g) _ _ fun _ => rfl
        _ = _ := by simp
      simp [row]
  let b (g : G) := t.filter (fun i => g • i ∈ t)
  have low (g : G) : 2 ≤ (b g).card := by
    obtain ⟨i, hi, hgi⟩ := hit g
    apply Finset.one_lt_card.mpr
    refine ⟨z • i, mem_filter.mpr ⟨stable i hi, ?_⟩, i, mem_filter.mpr ⟨hi, hgi⟩, hz i⟩
    rw [← mul_smul, hc, mul_smul]
    exact stable _ hgi
  have eq : (∑ g : G, (b g).card) = t.card * f 0 := by
    simp only [b, card_filter]
    rw [sum_comm]
    change (∑ i ∈ t, f i) = _
    simp [const]
  have pos := Fintype.card_pos (α := G)
  rcases ht.eq_or_lt with h|h
  · have strict : (∑ _ : G, 2) < ∑ g : G, (b g).card :=
      sum_lt_sum (fun g _ => low g) ⟨1, mem_univ _, by simp [b, h]⟩
    rw [eq, sum_const, card_univ, smul_eq_mul, h] at strict
    rw [h] at total
    omega
  have weak : (∑ _ : G, 2) ≤ ∑ g : G, (b g).card := sum_le_sum (fun g _ => low g)
  rw [eq, sum_const, card_univ, smul_eq_mul] at weak
  have a := Nat.mul_le_mul_right (f 0) ht
  have c := Nat.mul_lt_mul_of_pos_left h pos
  omega

def flip : Perm := Equiv.addRight 4

theorem normalize (p : Perm) (sq : p ^ 2 = 1) (free : ∀ i, p i ≠ i) :
    ∃ e : Perm, ∀ i, e (p i) = flip (e i) := by
  have ct (u : Perm) (hu : u ^ 2 = 1) (hf : ∀ i, u i ≠ i) :
      u.cycleType = Multiset.replicate 4 2 := by
    have su : u.support = univ := by ext; simp [Equiv.Perm.mem_support, hf]
    have a := Equiv.Perm.cycleType_of_pow_prime_eq_one hu
    have b := u.sum_cycleType
    rw [su, a, Multiset.sum_replicate, smul_eq_mul, card_univ, Fintype.card_fin] at b
    exact a.trans (by congr 1; omega)
  have c := Equiv.Perm.isConj_iff_cycleType_eq.mpr
    ((ct p sq free).trans (ct flip (by ext i; revert i; decide) (by decide)).symm)
  obtain ⟨e, he⟩ := isConj_iff.mp c
  refine ⟨e, fun i => ?_⟩
  have : e * p = flip * e := by rw [← he, inv_mul_cancel_right]
  exact DFunLike.congr_fun this i
