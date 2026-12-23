module

public import Plagne.Index2
public import Plagne.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.Data.Int.GCD

@[expose] public section


/-! # Reduction to odd order, and the class of groups with cyclic odd part -/

open Finset
open scoped Pointwise

namespace Plagne

universe w

/-- Induction over a class closed under subgroups and quotients. -/
theorem induction_principle (C : ∀ (H : Type w) [AddCommGroup H], Prop)
    (hsubC : ∀ (H : Type w) [AddCommGroup H] [Finite H], C H → ∀ K : AddSubgroup H, C K)
    (hquoC : ∀ (H : Type w) [AddCommGroup H] [Finite H], C H → ∀ K : AddSubgroup H, C (H ⧸ K))
    (hodd : ∀ (H : Type w) [AddCommGroup H] [Finite H], C H → Odd (Nat.card H) → P H) :
    ∀ (G : Type w) [AddCommGroup G] [Finite G], C G → P G := by
  suffices ∀ n, ∀ (G : Type w) [AddCommGroup G] [Finite G], Nat.card G = n → C G → P G from
    fun G _ _ hC => this _ G rfl hC
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ hn hC
  rcases Nat.even_or_odd (Nat.card G) with he | ho
  · apply index_two_step (even_iff_two_dvd.mp he)
    · intro H hH
      exact ih _ (hn ▸ hH) H rfl (hsubC G hC H)
    · intro K H hH
      exact ih _ (hn ▸ hH) H rfl (hsubC _ (hquoC G hC K) H)
  · exact hodd G hC ho

/-- Plagne's bound for every finite abelian group, given it for groups of odd order. -/
theorem P_of_odd (hodd : ∀ (H : Type w) [AddCommGroup H] [Finite H], Odd (Nat.card H) → P H)
    (G : Type w) [AddCommGroup G] [Finite G] : P G :=
  induction_principle (fun _ _ => True) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun H _ _ _ h => hodd H h) G trivial

/-- Every subgroup of odd order is cyclic. -/
def OddCyclic (H : Type*) [AddCommGroup H] : Prop :=
  ∀ S : AddSubgroup H, Odd (Nat.card S) → IsAddCyclic S

variable {H : Type*} [AddCommGroup H]

lemma OddCyclic.sub (hC : OddCyclic H) (K : AddSubgroup H) : OddCyclic K := by
  intro S hS
  have inj : Function.Injective K.subtype := Subtype.val_injective
  have hc : Nat.card (S.map K.subtype) = Nat.card S := AddSubgroup.card_map_of_injective inj
  have := hC (S.map K.subtype) (hc ▸ hS)
  exact isAddCyclic_of_surjective (S.equivMapOfInjective _ inj).symm
    (S.equivMapOfInjective _ inj).symm.surjective

lemma no_two_torsion_odd [Finite H] (S : AddSubgroup H)
    (h : ∀ y ∈ S, y + y = 0 → y = 0) : Odd (Nat.card S) := by
  rcases Nat.even_or_odd (Nat.card S) with he | ho
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card' (G := S) 2 (even_iff_two_dvd.mp he)
    have gg : (g : H) + g = 0 := by
      have := addOrderOf_nsmul_eq_zero g
      rw [hg, two_nsmul] at this
      exact congrArg Subtype.val this
    have : g = 0 := Subtype.ext (h g g.2 gg)
    rw [this, addOrderOf_zero] at hg; omega
  · exact ho

lemma OddCyclic.quo [Finite H] (hC : OddCyclic H) (K : AddSubgroup H) : OddCyclic (H ⧸ K) := by
  intro S hS
  set n := Nat.card H
  set π := QuotientAddGroup.mk' K
  set O := (nsmulAddMonoidHom (α := H) (2 ^ n)).range
  have hO : Odd (Nat.card O) := by
    apply no_two_torsion_odd
    rintro y ⟨x, rfl⟩ hy
    simp only [nsmulAddMonoidHom_apply] at hy ⊢
    have h1 : (2 ^ (n + 1)) • x = 0 := by rw [pow_succ, mul_nsmul, two_nsmul]; exact hy
    obtain ⟨j, hj, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (addOrderOf_dvd_of_nsmul_eq_zero h1)
    have h2 : 2 ^ j ∣ n := e ▸ addOrderOf_dvd_natCard x
    have npos : 0 < n := Nat.card_pos
    have : j ≤ n := by
      have := Nat.le_of_dvd npos h2
      have := n.lt_two_pow_self
      by_contra hc
      have : 2 ^ n < 2 ^ j := Nat.pow_lt_pow_right one_lt_two (by omega)
      omega
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (e ▸ Nat.pow_dvd_pow 2 this)
  have cO := hC O hO
  have cM : IsAddCyclic (O.map π) :=
    isAddCyclic_of_surjective (π.addSubgroupMap O) (π.addSubgroupMap_surjective O)
  have le : S ≤ O.map π := by
    intro s hs
    set o := Nat.card S
    have opos : 0 < o := Nat.card_pos
    obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk'_surjective K s
    have hos : o • π x₀ = 0 := by
      have := card_nsmul_eq_zero' (G := S) (x := ⟨π x₀, hs⟩)
      exact congrArg Subtype.val this
    rcases Nat.lt_or_ge 1 o with h1 | h1
    · obtain ⟨c, -, hc⟩ := Nat.exists_mul_mod_eq_one_of_coprime
        (Nat.Coprime.pow_left n (Nat.coprime_two_left.mpr hS)) h1
      refine ⟨(2 ^ n) • (c • x₀), ⟨c • x₀, rfl⟩, ?_⟩
      rw [map_nsmul, map_nsmul, ← mul_nsmul, mul_comm c, ← Nat.div_add_mod (2 ^ n * c) o, hc, add_nsmul,
        one_nsmul, mul_nsmul, hos, nsmul_zero, zero_add]
    · have : o = 1 := by omega
      have : π x₀ = 0 := by rw [this, one_nsmul] at hos; exact hos
      rw [this]; exact (O.map π).zero_mem
  exact AddSubgroup.isAddCyclic_of_le le

lemma OddCyclic.cyclic [Finite H] (hC : OddCyclic H) (ho : Odd (Nat.card H)) : IsAddCyclic H := by
  have := hC ⊤ (by rw [AddSubgroup.card_top]; exact ho)
  exact isAddCyclic_of_surjective (⊤ : AddSubgroup H).subtype
    (fun x => ⟨⟨x, AddSubgroup.mem_top x⟩, rfl⟩)

/-- Plagne's bound for every finite abelian group whose odd-order subgroups are cyclic. -/
theorem P_of_oddCyclic (G : Type w) [AddCommGroup G] [Finite G] (hC : OddCyclic G) : P G :=
  induction_principle (fun H _ => OddCyclic H) (fun _ _ _ h K => h.sub K)
    (fun _ _ _ h K => h.quo K)
    (fun H _ _ h ho => by have := h.cyclic ho; exact P_cyclic_odd H ho) G hC

end Plagne
