module

public import SarvateZhang.CyclicNearSeed
public import SarvateZhang.NearMatchingChoice
public import SarvateZhang.EmptyLayer

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

/-- Develop the Skolem triples after doubling all their difference
classes. The covered half-lengths remain available as natural labels. -/
theorem exists_scaled_skolemPacking {n r : ℕ} [NeZero n] (hn : n % 2 = 1)
    (hr : 3 * r + 1 ≤ (n - 1) / 2) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 ((n - 1) / 2) ∧ S.card = 3*r ∧
      (∀ d ∈ S, d ≤ 3*r+1) ∧
      ∃ T : Blocks (ZMod n), IsTripleSystem T ∧
        ∀ {x y : ZMod n}, x ≠ y →
          pairMultiplicity T x y = ∑ d ∈ S, diffCount ((d : ZMod n) + d) x y := by
  obtain ⟨a, ha⟩ := exists_skolemTriples r
  let S := skolemClasses r a
  let A : ZMod n →+ ZMod n :=
    { toFun := fun x => x+x
      map_zero' := by simp
      map_add' := fun _ _ => by abel }
  let e := AddEquiv.ofBijective A (zmod_double_bijective (by rw [Nat.odd_iff]; exact hn))
  let T := skolemBlocks n r a
  refine ⟨S, skolemClasses_subset ha hr, card_skolemClasses ha, ?_, T.map (Finset.map e.toEquiv.toEmbedding),
    (isTripleSystem_map _ _).mpr (isTripleSystem_skolemBlocks ha (by omega)), ?_⟩
  · intro z hz
    obtain ⟨⟨d, i⟩, hd, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hd, hi⟩ := Finset.mem_product.mp hd
    exact (ha.1 d i (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2 (Finset.mem_range.mp hi)).2
  · intro x y hxy
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [show e x = e.toEquiv.toEmbedding x by rfl, show e y = e.toEquiv.toEmbedding y by rfl,
      pairMultiplicity_map, show T = _ from rfl,
      pairMultiplicity_skolemBlocks ha (by omega) (fun h => hxy (congrArg e h))]
    apply Finset.sum_congr rfl
    intro d _
    change diffCount (d : ZMod n) x y = diffCount (e (d : ZMod n)) (e x) (e y)
    simp only [diffCount, ← e.map_sub, EmbeddingLike.apply_eq_iff_eq]

/-- Two copies of a packing disjoint from the near-matchings, and a
third packing, give a supply of old pairs for the index-three fill. -/
theorem localMatchingThree_of_twoPackings {n s : ℕ}
    (hs : s % 2 = 0) (hub : Fin (s / 2) ↪ Fin n)
    (F : Fin (s / 2) → Equiv.Perm (Fin n))
    (hF : ∀ i, Function.Involutive (F i))
    (hfix : ∀ i x, F i x = x ↔ x = hub i)
    (hdisj : ∀ i j x, F i x = F j x → i = j)
    (P R : Blocks (Fin n)) (hP : IsTripleSystem P) (hR : IsTripleSystem R)
    (hPpack : ∀ {x y : Fin n}, x ≠ y → pairMultiplicity P x y ≤ 1)
    (hRpack : ∀ {x y : Fin n}, x ≠ y → pairMultiplicity R x y ≤ 1)
    (havoid : ∀ i {x y : Fin n}, x ≠ y → F i x = y → pairMultiplicity P x y = 0)
    (hdegree : ∀ x : Fin n,
      2 * (∑ y : Fin n, if x = y then 0 else pairMultiplicity P x y) +
        (∑ y : Fin n, if x = y then 0 else pairMultiplicity R x y) + 3 * s =
        3 * (n - 1) + (if x ∈ Set.range hub then 2 else 0)) :
    ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill 3 (fun x y => Shape.matching.mult x.val y.val) B := by
  classical
  let T := 2 • P + R
  refine localMatchingThree_of_nearFamilies hs hub F hF hfix T ((hP.nsmul 2).add hR) ?_ ?_
  · intro x y hn
    have hR' := hRpack hn
    change pairMultiplicity (2 • P + R) x y + _ ≤ _
    rw [pairMultiplicity_add, pairMultiplicity_nsmul]
    by_cases hex : ∃ i, F i x = y
    · obtain ⟨c, hc⟩ := hex
      have he (i) : F i x = y ↔ i = c := ⟨fun h => hdisj i c x (h.trans hc.symm), fun h => h.symm ▸ hc⟩
      simp [havoid c hn hc, he, Nat.add_comm]
      omega
    · have hp := hPpack hn
      simp [show ∀ i, F i x ≠ y from fun i h => hex ⟨i,h⟩]
      omega
  · intro x
    have hh (y : Fin n) : (if x = y then 0 else pairMultiplicity T x y) =
        2 * (if x = y then 0 else pairMultiplicity P x y) +
          (if x = y then 0 else pairMultiplicity R x y) := by
      by_cases h : x = y <;> simp [T, h, pairMultiplicity_nsmul]
    rw [Finset.sum_congr rfl (fun y _ => hh y), Finset.sum_add_distrib, ← Finset.mul_sum]
    exact hdegree x

#print axioms exists_scaled_skolemPacking
#print axioms localMatchingThree_of_twoPackings

end SarvateZhang
