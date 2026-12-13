module

public import SarvateZhang.CyclePath
public import SarvateZhang.DoubleEdgeCore

@[expose] public section

namespace SarvateZhang

open scoped Classical

variable {n : ℕ} [NeZero n]
variable {W : Type*} [DecidableEq W]

def cycleEdgeQuota (a z b c x y : W) : ℕ :=
  edgeMult ([(a,z),(z,b),(b,c),(c,a)] : List (W × W)) x y

def cycleAnchor (x : ZMod n) (a b : W) : Blocks (ZMod n ⊕ W) :=
  {{.inl x, .inr a, .inr b}}

theorem cycleAnchor_isTripleSystem (x : ZMod n) {a b : W} (h : a ≠ b) :
    IsTripleSystem (cycleAnchor x a b) := by
  apply isTripleSystem_iff_mem.mpr
  intro T hT
  obtain rfl := Multiset.mem_singleton.mp hT
  simp [Finset.card_insert_of_notMem, h]

theorem cycleAnchor_old (x : ZMod n) (a b : W) {p q : ZMod n} (h : p ≠ q) :
    pairMultiplicity (cycleAnchor x a b) (.inl p) (.inl q) = 0 := by
  simp [cycleAnchor, pairMultiplicity, Multiset.filter_singleton,
    show ¬ (p = x ∧ q = x) from fun e => h (e.1.trans e.2.symm)]

theorem cycleAnchor_mixed (x p : ZMod n) (a b y : W) :
    pairMultiplicity (cycleAnchor x a b) (.inl p) (.inr y) =
      if p = x ∧ (y = a ∨ y = b) then 1 else 0 := by
  simp only [cycleAnchor, pairMultiplicity, Multiset.filter_singleton, Finset.mem_insert,
    Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or]
  split_ifs <;> simp

theorem cycleAnchor_new (x : ZMod n) (a b : W) {p q : W} (h : p ≠ q) :
    pairMultiplicity (cycleAnchor x a b) (.inr p) (.inr q) = edgeMult { (a,b) } p q := by
  simp only [cycleAnchor, pairMultiplicity, edgeMult, Multiset.filter_singleton, Finset.mem_insert,
    Finset.mem_singleton, Sum.inr.injEq, reduceCtorEq, false_or]
  by_cases h₁ : p = a <;> by_cases h₂ : p = b <;>
    by_cases h₃ : q = a <;> by_cases h₄ : q = b <;>
    simp_all [eq_comm]

private theorem secondCore_diff (hc : Nat.Coprime 3 n) (d x y : ZMod n) :
    diffCount (3*d) (secondCoreEquiv hc x) (secondCoreEquiv hc y) = diffCount d x y := by
  have eqDiff (x y : ZMod n) : 3*d = secondCoreEquiv hc y - secondCoreEquiv hc x ↔ d = y-x := by
    have he : secondCoreEquiv hc (x+d) = secondCoreEquiv hc x + 3*d := by
      simp only [secondCoreEquiv_apply]
      ring
    rw [eq_sub_iff_add_eq', ← he, (secondCoreEquiv hc).apply_eq_iff_eq, eq_sub_iff_add_eq']
  simp only [diffCount, eqDiff]

theorem secondCore_old (hn : 5 ≤ n) (hn5 : n % 6 = 5) (hc : Nat.Coprime 3 n)
    {x y : ZMod n} (hxy : x ≠ y) :
    pairMultiplicity ((consecutiveTriangles n).map (Finset.map (secondCoreEquiv hc).toEmbedding)) x y +
      edgeMult (secondCoreEdges hc) x y = diffCount 3 x y + diffCount 6 x y := by
  let f := secondCoreEquiv hc
  obtain ⟨x, rfl⟩ := f.surjective x
  obtain ⟨y, rfl⟩ := f.surjective y
  change pairMultiplicity ((consecutiveTriangles n).map (Finset.map f.toEmbedding))
    (f.toEmbedding x) (f.toEmbedding y) + edgeMult (secondCoreEdges hc) (f x) (f y) = _
  rw [pairMultiplicity_map, secondCoreEdges, edgeMult_map f.injective]
  have h₁ := secondCore_diff hc 1 x y
  have h₂ := secondCore_diff hc 2 x y
  rw [mul_one] at h₁
  rw [show (3 : ZMod n) * 2 = 6 by ring] at h₂
  rw [h₁, h₂]
  have hr := consecutiveCore_old hn hn5 () (fun h => hxy (congrArg f h))
  rw [← routeEdges_consecutive, routeEdges_old _ _ (fun h => hxy (congrArg f h))] at hr
  exact hr

set_option maxHeartbeats 1500000 in
/-- The four cycle corners use the same old-incidence budget. The core
contains both selected trade anchors and the consecutive old triangle. -/
theorem exists_cycleRoutedCore (hn : 35 ≤ n) (hn5 : n % 6 = 5) (a z b c : W)
    (haz : a ≠ z) (hab : a ≠ b) (hac : a ≠ c)
    (hzb : z ≠ b) (hzc : z ≠ c) (hbc : b ≠ c) :
    ∃ C : Blocks (ZMod n ⊕ W), IsTripleSystem C ∧
      (∀ {x y : ZMod n}, x ≠ y → pairMultiplicity C (.inl x) (.inl y) =
        2 * (diffCount 1 x y + diffCount 2 x y + diffCount 3 x y + diffCount 6 x y)) ∧
      (∀ x y, pairMultiplicity C (.inl x) (.inr y) = if y = a ∨ y = z ∨ y = b ∨ y = c then 2 else 0) ∧
      (∀ {x y : W}, x ≠ y → pairMultiplicity C (.inr x) (.inr y) = cycleEdgeQuota a z b c x y) ∧
      ({.inl 0, .inr a, .inr z} : Finset (ZMod n ⊕ W)) ∈ C ∧
      ({.inl 1, .inr z, .inr b} : Finset (ZMod n ⊕ W)) ∈ C ∧
      ({.inl 0, .inl 1, .inl 2} : Finset (ZMod n ⊕ W)) ∈ C := by
  let hc := cycleCore_coprime hn5
  let f := secondCoreEquiv hc
  let R := consecutiveEdges n
  let S := secondCoreEdges hc
  let T := consecutiveTriangles n
  let U := T.map (Finset.map f.toEmbedding)
  have h01 : (0 : ZMod n) ≠ 1 := by
    intro h
    exact zmod_natCast_ne_zero (n := n) (d := 1) (by decide) (by omega) (by simpa using h.symm)
  obtain ⟨E,O,hE,hO,hPath⟩ := exists_cyclePath hn hn5 hc
  let P := R-O+E
  let Q := S-E+O
  have hnR (e : ZMod n × ZMod n) (h : e ∈ R) : e.1 ≠ e.2 := consecutiveEdges_ne (by omega) h
  have hnS (e : ZMod n × ZMod n) (h : e ∈ S) : e.1 ≠ e.2 := by
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp h
    exact fun he => hnR v hv (f.injective he)
  have hnP (e : ZMod n × ZMod n) (h : e ∈ P) : e.1 ≠ e.2 := by
    rcases Multiset.mem_add.mp h with h | h
    · exact hnR e (Multiset.mem_of_le (Multiset.sub_le_self R O) h)
    · exact hnS e (Multiset.mem_of_le hE h)
  have hnQ (e : ZMod n × ZMod n) (h : e ∈ Q) : e.1 ≠ e.2 := by
    rcases Multiset.mem_add.mp h with h | h
    · exact hnS e (Multiset.mem_of_le (Multiset.sub_le_self S E) h)
    · exact hnR e (Multiset.mem_of_le hO h)
  obtain ⟨hPQ,hP,hQ⟩ := swapRoutedDegrees R S E O hE hO h01
    (consecutiveEdges_degree (by omega) hn5) (secondCoreEdges_degree hc (by omega) hn5) hPath
  have hP' (x : ZMod n) : edgeDegree P x = if x = 0 ∨ x = 1 then 1 else 2 := hP x
  have hQ' (x : ZMod n) : edgeDegree Q x = if x = 0 ∨ x = 1 then 1 else 2 := hQ x
  let C : Blocks (ZMod n ⊕ W) := 2 • liftOld T + 2 • liftOld U +
    routeEdges a P + routeEdges z P + routeEdges b Q + routeEdges c Q +
    cycleAnchor 0 a z + cycleAnchor 1 z b + cycleAnchor 0 b c + cycleAnchor 1 c a
  refine ⟨C, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (((((((((isTripleSystem_liftOld (isTripleSystem_consecutiveTriangles (by omega))).nsmul 2).add
      ((isTripleSystem_liftOld ((isTripleSystem_map _ _).mpr (isTripleSystem_consecutiveTriangles (by omega)))).nsmul 2)).add
      (routeEdges_isTripleSystem _ _ hnP)).add (routeEdges_isTripleSystem _ _ hnP)).add
      (routeEdges_isTripleSystem _ _ hnQ)).add (routeEdges_isTripleSystem _ _ hnQ)).add
      (cycleAnchor_isTripleSystem _ haz)).add (cycleAnchor_isTripleSystem _ hzb)).add
      (cycleAnchor_isTripleSystem _ hbc) |>.add (cycleAnchor_isTripleSystem _ hac.symm)
  · intro x y hxy
    have hsum := congrArg (fun I => edgeMult I x y) hPQ
    change edgeMult (P + Q) x y = edgeMult (R + S) x y at hsum
    simp only [edgeMult_add] at hsum
    have hR := consecutiveCore_old (by omega) hn5 () hxy
    rw [← routeEdges_consecutive, routeEdges_old _ _ hxy] at hR
    have hS := secondCore_old (by omega) hn5 hc hxy
    change pairMultiplicity U x y + edgeMult S x y = _ at hS
    change pairMultiplicity T x y + edgeMult R x y = _ at hR
    simp only [C, pairMultiplicity_add, pairMultiplicity_nsmul, liftOld_inl,
      routeEdges_old _ _ hxy, cycleAnchor_old _ _ _ hxy, Nat.add_zero]
    omega
  · intro x y
    simp only [C, pairMultiplicity_add, pairMultiplicity_nsmul, liftOld_inl_inr,
      routeEdges_mixed _ _ _ hnP, routeEdges_mixed _ _ _ hnQ, cycleAnchor_mixed,
      hP', hQ', Nat.mul_zero, Nat.zero_add]
    have hcases : y = a ∨ y = z ∨ y = b ∨ y = c ∨
        (y ≠ a ∧ y ≠ z ∧ y ≠ b ∧ y ≠ c) := by tauto
    rcases hcases with rfl | rfl | rfl | rfl | hrest
    all_goals by_cases h₀ : x = 0 <;> by_cases h₁ : x = 1
    all_goals simp_all only [haz, hab, hac, hzb, hzc, hbc, Ne.symm haz, Ne.symm hab,
      Ne.symm hac, Ne.symm hzb, Ne.symm hzc, Ne.symm hbc, h01, Ne.symm h01, true_or,
      or_true, false_or, or_false, and_true, and_false, true_and, false_and,
      ite_true, ite_false, Nat.add_zero, Nat.zero_add, h₀, h₁] <;> omega
  · intro x y hxy
    simp only [C, pairMultiplicity_add, pairMultiplicity_nsmul, liftOld_inr_left,
      routeEdges_new _ _ hxy, cycleAnchor_new _ _ _ hxy, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
    change _ = edgeMult ({(a,z)} + {(z,b)} + {(b,c)} + {(c,a)}) x y
    simp only [edgeMult_add]
  · simp [C, cycleAnchor, Multiset.mem_add]
  · simp [C, cycleAnchor, Multiset.mem_add]
  · simp only [C, Multiset.mem_add, two_nsmul]
    left; left; left; left; left; left; left; left; left
    left
    apply Multiset.mem_map.mpr
    refine ⟨{0,1,2}, ?_, by simp⟩
    unfold T consecutiveTriangles restrictedDevelopment
    apply Multiset.mem_map.mpr
    exact ⟨0, by simp, by simp [translate]⟩

#print axioms exists_cycleRoutedCore

end SarvateZhang
