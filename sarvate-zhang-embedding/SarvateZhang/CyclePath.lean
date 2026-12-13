module

public import SarvateZhang.CycleCore

@[expose] public section

namespace SarvateZhang

open scoped Classical

variable {n : ℕ} [NeZero n]

private def signedEdges (n : ℕ) (L : List (ℤ × ℤ)) : Multiset (ZMod n × ZMod n) :=
  (L : Multiset (ℤ × ℤ)).map (fun (a,b) => ((a : ZMod n), (b : ZMod n)))

private theorem smallCast_inj (hn : 35 ≤ n) {a b : ℤ}
    (ha : -12 ≤ a ∧ a ≤ 3) (hb : -12 ≤ b ∧ b ≤ 3)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b n).mp h
  have hlt : (b-a).natAbs < (n : ℤ).natAbs := by omega
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hlt
  omega

private theorem signedEdges_le (hn : 35 ≤ n) (L : List (ℤ × ℤ)) (hL : L.Nodup)
    (hsmall : ∀ e ∈ L, (-12 ≤ e.1 ∧ e.1 ≤ 3) ∧ (-12 ≤ e.2 ∧ e.2 ≤ 3))
    (R : Multiset (ZMod n × ZMod n))
    (h : ∀ e ∈ L, ((e.1 : ZMod n), (e.2 : ZMod n)) ∈ R) :
    signedEdges n L ≤ R := by
  change ((L.map (fun e : ℤ × ℤ => ((e.1 : ZMod n), (e.2 : ZMod n))) : List _) : Multiset _) ≤ R
  apply (Multiset.le_iff_subset ?_).mpr
  · intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp he)
    exact h f hf
  · rw [Multiset.coe_nodup]
    apply hL.map_on
    intro a ha b hb he
    exact Prod.ext (smallCast_inj hn (hsmall a ha).1 (hsmall b hb).1 (congrArg Prod.fst he))
      (smallCast_inj hn (hsmall a ha).2 (hsmall b hb).2 (congrArg Prod.snd he))

private theorem firstCore_has {k d : ℕ} {a b : ℤ} (hk : k < n)
    (hd : (d = 1 ∧ k % 3 = 2) ∨ (d = 2 ∧ k % 3 ≠ 0))
    (ha : (k : ZMod n) = (a : ZMod n)) (hb : (a : ZMod n) + d = (b : ZMod n)) :
    ((a : ZMod n), (b : ZMod n)) ∈ consecutiveEdges n := by
  have h : (((k : ZMod n)), (k : ZMod n) + d) ∈ consecutiveEdges n := by
    apply consecutiveEdges_mem
    simpa only [ZMod.val_natCast_of_lt hk] using hd
  rwa [ha, hb] at h

private theorem secondCore_has (hc : Nat.Coprime 3 n) {k d : ℕ} {a b : ℤ} (hk : k < n)
    (hd : (d = 1 ∧ k % 3 = 2) ∨ (d = 2 ∧ k % 3 ≠ 0))
    (ha : 3 * (k : ZMod n) + 1 = (a : ZMod n))
    (hb : (a : ZMod n) + 3*(d : ZMod n) = (b : ZMod n)) :
    ((a : ZMod n), (b : ZMod n)) ∈ secondCoreEdges hc := by
  apply Multiset.mem_map.mpr
  refine ⟨((k : ZMod n), (k : ZMod n) + d), ?_, ?_⟩
  · apply consecutiveEdges_mem
    simpa only [ZMod.val_natCast_of_lt hk] using hd
  · simp only [Prod.map_apply, secondCoreEquiv_apply, ha, mul_add]
    congr 1
    linear_combination ha + hb

private theorem edgeDegree_signedCons (a b : ℤ) (L : List (ℤ × ℤ)) (x : ZMod n) :
    edgeDegree (signedEdges n ((a,b)::L)) x =
      (if (a : ZMod n) = x then 1 else 0) + (if (b : ZMod n) = x then 1 else 0) +
      edgeDegree (signedEdges n L) x := by
  change edgeDegree ({((a : ZMod n),(b : ZMod n))} + signedEdges n L) x = _
  rw [edgeDegree_add]
  congr 1
  unfold edgeDegree
  rw [Multiset.filter_singleton, Multiset.filter_singleton]
  split_ifs <;> simp_all

private theorem edgeDegree_signedNil (x : ZMod n) :
    edgeDegree (signedEdges n []) x = 0 := by simp [signedEdges, edgeDegree]

/-- The alternating path exchanges one incidence at old hubs zero and one. -/
theorem exists_cyclePath (hn : 35 ≤ n) (hn5 : n % 6 = 5) (hc : Nat.Coprime 3 n) :
    ∃ E O : Multiset (ZMod n × ZMod n), E ≤ secondCoreEdges hc ∧ O ≤ consecutiveEdges n ∧
      ∀ x, edgeDegree E x + (if x = 1 then 1 else 0) =
        edgeDegree O x + (if x = 0 then 1 else 0) := by
  have hnCases : n % 18 = 5 ∨ n % 18 = 11 ∨ n % 18 = 17 := by omega
  rcases hnCases with h | h | h
  · obtain ⟨t, rfl⟩ : ∃ t, n = 18*t+5 := ⟨n/18, by omega⟩
    have ht : 1 ≤ t := by omega
    have hz : 18*(t : ZMod (18*t+5))+5 = 0 := by
      exact_mod_cast (ZMod.natCast_self (18*t+5))
    let E : List (ℤ × ℤ) := [(-6,0), (-11,-5), (-12,-9), (-7,-1)]
    let O : List (ℤ × ℤ) := [(-6,-5), (-12,-11), (-9,-7), (-1,1)]
    refine ⟨signedEdges _ E, signedEdges _ O, ?_, ?_, ?_⟩
    · apply signedEdges_le hn E (by decide) (by simp [E])
      intro e he
      simp only [E, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · refine secondCore_has hc (k := 12*t+1) (d := 2) (by omega) (by omega) ?_ ?_
        · norm_num
          linear_combination 2 * hz
        · norm_num
      · refine secondCore_has hc (k := 18*t+1) (d := 2) (by omega) (by omega) ?_ ?_
        · norm_num
          linear_combination 3 * hz
        · norm_num
      · refine secondCore_has hc (k := 12*t-1) (d := 1) (by omega) (by omega) ?_ ?_
        · norm_num
          rw [Nat.cast_sub (by omega : 1 ≤ 12*t)]
          push_cast
          linear_combination 2 * hz
        · norm_num
      · refine secondCore_has hc (k := 6*t-1) (d := 2) (by omega) (by omega) ?_ ?_
        · norm_num
          rw [Nat.cast_sub (by omega : 1 ≤ 6*t)]
          push_cast
          linear_combination 1 * hz
        · norm_num
    · apply signedEdges_le hn O (by decide) (by simp [O])
      intro e he
      simp only [O, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · refine firstCore_has (k := 18*t-1) (d := 1) (by omega) (by omega) ?_ ?_
        · norm_num
          rw [Nat.cast_sub (by omega : 1 ≤ 18*t)]
          push_cast
          linear_combination 1 * hz
        · norm_num
      · refine firstCore_has (k := 18*t-7) (d := 1) (by omega) (by omega) ?_ ?_
        · norm_num
          rw [Nat.cast_sub (by omega : 7 ≤ 18*t)]
          push_cast
          linear_combination 1 * hz
        · norm_num
      · refine firstCore_has (k := 18*t-4) (d := 2) (by omega) (by omega) ?_ ?_
        · norm_num
          rw [Nat.cast_sub (by omega : 4 ≤ 18*t)]
          push_cast
          linear_combination 1 * hz
        · norm_num
      · refine firstCore_has (k := 18*t+4) (d := 2) (by omega) (by omega) ?_ ?_
        · norm_num
          linear_combination 1 * hz
        · norm_num
    · intro x
      simp only [E, O, edgeDegree_signedCons, edgeDegree_signedNil, Nat.add_zero]
      norm_num
      simp only [eq_comm (a := x)]
      ac_rfl
  · obtain ⟨t, rfl⟩ : ∃ t, n = 18*t+11 := ⟨n/18, by omega⟩
    have ht : 1 ≤ t := by omega
    have hz : 18*(t : ZMod (18*t+11))+11 = 0 := by
      exact_mod_cast (ZMod.natCast_self (18*t+11))
    let E : List (ℤ × ℤ) := [(-6,0), (-4,-1)]
    let O : List (ℤ × ℤ) := [(-6,-4), (-1,1)]
    refine ⟨signedEdges _ E, signedEdges _ O, ?_, ?_, ?_⟩
    · apply signedEdges_le hn E (by decide) (by simp [E])
      intro e he
      simp only [E, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · refine secondCore_has hc (k := 12*t+5) (d := 2) (by omega) (by omega) ?_ ?_
        · norm_num
          linear_combination 2 * hz
        · norm_num
      · refine secondCore_has hc (k := 6*t+2) (d := 1) (by omega) (by omega) ?_ ?_
        · norm_num
          linear_combination 1 * hz
        · norm_num
    · apply signedEdges_le hn O (by decide) (by simp [O])
      intro e he
      simp only [O, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · refine firstCore_has (k := 18*t+5) (d := 2) (by omega) (by omega) ?_ ?_
        · norm_num
          linear_combination 1 * hz
        · norm_num
      · refine firstCore_has (k := 18*t+10) (d := 2) (by omega) (by omega) ?_ ?_
        · norm_num
          linear_combination 1 * hz
        · norm_num
    · intro x
      simp only [E, O, edgeDegree_signedCons, edgeDegree_signedNil, Nat.add_zero]
      norm_num
      simp only [eq_comm (a := x)]
      ac_rfl
  · obtain ⟨t, rfl⟩ : ∃ t, n = 18*t+17 := ⟨n/18, by omega⟩
    have ht : 1 ≤ t := by omega
    have hz : 18*(t : ZMod (18*t+17))+17 = 0 := by
      exact_mod_cast (ZMod.natCast_self (18*t+17))
    let E : List (ℤ × ℤ) := [(0,3)]
    let O : List (ℤ × ℤ) := [(1,3)]
    refine ⟨signedEdges _ E, signedEdges _ O, ?_, ?_, ?_⟩
    · apply signedEdges_le hn E (by decide) (by simp [E])
      intro e he
      simp only [E, List.mem_cons, List.not_mem_nil, or_false] at he
      subst e
      refine secondCore_has hc (k := 12*t+11) (d := 1) (by omega) (by omega) ?_ ?_
      · norm_num
        linear_combination 2 * hz
      · norm_num
    · apply signedEdges_le hn O (by decide) (by simp [O])
      intro e he
      simp only [O, List.mem_cons, List.not_mem_nil, or_false] at he
      subst e
      refine firstCore_has (k := 1) (d := 2) (by omega) (by omega) ?_ ?_
      · norm_num
      · norm_num
    · intro x
      simp only [E, O, edgeDegree_signedCons, edgeDegree_signedNil, Nat.add_zero]
      norm_num
      simp only [eq_comm (a := x)]
      ac_rfl

#print axioms exists_cyclePath

end SarvateZhang
