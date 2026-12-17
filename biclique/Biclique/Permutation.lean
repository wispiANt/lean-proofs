module
public import Biclique.Defs
@[expose] public section
namespace Biclique.Permutation
open Finset
open scoped Classical
variable {Ω I : Type}

noncomputable def avoid (W : Finset Ω) (E : I → Finset Ω) (S : Finset I) :=
  W \ S.biUnion E

@[simp] theorem mem_avoid {W : Finset Ω} {E : I → Finset Ω} {S : Finset I} {x : Ω} :
    x ∈ avoid W E S ↔ x ∈ W ∧ ∀ i ∈ S, x ∉ E i := by simp [avoid]

/-- Removing the neighbors costs at most the sum of their conditional counts. -/
theorem cost (W : Finset Ω) (E : I → Finset Ω) {S T : Finset I} (_h : T ⊆ S) :
    (avoid W E T).card ≤ (avoid W E S).card +
      ∑ j ∈ S \ T, (E j ∩ avoid W E T).card := by
  have sub : avoid W E T ⊆ avoid W E S ∪
      (S \ T).biUnion (fun j => E j ∩ avoid W E T) := by
    intro x hx
    obtain ⟨hw, ht⟩ := mem_avoid.mp hx
    by_cases hs : ∀ i ∈ S, x ∉ E i
    · exact mem_union_left _ (mem_avoid.mpr ⟨hw, hs⟩)
    push Not at hs
    obtain ⟨i, hi, he⟩ := hs
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨i, mem_sdiff.mpr ⟨hi, fun a => ht i a he⟩, mem_inter.mpr ⟨he,hx⟩⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))

/-- Finite lopsided conditional bound. All counts use the same ambient sample space.
The neighborhood budget can be checked on arbitrary subfamilies. -/
theorem conditional (W : Finset Ω) (E : I → Finset Ω) (N : I → I → Prop) (p : I → ℝ)
    (pos : ∀ i, 0 ≤ p i)
    (lop : ∀ i (T : Finset I), i ∉ T → (∀ j ∈ T, ¬ N i j) →
      ((E i ∩ avoid W E T).card : ℝ) ≤ p i * (avoid W E T).card)
    (budget : ∀ i (U : Finset I), (∀ j ∈ U, N i j) → ∑ j ∈ U, p j ≤ 1/4)
    (S : Finset I) (i : I) (hi : i ∉ S) :
    ((E i ∩ avoid W E S).card : ℝ) ≤ 2*p i * (avoid W E S).card := by
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    let T := S.filter fun j => ¬ N i j
    have sub : T ⊆ S := filter_subset _ _
    have l := lop i T (fun a => hi (sub a)) fun j hj => (mem_filter.mp hj).2
    have m : E i ∩ avoid W E S ⊆ E i ∩ avoid W E T := by
      intro x hx
      simp only [mem_inter, mem_avoid] at *
      exact ⟨hx.1,hx.2.1,fun j hj => hx.2.2 j (sub hj)⟩
    have half : ((avoid W E T).card : ℝ) ≤ 2*(avoid W E S).card := by
      by_cases eq : T = S
      · rw [eq]; linarith [Nat.cast_nonneg (α := ℝ) (avoid W E S).card]
      have neigh : ∀ j ∈ S \ T, N i j := by
        intro j hj
        exact by_contra fun h => (mem_sdiff.mp hj).2
          (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,h⟩)
      have c := Nat.cast_le (α := ℝ) |>.mpr (cost W E sub)
      rw [Nat.cast_add, Nat.cast_sum] at c
      have b : (∑ j ∈ S \ T, ((E j ∩ avoid W E T).card : ℝ)) ≤
          ∑ j ∈ S \ T, 2*p j * (avoid W E T).card :=
        sum_le_sum fun j hj => ih T (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
          j (mem_sdiff.mp hj).2
      rw [← sum_mul, ← mul_sum] at b
      have u := mul_le_mul_of_nonneg_right (budget i _ neigh)
        (Nat.cast_nonneg (α := ℝ) (avoid W E T).card)
      linarith only [u,b,c]
    refine (Nat.cast_le.mpr (card_le_card m)).trans (l.trans ?_)
    exact (mul_le_mul_of_nonneg_left half (pos i)).trans_eq (by ring)

/-- Positive probability of avoiding all listed events. -/
theorem lopsided (W : Finset Ω) (E : I → Finset Ω) (N : I → I → Prop) (p : I → ℝ)
    (hw : W.Nonempty) (pos : ∀ i, 0 ≤ p i) (small : ∀ i, 2*p i < 1)
    (lop : ∀ i (T : Finset I), i ∉ T → (∀ j ∈ T, ¬ N i j) →
      ((E i ∩ avoid W E T).card : ℝ) ≤ p i * (avoid W E T).card)
    (budget : ∀ i (U : Finset I), (∀ j ∈ U, N i j) → ∑ j ∈ U, p j ≤ 1/4)
    (S : Finset I) : (avoid W E S).Nonempty := by
  induction S using Finset.induction_on with
  | empty => simpa [avoid] using hw
  | @insert i S hi ih =>
    have h := conditional W E N p pos lop budget S i hi
    have a : (0:ℝ) < (avoid W E S).card := by exact_mod_cast card_pos.mpr ih
    have b := mul_lt_mul_of_pos_right (small i) a
    by_contra hn
    have sub : avoid W E S ⊆ E i ∩ avoid W E S := by
      intro x hx
      refine mem_inter.mpr ⟨?_, hx⟩
      by_contra g
      exact hn ⟨x, by simp [mem_avoid.mp hx, g]; exact (mem_avoid.mp hx).2⟩
    linarith [Nat.cast_le (α := ℝ) |>.mpr (card_le_card sub)]

section Marking
variable {V G : Type}

/-- Mark both large board masses and large incident group masses. -/
theorem mark (X : Finset V) (Y : Finset G) (F : V → ℝ) (H : V → G → ℝ)
    (C η : ℝ) (total : ℝ) (hc : 0 ≤ C)
    (nn : ∀ v ∈ X, 0 ≤ F v) (hn : ∀ v ∈ X, ∀ g ∈ Y, 0 ≤ H v g)
    (cost : ∑ v ∈ X, F v ≤ total)
    (width : ∀ v ∈ X, ∑ g ∈ Y, H v g ≤ C * F v) :
    let M := X.filter fun v => η ≤ F v
    let L := Y.filter fun g => η ≤ ∑ v ∈ X, H v g
    ((M.card + L.card : ℕ) : ℝ) * η ≤ (1+C) * total := by
  intro M L
  have a : (M.card : ℝ) * η ≤ total := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum (fun v hv => (mem_filter.mp hv).2 : ∀ v ∈ M, η ≤ F v)).trans
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ X) fun v hv _ => nn v hv).trans cost)
  have b : (L.card : ℝ) * η ≤ C * total := by
    calc
      _ = ∑ _g ∈ L, η := by simp
      _ ≤ ∑ g ∈ L, ∑ v ∈ X, H v g := sum_le_sum fun g hg => (mem_filter.mp hg).2
      _ ≤ ∑ g ∈ Y, ∑ v ∈ X, H v g :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ Y) fun g hg _ =>
          sum_nonneg fun v hv => hn v hv g hg
      _ = ∑ v ∈ X, ∑ g ∈ Y, H v g := sum_comm
      _ ≤ ∑ v ∈ X, C * F v := sum_le_sum width
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left cost hc
  rw [Nat.cast_add,add_mul,add_mul,one_mul]
  exact add_le_add a b

/-- A choice on a subset, indexed by assigned boards and used groups. -/
def Placed (ok : V → Finset G → Prop) (T : Finset V) (U : Finset G) : Prop :=
  ∃ m : V → Finset G, (∀ v ∈ T, ok v (m v)) ∧
    (∀ v ∈ T, ∀ w ∈ T, v ≠ w → Disjoint (m v) (m w)) ∧ T.biUnion m = U

variable {ok : V → Finset G → Prop} {T : Finset V} {U : Finset G} {C : ℕ}

theorem Placed.size (h : Placed ok T U)
    (width : ∀ v m, ok v m → m.card ≤ C) : U.card ≤ T.card*C := by
  obtain ⟨m,hm,_,rfl⟩ := h
  exact card_biUnion_le.trans ((sum_le_sum
    (fun v hv => width v _ (hm v hv))).trans_eq (by simp))

theorem Placed.add (h : Placed ok T U) {v : V} {a : Finset G}
    (hv : v ∉ T) (ha : ok v a) (hd : Disjoint a U) :
    Placed ok (insert v T) (a ∪ U) := by
  obtain ⟨m,hm,hp,rfl⟩ := h
  let n := Function.update m v a
  have e : n v = a := Function.update_self _ _ _
  have old (w : V) (hw : w ∈ T) : n w = m w :=
    Function.update_of_ne (show w ≠ v from fun h => hv (h ▸ hw)) _ _
  have d (w : V) (hw : w ∈ T) : Disjoint a (m w) :=
    hd.mono_right (fun x hx => mem_biUnion.mpr ⟨w,hw,hx⟩)
  refine ⟨n,?_,?_,?_⟩
  · intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · rwa [e]
    · rw [old w hw]; exact hm w hw
  · intro w hw z hz hne
    rcases mem_insert.mp hw with rfl|hw1 <;> rcases mem_insert.mp hz with rfl|hz
    · exact (hne rfl).elim
    · rw [e,old z hz]; exact d z hz
    · rw [e,old w hw1]; exact (d w hw1).symm
    · rw [old w hw1,old z hz]; exact hp w hw1 z hz hne
  · rw [biUnion_insert,e,biUnion_congr rfl old]

/-- Place all marked boards and then all remaining marked groups. The board
with insufficient slack (if any) gets first choice. -/
theorem greedy (M : Finset V) (L : Finset G) (fresh : Finset V)
    (width : ∀ v m, ok v m → m.card ≤ C)
    (many : M.card + L.card ≤ fresh.card)
    (exceptional : V → Prop) (one : ∀ v ∈ M, ∀ w ∈ M, exceptional v → exceptional w → v = w)
    (first : ∀ v ∈ M, exceptional v → ∃ a, ok v a)
    (board : ∀ v ∈ M, ¬ exceptional v → ∀ U : Finset G, U.card ≤ (M.card+L.card)*C →
      ∃ a, ok v a ∧ Disjoint a U)
    (group : ∀ v ∈ fresh, ∀ g ∈ L, ∀ U : Finset G, U.card ≤ (M.card+L.card)*C → g ∉ U →
      ∃ a, ok v a ∧ Disjoint a U ∧ g ∈ a) :
    ∃ T U, Placed ok T U ∧ M ⊆ T ∧ T ⊆ M ∪ fresh ∧ L ⊆ U ∧ T.card ≤ M.card+L.card := by
  have empty : Placed ok ∅ ∅ := ⟨fun _ => ∅,by simp⟩
  obtain ⟨E,U,he,hu,hex⟩ : ∃ E U, E ⊆ M ∧ Placed ok E U ∧
      ∀ v ∈ M, exceptional v → v ∈ E := by
    by_cases h : ∃ v ∈ M, exceptional v
    · obtain ⟨v,hv,h⟩ := h
      obtain ⟨a,ha⟩ := first v hv h
      exact ⟨insert v ∅,a ∪ ∅,by simp [hv],empty.add (by simp) ha (by simp),
        fun w hw hw' => by simp [one w hw v hv hw' h]⟩
    · exact ⟨∅,∅,empty_subset _,empty,fun v hv e => (h ⟨v,hv,e⟩).elim⟩
  have fill (S : Finset V) (hs : S ⊆ M \ E) : ∃ Z, Placed ok (S ∪ E) Z := by
    induction S using Finset.induction_on with
    | empty => exact ⟨U,by simpa using hu⟩
    | @insert v S hv ih =>
      have vs := mem_sdiff.mp (hs (mem_insert_self _ _))
      have sub : S ⊆ M \ E := fun _ h => hs (mem_insert_of_mem h)
      obtain ⟨Z,hz⟩ := ih sub
      have t : S ∪ E ⊆ M := union_subset (sub.trans sdiff_subset) he
      obtain ⟨a,ha,hd⟩ := board v vs.1 (fun h => vs.2 (hex v vs.1 h)) Z
        ((hz.size width).trans (Nat.mul_le_mul_right _ ((card_le_card t).trans (by omega))))
      rw [insert_union]
      exact ⟨_,hz.add (by simp [hv,vs.2]) ha hd⟩
  obtain ⟨Z,hz⟩ := fill _ (Subset.refl _)
  rw [sdiff_union_of_subset he] at hz
  suffices ∀ S : Finset G, S ⊆ L →
      ∃ T U, Placed ok T U ∧ M ⊆ T ∧ T ⊆ M ∪ fresh ∧ S ⊆ U ∧ T.card ≤ M.card+S.card from
    this L (Subset.refl _)
  intro S hs
  induction S using Finset.induction_on with
  | empty => exact ⟨M,Z,hz,Subset.refl _,subset_union_left,empty_subset _,by simp⟩
  | @insert g S hg ih =>
    obtain ⟨T,W,hw,mt,tm,sw,c⟩ := ih fun _ h => hs (mem_insert_of_mem h)
    rw [card_insert_of_notMem hg]
    by_cases gw : g ∈ W
    · exact ⟨T,W,hw,mt,tm,insert_subset gw sw,by omega⟩
    have lt := card_le_card hs
    rw [card_insert_of_notMem hg] at lt
    obtain ⟨v,hv,vt⟩ := exists_mem_notMem_of_card_lt_card (show T.card < fresh.card by omega)
    obtain ⟨a,ha,hd,ga⟩ := group v hv g (hs (mem_insert_self _ _)) W
      ((hw.size width).trans (Nat.mul_le_mul_right _ (by omega))) gw
    exact ⟨_,_, hw.add vt ha hd,mt.trans (subset_insert _ _),
      insert_subset (mem_union_right _ hv) tm,
      insert_subset (mem_union_left _ ga) (sw.trans subset_union_right),
      by rw [card_insert_of_notMem vt]; omega⟩
end Marking
end Biclique.Permutation
