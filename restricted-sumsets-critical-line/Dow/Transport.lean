module

public import Dow.Basic

@[expose] public section

/-! Counting translated endpoints, with the off-diagonal saving at each end. -/
open Finset
namespace Dow

variable {G : Type*}

/-- Exchange the order of counting two finite fibers. -/
private lemma exchange (S T : Finset G) (R : G → G → Prop) [DecidableRel R]
    {b : ℕ} (hb : ∀ x ∈ T, #(S.filter (fun i => R i x)) ≤ b) :
    ∑ i ∈ S, #(T.filter (R i)) ≤ #T * b := by
  simp only [Finset.card_filter] at *
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum hb).trans_eq (by simp)

variable [DecidableEq G]

/-- A pool of the q smallest multiplicities, without fixing a tie-break. -/
lemma smallest_pool (D : Finset G) (e : G → ℕ) (q : ℕ) (hq : q ≤ #D) :
    ∃ P ⊆ D, #P = q ∧ ∀ j ∈ D \ P, ∀ a ∈ P, e a ≤ e j := by
  induction q with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ q ih =>
    obtain ⟨P,hP,hc,he⟩ := ih (by omega)
    have hn : (D \ P).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hP]
      omega
    obtain ⟨a,ha,ham⟩ := exists_min_image _ e hn
    obtain ⟨had,hap⟩ := mem_sdiff.mp ha
    refine ⟨insert a P, insert_subset had hP, by rw [card_insert_of_notMem hap, hc], ?_⟩
    intro j hj b hb
    have hj' : j ∈ D \ P :=
      mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1, fun h =>
        (mem_sdiff.mp hj).2 (mem_insert_of_mem h)⟩
    rcases mem_insert.mp hb with rfl | hb
    · exact ham _ hj'
    · exact he j hj' b hb

private lemma without_one {S D : Finset G} {a : G} {r : ℕ}
    (hs : S ⊆ D) (ha : a ∈ D) (hna : a ∉ S) (hd : #D ≤ r) : #S ≤ r-1 := by
  have h := card_le_card (insert_subset ha hs)
  rw [card_insert_of_notMem hna] at h
  omega

variable [AddCommGroup G]
variable {X Y D S : Finset G} {r h q : ℕ}

/-- The diagonal deficit counts overlaps at the same second endpoint. -/
theorem diagonal_deficit (hd : Degree X Y D r) {j : G} (hj : j ∈ D)
    (hs : S ⊆ D) (hn : j ∉ S) :
    ∑ a ∈ S, (#(fiber X Y j) - loss (fiber X Y j) (j - a)) ≤
      (r-1) * #(fiber X Y j) := by
  let E := fiber X Y j
  have he (a : G) : #E - loss E (j-a) = #(E.filter fun x => x-j+a ∈ E) := by
    rw [← loss_neg, loss, neg_sub]
    have h1 : (E.filter fun x => x + (a-j) ∉ E) =
        E.filter (fun x => x-j+a ∉ E) := by
      ext x
      rw [mem_filter, mem_filter, show x + (a-j) = x-j+a by abel]
    rw [h1]
    have hc := E.card_filter_add_card_filter_not (fun x => x-j+a ∈ E)
    omega
  change ∑ a ∈ S, (#E - loss E (j-a)) ≤ (r-1) * #E
  simp_rw [he]
  rw [mul_comm]
  refine exchange S E (fun a x => x-j+a ∈ E) ?_
  intro x hx
  have hx' := mem_filter.mp hx
  refine without_one (D := D.filter fun i => x-j+i ∈ X) (a := j) ?_
    (mem_filter.mpr ⟨hj, by simpa using hx'.1⟩) ?_ (hd.col _ hx'.2)
  · intro a ha
    exact mem_filter.mpr ⟨hs (mem_filter.mp ha).1, (mem_filter.mp (mem_filter.mp ha).2).1⟩
  · exact fun ha => hn (mem_filter.mp ha).1

variable [Fintype G]

private lemma cover_charges (X Y : Finset G) (t u i : G) :
    loss (fiber X Y i) (t-u) ≤
      #((holes X Y t).filter fun z => z-(t-u) ∈ fiber X Y i) +
      #((fiber X Y u).filter fun z => z-i ∈ Y) +
      #((holes X Y u).filter fun z => z-t+i ∈ fiber X Y i) +
      #((fiber X Y t).filter fun z => z-t+i ∈ X) := by
  let A := (holes X Y t).filter fun z => z-(t-u) ∈ fiber X Y i
  let B := (fiber X Y u).filter fun z => z-i ∈ Y
  let C := (holes X Y u).filter fun z => z-t+i ∈ fiber X Y i
  let F := (fiber X Y t).filter fun z => z-t+i ∈ X
  let f := fun z => z-(t-u)
  let g := fun z => z-t+i
  have hs : ((fiber X Y i).filter fun x => x+(t-u) ∉ fiber X Y i) ⊆
      A.image f ∪ B ∪ C.image g ∪ F.image g := by
    intro x hx
    obtain ⟨hxi,hout⟩ := mem_filter.mp hx
    obtain ⟨hxX,hyY⟩ := mem_filter.mp hxi
    simp only [mem_union]
    have hy : x-i+t-u = x+(t-u)-i := by abel
    by_cases h : x+(t-u) ∈ X
    · have hn : x-i+t-u ∉ Y := by
        rw [hy]
        exact fun h' => hout (mem_filter.mpr ⟨h,h'⟩)
      by_cases hz : x-i+t ∈ X
      · right
        refine mem_image.mpr ⟨x-i+t, mem_filter.mpr ⟨mem_filter.mpr ⟨hz, ?_⟩, ?_⟩, ?_⟩
        · simpa using hyY
        · simpa using hxX
        · simp [g]
      · left; right
        refine mem_image.mpr ⟨x-i+t, mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
        · exact mem_filter.mpr ⟨mem_compl.mpr hz, mem_compl.mpr hn⟩
        · simpa using hxi
        · simp [g]
    · left; left
      by_cases hz : x-u ∈ Y
      · exact Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨hxX,hz⟩,hyY⟩)
      · left
        refine mem_image.mpr ⟨x+(t-u), mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
        · refine mem_filter.mpr ⟨mem_compl.mpr h, mem_compl.mpr ?_⟩
          rwa [show x+(t-u)-t = x-u by abel]
        · simpa using hxi
        · simp [f]
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans
        (Nat.add_le_add card_image_le le_rfl)) card_image_le)) card_image_le))

/-- Transport along a difference of two labels. Excluding both labels gives
the saving of one in each of the two non-hole fibers. -/
theorem transport (hd : Degree X Y D r) (hg : Fintype.card G ≤ #X + #Y + h)
    {t u : G} (ht : t ∈ D) (hu : u ∈ D) (hs : S ⊆ D) (hnt : t ∉ S) (hnu : u ∉ S) :
    ∑ i ∈ S, loss (fiber X Y i) (t-u) ≤
      (2*r-1) * (#(fiber X Y t) + #(fiber X Y u)) + 2*r*h := by
  have A := exchange S (holes X Y t) (fun i z => z-(t-u) ∈ fiber X Y i) (b := r) (by
    intro z _
    by_cases hx : z-(t-u) ∈ X
    · apply le_trans _ (hd.row _ hx)
      exact card_le_card fun i hi =>
        mem_filter.mpr ⟨hs (mem_filter.mp hi).1, (mem_filter.mp (mem_filter.mp hi).2).2⟩
    · simp [fiber,hx])
  have B := exchange S (fiber X Y u) (fun i z => z-i ∈ Y) (b := r-1) (by
    intro z hz
    refine without_one (a := u) ?_ (mem_filter.mpr ⟨hu,(mem_filter.mp hz).2⟩) ?_
      (hd.row z (mem_filter.mp hz).1)
    · exact fun i hi => mem_filter.mpr ⟨hs (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
    · exact fun hi => hnu (mem_filter.mp hi).1)
  have C := exchange S (holes X Y u) (fun i z => z-t+i ∈ fiber X Y i) (b := r) (by
    intro z _
    by_cases hy : z-t ∈ Y
    · apply le_trans _ (hd.col _ hy)
      exact card_le_card fun i hi =>
        mem_filter.mpr ⟨hs (mem_filter.mp hi).1, (mem_filter.mp (mem_filter.mp hi).2).1⟩
    · simp [fiber,hy])
  have F := exchange S (fiber X Y t) (fun i z => z-t+i ∈ X) (b := r-1) (by
    intro z hz
    refine without_one (a := t) ?_ (mem_filter.mpr ⟨ht,by simpa using (mem_filter.mp hz).1⟩) ?_
      (hd.col (z-t) (mem_filter.mp hz).2)
    · exact fun i hi => mem_filter.mpr ⟨hs (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
    · exact fun hi => hnt (mem_filter.mp hi).1)
  apply le_trans (sum_le_sum (s := S) (fun i _ => cover_charges X Y t u i))
  simp only [sum_add_distrib]
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (A.trans (Nat.mul_le_mul_right r (holes_card_le hg t))) B)
    (C.trans (Nat.mul_le_mul_right r (holes_card_le hg u)))) F).trans ?_
  rw [show 2*r-1 = r+(r-1) by omega]
  exact le_of_eq (by ring)

/-- Choose the least-deficit anchor for each surviving label independently.
The column estimate can then be summed on any induced subfamily. -/
theorem anchors (hd : Degree X Y D r) (hg : Fintype.card G ≤ #X + #Y + h) (hq : 0 < q) :
    ∃ P ⊆ D, #P ≤ q ∧ ∃ a : G → G, ∀ j ∈ D \ P, a j ∈ P ∧
      #(fiber X Y (a j)) ≤ #(fiber X Y j) ∧
      q * (#(fiber X Y j) - loss (fiber X Y j) (j - a j)) ≤ (r-1) * #(fiber X Y j) ∧
      ∑ i ∈ (D \ P).erase j, loss (fiber X Y i) (j - a j) ≤
        (4*r-2) * #(fiber X Y j) + 2*r*h := by
  by_cases hD : #D ≤ q
  · exact ⟨D, Subset.rfl, hD, id, by simp⟩
  obtain ⟨P,hP,hc,he⟩ := smallest_pool D (fun i => #(fiber X Y i)) q (by omega)
  have hn : P.Nonempty := card_pos.mp (hc.symm ▸ hq)
  let cost := fun j a => #(fiber X Y j) - loss (fiber X Y j) (j-a)
  choose a ha hm using fun j => exists_min_image P (cost j) hn
  refine ⟨P, hP, hc.le, a, ?_⟩
  intro j hj
  have he' := he j hj (a j) (ha j)
  obtain ⟨hjd,hjp⟩ := mem_sdiff.mp hj
  refine ⟨ha j, he', ?_, ?_⟩
  · have hmin : ∑ _i ∈ P, cost j (a j) ≤ ∑ i ∈ P, cost j i :=
      sum_le_sum (hm j)
    rw [sum_const, smul_eq_mul, hc] at hmin
    exact hmin.trans (diagonal_deficit hd hjd hP hjp)
  · have hs : (D \ P).erase j ⊆ D := (erase_subset _ _).trans sdiff_subset
    have hna : a j ∉ (D \ P).erase j :=
      fun h' => (mem_sdiff.mp (mem_erase.mp h').2).2 (ha j)
    apply le_trans (transport hd hg hjd (hP (ha j)) hs (notMem_erase _ _) hna)
    rw [show 4*r-2 = (2*r-1)*2 by omega, mul_assoc (2*r-1) 2 (#(fiber X Y j)), two_mul (#(fiber X Y j))]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left he' _)) _

end Dow
