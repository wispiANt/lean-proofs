module
public import EK.Saturation
@[expose] public section

open Finset
namespace EK
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {P : Blocks V r} {F : Finset (Finset V)}

/-! Section 4. Work with cardinalities on the uniform slice. In particular,
a point of the sample is a subset, not a uniformly chosen count vector. -/

/-- The actual disjoint witnesses (with their original types) respect
the capacity of each block of their common container. -/
theorem demand_le_count {k : ℕ} {X : Finset V} (f : Fin k → Finset V)
    (hd : Pairwise (fun a b => Disjoint (f a) (f b)))
    (hf : ∀ a, f a ⊆ X) (i : Fin r) : demand P i k f ≤ count P X i := by
  induction k generalizing X with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hs : ∀ a : Fin k, f a.succ ⊆ X \ f 0 := by
      intro a x hx
      exact mem_sdiff.mpr ⟨hf _ hx,disjoint_left.mp (hd (Fin.succ_ne_zero a)) hx⟩
    have ht := ih (fun a => f a.succ) (fun _ _ h => hd ((Fin.succ_injective _).ne h)) hs
    have he : f 0 ∪ (X \ f 0) = X := by
      ext x
      have h : x ∈ f 0 → x ∈ X := fun hx => hf _ hx
      simp only [mem_union,mem_sdiff]
      tauto
    have hc := count_union (P := P) (A := f 0) (B := X \ f 0) sdiff_disjoint.symm i
    rw [he] at hc
    rw [demand,hc]
    exact Nat.add_le_add_left ht _

open scoped Classical in
/-- All samples whose floor sum is below r for some omitted type. The
distinguished block contributes zero because the sample avoids it. -/
noncomputable def forced (P : Blocks V r) (j : Fin r) (H : Finset (Finset V)) :=
  (slice P j).filter fun X => ∃ Y ∈ H,
    total r (fun i => count P X i / (count P Y i + 1)) < r

/-- Every packing spends at least r units against every bad one-point base.
The distinguished block supplies the singletons but cannot discharge any
of the r excess requirements. -/
theorem Valid.fit_budget (hv : Valid P F) {j : Fin r} {X Y : Finset V}
    (hx : FitsOne P F j X) (hy : Y ∈ badOne P F j) :
    r ≤ total r (fun i => count P X i / (count P Y i + 1)) := by
  obtain ⟨x,hxj,hm⟩ := (mem_filter.mp hy).2
  obtain ⟨f,hf,hd,hs⟩ := hx
  let y := fun i => if i = j then (P.B j).card else count P Y i
  have hgt (a) : ∃ i, y i < count P (f a) i := by
    by_contra! hn
    apply hm
    apply hv.count_up (hf a)
    intro i
    by_cases h : i = j
    · subst i
      rw [(hs a).2]
      exact card_pos.mpr ⟨x,mem_inter.mpr ⟨mem_insert_self _ _,hxj⟩⟩
    · have hu : count P (f a) i ≤ count P Y i := by simpa [y,h] using hn i
      exact hu.trans (card_le_card (inter_subset_inter (subset_insert _ _) (Subset.refl _)))
  have hb := floor_budget (P := P) y (count P (X ∪ P.B j)) f hgt
    (demand_le_count f hd (fun a => (hs a).1))
  refine hb.trans (total_mono ?_)
  intro i
  by_cases h : i = j
  · subst i
    have hle : count P (X ∪ P.B j) j ≤ (P.B j).card := card_le_card inter_subset_right
    have hlt : count P (X ∪ P.B j) j < y j + 1 := by simpa [y] using Nat.lt_succ_of_le hle
    rw [Nat.div_eq_of_lt hlt]
    exact Nat.zero_le _
  · have he : count P (X ∪ P.B j) i = count P X i := by
      unfold count
      rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp (P.sep (Ne.symm h)),
        union_empty]
    simp [he,y,h]

theorem Valid.forced_subset (hv : Valid P F) (j : Fin r) :
    forced P j (badOne P F j) ⊆ failures P F j := by
  classical
  intro X hx
  obtain ⟨hs,Y,hy,hlt⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hs,fun h => hlt.not_ge (hv.fit_budget h hy)⟩

/-- Replace the floor inequality by coordinatewise upper budgets. -/
theorem mem_forced_of_budget {j : Fin r} {X Y : Finset V} {H : Finset (Finset V)}
    (hx : X ∈ slice P j) (hy : Y ∈ H) (b : Fin r → ℕ) (hb : total r b < r)
    (hc : ∀ i, count P X i < (b i + 1) * (count P Y i + 1)) :
    X ∈ forced P j H := by
  refine mem_filter.mpr ⟨hx,Y,hy,lt_of_le_of_lt (total_mono ?_) hb⟩
  intro i
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (hc i))

theorem subset_forced {j : Fin r} {H : Finset (Finset V)} (hs : H ⊆ slice P j) :
    H ⊆ forced P j H := by
  intro Y hy
  refine mem_forced_of_budget (hs hy) hy (fun _ => 0) ?_ ?_
  · rw [total_zero]
    exact Nat.zero_le j.val |>.trans_lt j.isLt
  · intro i
    simp

theorem Valid.bad_subset_failures (hv : Valid P F) (j : Fin r) :
    badOne P F j ⊆ failures P F j :=
  (subset_forced (show badOne P F j ⊆ slice P j from filter_subset _ _)).trans
    (hv.forced_subset j)

/-- The zero-probability endpoint needs no division by a failure count. -/
theorem Valid.no_bad_of_no_failures (hv : Valid P F) {j : Fin r}
    (h : (failures P F j).card = 0) : (badOne P F j).card = 0 :=
  Nat.eq_zero_of_le_zero ((card_le_card (hv.bad_subset_failures j)).trans h.le)

omit [Fintype V] in
/-- Replace the part of a sample in W by any member of C. Keep the erased
part as a second output for injectivity. This gives a relative count bound
even if the family of original samples or the failure event is empty. -/
theorem replacement_bound {A C D : Finset (Finset V)} (W : Finset V)
    (hs : ∀ X ∈ C, X ⊆ W)
    (hd : ∀ X ∈ C, ∀ Y ∈ A, X ∪ (Y \ W) ∈ D) :
    C.card * A.card ≤ D.card * (A.image (fun Y => Y ∩ W)).card := by
  rw [← card_product,← card_product]
  let f := fun p : Finset V × Finset V => (p.1 ∪ (p.2 \ W),p.2 ∩ W)
  apply card_le_card_of_injOn f
  · rintro ⟨X,Y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    exact mem_product.mpr ⟨hd X hx Y hy,mem_image.mpr ⟨Y,hy,rfl⟩⟩
  · rintro ⟨X,Y⟩ h ⟨U,Z⟩ k e
    have hx := hs X (mem_product.mp h).1
    have hu := hs U (mem_product.mp k).1
    have h₁ : X ∪ (Y \ W) = U ∪ (Z \ W) := congrArg Prod.fst e
    have h₂ : Y ∩ W = Z ∩ W := congrArg Prod.snd e
    have aux (x : V) : (x ∈ X ↔ x ∈ U) ∧ (x ∈ Y ↔ x ∈ Z) := by
      have a := Finset.ext_iff.mp h₁ x
      have b := Finset.ext_iff.mp h₂ x
      have c : x ∈ X → x ∈ W := fun h => hx h
      have d : x ∈ U → x ∈ W := fun h => hu h
      simp only [mem_union,mem_sdiff,mem_inter] at a b
      tauto
    exact Prod.ext (Finset.ext fun x => (aux x).1) (Finset.ext fun x => (aux x).2)

/-- All replacements in the special coordinates force failure. On the
untouched blocks the original counts themselves supply a zero budget. -/
theorem replacement_forced {j : Fin r} {X Y : Finset V} {H : Finset (Finset V)}
    (S : Finset (Fin r)) (hj : j ∉ S) (hy : Y ∈ H) (hs : H ⊆ slice P j)
    (hc : X ⊆ S.biUnion P.B) (b : Fin r → ℕ) (hb : total r b < r)
    (hfit : ∀ i ∈ S, count P X i < (b i + 1) * (count P Y i + 1)) :
    X ∪ (Y \ S.biUnion P.B) ∈ forced P j H := by
  let W := S.biUnion P.B
  have hdis (i : Fin r) (hi : i ∉ S) : Disjoint X (P.B i) := by
    apply disjoint_left.mpr
    intro x h hx'
    obtain ⟨k,hk,hxk⟩ := mem_biUnion.mp (hc h)
    exact disjoint_left.mp (P.sep (show k ≠ i from fun e => hi (e ▸ hk))) hxk hx'
  have hm : X ∪ (Y \ W) ∈ slice P j := mem_slice.mpr (disjoint_union_left.mpr
    ⟨hdis j hj,(mem_slice.mp (hs hy)).mono_left sdiff_subset⟩)
  apply mem_forced_of_budget hm hy b hb
  intro i
  have hd : Disjoint X (Y \ W) := sdiff_disjoint.symm.mono_left (hc)
  rw [count_union hd]
  by_cases hi : i ∈ S
  · have hw : P.B i ⊆ W := fun x h => mem_biUnion.mpr ⟨i,hi,h⟩
    have he : count P (Y \ W) i = 0 := by
      simp [count,disjoint_iff_inter_eq_empty.mp (sdiff_disjoint.mono_right hw)]
    rw [he,Nat.add_zero]
    exact hfit i hi
  · have he : count P X i = 0 := by simp [count,disjoint_iff_inter_eq_empty.mp (hdis i hi)]
    have hle : count P (Y \ W) i ≤ count P Y i :=
      card_le_card (inter_subset_inter sdiff_subset (Subset.refl _))
    rw [he,Nat.zero_add,Nat.succ_mul]
    omega

/-- Cardinality version of Section 4, (1). S specifies the coordinates
whose exact values are fixed on the fiber A. For C take all replacements
below the allowed cutoffs. The denominator is the count of these replacements.
The image on the right can only be smaller than the whole exact-value layer. -/
theorem fiber_bound {j : Fin r} {A C H : Finset (Finset V)} (S : Finset (Fin r))
    (hj : j ∉ S) (ha : A ⊆ H) (hs : H ⊆ slice P j)
    (hc : ∀ X ∈ C, X ⊆ S.biUnion P.B) (b : Fin r → ℕ) (hb : total r b < r)
    (hfit : ∀ X ∈ C, ∀ Y ∈ A, ∀ i ∈ S, count P X i < (b i + 1) * (count P Y i + 1)) :
    C.card * A.card ≤ (forced P j H).card * (A.image (fun Y => Y ∩ S.biUnion P.B)).card := by
  apply replacement_bound _ hc
  intro X hx Y hy
  exact replacement_forced S hj (ha hy) hs (hc X hx) b hb (hfit X hx Y hy)

/-- Deterministic part of Section 4, (2). The replacement family may
include free ordinary blocks with budget one per block. Distinct projections
off S each contribute a disjoint copy of C. No common completion is needed. -/
theorem projection_bound {j : Fin r} {A C H : Finset (Finset V)} (S : Finset (Fin r))
    (hj : j ∉ S) (ha : A ⊆ H) (hs : H ⊆ slice P j)
    (hc : ∀ X ∈ C, X ⊆ S.biUnion P.B) (b : Fin r → ℕ) (hb : total r b < r)
    (hfit : ∀ X ∈ C, ∀ Y ∈ A, ∀ i ∈ S, count P X i < (b i + 1) * (count P Y i + 1)) :
    C.card * (A.image (fun Y => Y \ S.biUnion P.B)).card ≤ (forced P j H).card := by
  let W := S.biUnion P.B
  let U := A.image (fun Y => Y \ W)
  have hmem : ∀ X ∈ C, ∀ Z ∈ U, X ∪ (Z \ W) ∈ forced P j H := by
    intro X hx Z hz
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hz
    rw [sdiff_eq_self_of_disjoint sdiff_disjoint]
    exact replacement_forced S hj (ha hy) hs (hc X hx) b hb (hfit X hx Y hy)
  have hu : U.image (fun Z => Z ∩ W) ⊆ {∅} := by
    intro T ht
    obtain ⟨Z,hz,rfl⟩ := mem_image.mp ht
    obtain ⟨Y,_,rfl⟩ := mem_image.mp hz
    exact mem_singleton.mpr (disjoint_iff_inter_eq_empty.mp sdiff_disjoint)
  have h := (replacement_bound W hc hmem).trans (Nat.mul_le_mul_left _ (card_le_card hu))
  rw [card_singleton,Nat.mul_one] at h
  exact h

/-- Pure expansion statement sufficient for the packing estimate. Its input
is an arbitrary subset of the zero slice. No witnesses or validity hypotheses
occur in the expansion problem. -/
def ExpansionLimit : Prop :=
  ∃ K R : ℕ, ∀ k ≥ R, ∀ (X : Type) [Fintype X] [DecidableEq X]
    (Q : Blocks X k), Large Q k → ∀ j, (Q.B j).card = k →
    ∀ H ⊆ slice Q j, K * (forced Q j H).card ≤ (slice Q j).card →
    4 * (2^k * H.card) ≤ (forced Q j H).card

theorem packing_of_expansion (h : ExpansionLimit) : PackingLimit := by
  obtain ⟨K,R,h⟩ := h
  refine ⟨K,R,?_⟩
  intro k hk X _ _ Q G hl hv j hj hu
  have hle := card_le_card (hv.forced_subset j)
  exact (h k hk X Q hl j hj (badOne Q G j) (filter_subset _ _)
    ((Nat.mul_le_mul_left K hle).trans hu)).trans hle



/-! A uniform upper tail estimate and the case of a fiber with no small
coordinates. All bounds are on integer counts before normalization. -/

omit [Fintype V] in
/-- The elementary exponential-moment bound with base two. -/
theorem powerset_tail (B : Finset V) (t : ℕ) :
    2^t * (B.powerset.filter (fun X => t ≤ X.card)).card ≤ 3^B.card := by
  induction B using Finset.induction_on generalizing t with
  | empty =>
    cases t <;> simp [filter_singleton]
  | @insert a B ha ih =>
    rw [card_insert_of_notMem ha]
    cases t with
    | zero =>
      simp only [Nat.zero_le,filter_true,card_powerset,pow_zero,Nat.one_mul]
      rw [card_insert_of_notMem ha]
      exact Nat.pow_le_pow_left (by decide) _
    | succ t =>
      have hs : ((insert a B).powerset.filter (fun X => t + 1 ≤ X.card)) ⊆
          (B.powerset.filter (fun X => t + 1 ≤ X.card)) ∪
          (B.powerset.filter (fun X => t ≤ X.card)).image (insert a) := by
        intro X hx
        obtain ⟨hX,hc⟩ := mem_filter.mp hx
        rw [powerset_insert] at hX
        rcases mem_union.mp hX with h|h
        · exact mem_union_left _ (mem_filter.mpr ⟨h,hc⟩)
        obtain ⟨Y,hy,rfl⟩ := mem_image.mp h
        have han : a ∉ Y := fun h => ha (mem_powerset.mp hy h)
        rw [card_insert_of_notMem han] at hc
        exact mem_union_right _ (mem_image.mpr ⟨Y,mem_filter.mpr ⟨hy,Nat.le_of_succ_le_succ hc⟩,rfl⟩)
      have hle := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
      refine (Nat.mul_le_mul_left _ hle).trans ?_
      rw [Nat.mul_add,pow_succ 3]
      have h₁ := ih (t+1)
      have h₂ := ih t
      have h₃ : 2^(t+1) * (B.powerset.filter (fun X => t ≤ X.card)).card ≤ 2 * 3^B.card := by
        rw [pow_succ,Nat.mul_comm (2^t),Nat.mul_assoc]
        exact Nat.mul_le_mul_left 2 h₂
      omega

/-- Every three new bits give a factor 32/27 in the estimate. -/
private theorem tail_margin (n : ℕ) (hn : 150 ≤ n) :
    4 * n * 3^n ≤ 2^n * 2^(2*n/3) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 153
    · have : n = 150 ∨ n = 151 ∨ n = 152 := by omega
      rcases this with rfl|rfl|rfl <;> decide
    obtain ⟨m,hm⟩ : ∃ m, n = m + 3 := ⟨n-3,by omega⟩
    subst n
    have hi := ih m (by omega) (by omega)
    have hp := Nat.mul_le_mul_right (3^m) (show 4 * (m+3) * 27 ≤ 32 * (4*m) by omega)
    rw [show 2 * (m+3) / 3 = 2*m/3 + 2 by omega,pow_add,pow_add,pow_add]
    calc
      _ = 4 * (m+3) * 27 * 3^m := by rw [Nat.mul_assoc _ 27, Nat.mul_comm 27, show (3:ℕ)^3 = 27 by decide]
      _ ≤ 32 * (4*m) * 3^m := hp
      _ = 32 * (4*m*3^m) := Nat.mul_assoc _ _ _
      _ ≤ 32 * (2^m * 2^(2*m/3)) := Nat.mul_le_mul_left _ hi
      _ = _ := by
        rw [Nat.mul_comm 32,show (32:ℕ) = 2^3*2^2 by decide,Nat.mul_mul_mul_comm (2^m) (2^(2*m/3)) (2^3) (2^2)]

omit [Fintype V] in
theorem upper_third (B : Finset V) (hn : 150 ≤ B.card) :
    4 * B.card * (B.powerset.filter (fun X => 2 * B.card / 3 ≤ X.card)).card ≤
      B.powerset.card := by
  rw [card_powerset]
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (by decide : 0 < 2) (n := 2 * B.card / 3))
  rw [Nat.mul_assoc,Nat.mul_comm _ (2^(2 * B.card / 3))]
  exact (Nat.mul_le_mul_left _ (powerset_tail B _)).trans (tail_margin _ hn)

omit [Fintype V] in
theorem upper_third_in {B U : Finset V} (hs : B ⊆ U) (hn : 150 ≤ B.card) :
    4 * B.card * (U.powerset.filter (fun X => 2 * B.card / 3 ≤ (X ∩ B).card)).card ≤
      U.powerset.card := by
  let T := B.powerset.filter (fun X => 2 * B.card / 3 ≤ X.card)
  have he : T.card * (U \ B).powerset.card = (T ×ˢ (U \ B).powerset).card := (card_product _ _).symm
  have h : (U.powerset.filter (fun X => 2 * B.card / 3 ≤ (X ∩ B).card)).card ≤
      T.card * (U \ B).powerset.card := by
    rw [he]
    apply card_le_card_of_injOn (fun X => (X ∩ B,X \ B))
    · intro X hx
      obtain ⟨hm,ht⟩ := mem_filter.mp hx
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,ht⟩,
        mem_powerset.mpr ?_⟩
      intro x ha
      exact mem_sdiff.mpr ⟨mem_powerset.mp hm (mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2⟩
    · intro X _ Y _ heq
      have h₁ : X ∩ B = Y ∩ B := congrArg Prod.fst heq
      have h₂ : X \ B = Y \ B := congrArg Prod.snd heq
      ext x
      have h₃ := Finset.ext_iff.mp h₁ x
      have h₄ := Finset.ext_iff.mp h₂ x
      simp only [mem_inter,mem_sdiff] at h₃ h₄
      tauto
  refine (Nat.mul_le_mul_left _ h).trans ?_
  rw [← Nat.mul_assoc]
  refine (Nat.mul_le_mul_right _ (upper_third B hn)).trans ?_
  rw [card_powerset,card_powerset,card_powerset,← pow_add,Nat.add_comm,card_sdiff_add_card_eq_card hs]

def highBlocks (P : Blocks V r) (j i : Fin r) :=
  (slice P j).filter (fun X => 2 * (P.B i).card / 3 ≤ count P X i)

theorem highBlocks_bound (hr : 150 ≤ r) (hl : Large P r) (j i : Fin r) :
    4 * r * (highBlocks P j i).card ≤ (slice P j).card := by
  have hn := hr.trans (hl i)
  by_cases hi : i = j
  · subst i
    have he : highBlocks P j j = ∅ := by
      apply eq_empty_of_forall_notMem
      intro X hx
      obtain ⟨hs,hc⟩ := mem_filter.mp hx
      simp [count,disjoint_iff_inter_eq_empty.mp (mem_slice.mp hs)] at hc
      omega
    simp [he]
  · have hs : P.B i ⊆ (univ : Finset V) \ P.B j := fun x hx =>
      mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (P.sep hi) hx⟩
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (hl i))).trans (upper_third_in hs hn)

theorem highBlocks_union (hr : 150 ≤ r) (hl : Large P r) (j : Fin r) :
    4 * (univ.biUnion (highBlocks P j)).card ≤ (slice P j).card := by
  have h (S : Finset (Fin r)) :
      4 * r * (S.biUnion (highBlocks P j)).card ≤ S.card * (slice P j).card := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [biUnion_insert,card_insert_of_notMem hi,Nat.succ_mul S.card,Nat.add_comm (S.card * _)]
      refine (Nat.mul_le_mul_left _ (card_union_le _ _)).trans ?_
      rw [Nat.mul_add]
      exact Nat.add_le_add (highBlocks_bound hr hl j i) ih
  have hall := h univ
  rw [card_univ,Fintype.card_fin,Nat.mul_comm 4 r,Nat.mul_assoc] at hall
  exact Nat.le_of_mul_le_mul_left hall (by omega)

/-- With no small coordinate a single omission forces at least three
quarters of the slice to fail. In the paper's notation this eliminates
the case S = ∅ without a projection inequality. -/
theorem forced_large_of_no_small (hr : 150 ≤ r) (hl : Large P r) {j : Fin r}
    {H : Finset (Finset V)} {Y : Finset V} (hy : Y ∈ H)
    (h : ∀ i, i ≠ j → (P.B i).card ≤ 3 * count P Y i) :
    3 * (slice P j).card ≤ 4 * (forced P j H).card := by
  let D := univ.biUnion (highBlocks P j)
  have hc : slice P j ⊆ forced P j H ∪ D := by
    intro X hx
    by_cases hd : X ∈ D
    · exact mem_union_right _ hd
    apply mem_union_left
    let b := fun i : Fin r => if i = j then 0 else 1
    apply mem_forced_of_budget hx hy b
    · have ht := total_strict (a := b) (b := fun _ => 1)
        (fun i => by unfold b; split <;> simp) j (by simp [b])
      rwa [total_one] at ht
    intro i
    by_cases hi : i = j
    · subst i
      simp [b,count,disjoint_iff_inter_eq_empty.mp (mem_slice.mp hx)]
    · have hi' : count P X i < 2 * (P.B i).card / 3 := by
        by_contra! hn
        exact hd (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hx,hn⟩⟩)
      have hm := h i hi
      rw [show b i = 1 by simp [b,hi]]
      omega
  have hu := (card_le_card hc).trans (card_union_le _ _)
  have hd : 4 * D.card ≤ (slice P j).card := highBlocks_union hr hl j
  omega

theorem Valid.bad_small (hv : Valid P F) (hr : 150 ≤ r) (hl : Large P r) {j : Fin r}
    (hu : 2 * (failures P F j).card ≤ (slice P j).card)
    {Y : Finset V} (hy : Y ∈ badOne P F j) :
    ∃ i, i ≠ j ∧ 3 * count P Y i < (P.B i).card := by
  by_contra! h
  have h₁ := forced_large_of_no_small (j := j) hr hl hy h
  have h₂ := card_le_card (hv.forced_subset j)
  have h₃ : 0 < (slice P j).card := card_pos.mpr ⟨∅,mem_slice.mpr (by simp)⟩
  omega



omit [Fintype V] in
/-- Splitting a family into two projections loses information about dependence,
so the product of the two projected sizes bounds its size from above. -/
theorem projection_split (A : Finset (Finset V)) (W : Finset V) :
    A.card ≤ (A.image (fun X => X ∩ W)).card * (A.image (fun X => X \ W)).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun X => (X ∩ W, X \ W))
  · intro X hx
    exact mem_product.mpr ⟨mem_image.mpr ⟨X,hx,rfl⟩,mem_image.mpr ⟨X,hx,rfl⟩⟩
  · intro X _ Y _ e
    have h₁ : X ∩ W = Y ∩ W := congrArg Prod.fst e
    have h₂ : X \ W = Y \ W := congrArg Prod.snd e
    ext x
    have a := Finset.ext_iff.mp h₁ x
    have b := Finset.ext_iff.mp h₂ x
    simp only [mem_inter,mem_sdiff] at a b
    tauto

omit [Fintype V] in
/-- Disjoint-group variant of the projection estimate in Section 4.
If each projected support occupies at most a/b of its cube, the entire
family occupies at most (a/b)^d. The groups need not exhaust U. -/
theorem disjoint_projection (a b : ℕ) {U : Finset V} {A : Finset (Finset V)}
    (ha : A ⊆ U.powerset) {d : ℕ} (g : Fin d → Finset V)
    (hg : ∀ i, g i ⊆ U) (hd : Pairwise (fun i j => Disjoint (g i) (g j)))
    (hp : ∀ i, b * (A.image (fun X => X ∩ g i)).card ≤ a * 2^(g i).card) :
    b^d * A.card ≤ a^d * 2^U.card := by
  induction d generalizing A U with
  | zero =>
    simpa [card_powerset] using card_le_card ha
  | succ d ih =>
    let T := A.image (fun X => X \ g 0)
    let f := fun i : Fin d => g i.succ
    have ht : T ⊆ (U \ g 0).powerset := by
      intro Z hz
      obtain ⟨X,hx,rfl⟩ := mem_image.mp hz
      apply mem_powerset.mpr
      intro x he
      exact mem_sdiff.mpr ⟨mem_powerset.mp (ha hx) (mem_sdiff.mp he).1,(mem_sdiff.mp he).2⟩
    have hf (i : Fin d) : f i ⊆ U \ g 0 := fun x hx =>
      mem_sdiff.mpr ⟨hg _ hx,disjoint_left.mp (hd (Fin.succ_ne_zero i)) hx⟩
    have hq (i : Fin d) :
        b * (T.image (fun X => X ∩ f i)).card ≤ a * 2^(f i).card := by
      refine le_trans (Nat.mul_le_mul_left b (card_le_card ?_)) (hp i.succ)
      intro Z hz
      obtain ⟨Y,hy,rfl⟩ := mem_image.mp hz
      obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
      refine mem_image.mpr ⟨X,hx,?_⟩
      change X ∩ f i = (X \ g 0) ∩ f i
      ext x
      have h : x ∈ f i → x ∉ g 0 := fun hm => (mem_sdiff.mp (hf i hm)).2
      simp only [mem_inter,mem_sdiff]
      tauto
    have htail := ih ht f hf (fun _ _ h => hd ((Fin.succ_injective _).ne h)) hq
    have he := Nat.mul_le_mul (hp 0) htail
    rw [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm a, ← pow_add,
        Nat.add_comm (g 0).card,card_sdiff_add_card_eq_card (hg 0)] at he
    rw [pow_succ,pow_succ,Nat.mul_comm (b^d),Nat.mul_comm (a^d)]
    exact (Nat.mul_le_mul_left _ (projection_split A (g 0))).trans he



/-- Points in blocks retained by a projection with replacement set S. -/
def retained (P : Blocks V r) (j : Fin r) (S : Finset (Fin r)) :=
  ((univ : Finset V) \ P.B j) \ S.biUnion P.B

/-- A good sample can replace the S-part of any element of A. Thus the
projection of A on the retained points has density at most twice the
forced density. The good event is counted on the whole slice and projected
onto S, so this step needs no independence assumption after conditioning. -/
theorem projected_density (hr : 150 ≤ r) (hl : Large P r) {j : Fin r}
    {A H : Finset (Finset V)} (ha : A ⊆ H) (hs : H ⊆ slice P j)
    (S : Finset (Fin r)) (hj : j ∉ S) (b : Fin r → ℕ) (hb : total r b < r)
    (hfit : ∀ Y ∈ A, ∀ i ∈ S, 2 * (P.B i).card / 3 ≤ (b i + 1) * (count P Y i + 1)) :
    (slice P j).card * (A.image (fun Y => Y ∩ retained P j S)).card ≤
      2 * (forced P j H).card * 2^(retained P j S).card := by
  let W := S.biUnion P.B
  let G := slice P j \ univ.biUnion (highBlocks P j)
  let C := G.image (fun X => X ∩ W)
  have hc : ∀ X ∈ C, X ⊆ W := by
    intro X hx
    obtain ⟨Z,_,rfl⟩ := mem_image.mp hx
    exact inter_subset_right
  have hrep : ∀ X ∈ C, ∀ Y ∈ A, ∀ i ∈ S,
      count P X i < (b i + 1) * (count P Y i + 1) := by
    intro X hx Y hy i hi
    obtain ⟨Z,hz,rfl⟩ := mem_image.mp hx
    have ht : count P Z i < 2 * (P.B i).card / 3 := by
      by_contra! h
      exact (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨i,mem_univ _,
        mem_filter.mpr ⟨(mem_sdiff.mp hz).1,h⟩⟩)
    have hle : count P (Z ∩ W) i ≤ count P Z i :=
      card_le_card (inter_subset_inter inter_subset_left (Subset.refl _))
    exact lt_of_le_of_lt hle (ht.trans_le (hfit Y hy i hi))
  have hp := projection_bound S hj ha hs hc b hb hrep
  have he : A.image (fun Y => Y ∩ retained P j S) = A.image (fun Y => Y \ W) := by
    apply image_congr
    intro Y hy
    have hY : Y ⊆ univ \ P.B j := mem_powerset.mp (hs (ha hy))
    ext x
    have hm : x ∈ Y → x ∈ univ \ P.B j := fun h => hY h
    change (x ∈ Y ∩ ((univ \ P.B j) \ W)) ↔ x ∈ Y \ W
    simp only [mem_inter,mem_sdiff] at hm ⊢
    tauto
  have hu : G.image (fun X => X \ W) ⊆ (retained P j S).powerset := by
    intro Y hy
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
    have hX : X ⊆ univ \ P.B j := mem_powerset.mp (mem_sdiff.mp hx).1
    apply mem_powerset.mpr
    intro x hm
    exact mem_sdiff.mpr ⟨hX (mem_sdiff.mp hm).1,(mem_sdiff.mp hm).2⟩
  have hg : (slice P j).card ≤ 2 * G.card := by
    have heq := card_sdiff_add_card_inter (slice P j) (univ.biUnion (highBlocks P j))
    have hsmall := highBlocks_union hr hl j
    have hle := card_le_card (inter_subset_right (s₁ := slice P j)
      (s₂ := univ.biUnion (highBlocks P j)))
    unfold G
    omega
  have hcub : G.card ≤ C.card * 2^(retained P j S).card := by
    rw [← card_powerset]
    exact (projection_split G W).trans (Nat.mul_le_mul_left _ (card_le_card hu))
  rw [he]
  refine (Nat.mul_le_mul_right _ (hg.trans (Nat.mul_le_mul_left 2 hcub))).trans ?_
  rw [← Nat.mul_assoc,Nat.mul_right_comm (2 * C.card),Nat.mul_assoc 2 C.card]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hp)

/-- If d disjoint groups of retained points admit budgets, a fiber has
relative mass at most (2u)^d where u is the forced fraction. The budgets
may differ across the d projections. -/
theorem disjoint_fiber_bound (hr : 150 ≤ r) (hl : Large P r) {j : Fin r}
    {A H : Finset (Finset V)} (ha : A ⊆ H) (hs : H ⊆ slice P j)
    {d : ℕ} (S : Fin d → Finset (Fin r)) (hj : ∀ l, j ∉ S l)
    (hd : Pairwise (fun l m => Disjoint (retained P j (S l)) (retained P j (S m))))
    (b : Fin d → Fin r → ℕ) (hb : ∀ l, total r (b l) < r)
    (hfit : ∀ l, ∀ Y ∈ A, ∀ i ∈ S l,
      2 * (P.B i).card / 3 ≤ (b l i + 1) * (count P Y i + 1)) :
    (slice P j).card^d * A.card ≤ (2 * (forced P j H).card)^d * (slice P j).card := by
  have hp := disjoint_projection (2 * (forced P j H).card) (slice P j).card
    (U := (univ : Finset V) \ P.B j) (ha.trans hs) (fun l => retained P j (S l))
    (fun _ => sdiff_subset) hd
    (fun l => projected_density hr hl ha hs (S l) (hj l) (b l) (hb l) (hfit l))
  simpa only [slice,card_powerset] using hp


end EK
