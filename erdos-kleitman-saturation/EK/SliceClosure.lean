module
public import EK.SliceOrdinary
@[expose] public section

open Finset
namespace EK.SliceProof
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {P : Blocks V r} {F : Finset (Finset V)}

def Typical (P : Blocks V r) (S : Finset V) (j : Fin r) : Prop :=
  (∀ i, i ≠ j → (P.B i).card ≤ 3 * count P S i) ∧
  ∃ B : Finset (Fin r), 6 * B.card < r ∧ ∀ i, i ≠ j → i ∉ B → ordinary P S i

theorem capacity_budget {S : Finset V} {f : Fin r → Finset V}
    (hd : Pairwise fun a b => Disjoint (f a) (f b)) (he : ∀ a, Disjoint S (f a))
    (P : Blocks V r) (k : Fin r) (b : ℕ) :
    (univ.filter fun a => b < count P (f a) k).card * (b+1) + count P S k ≤ (P.B k).card := by
  let W := univ.filter fun a => b < count P (f a) k
  let g := fun a => f a ∩ P.B k
  have hp : Pairwise fun a c => Disjoint (g a) (g c) :=
    fun _ _ h => (hd h).mono inter_subset_left inter_subset_left
  have hb := disjoint_budget W g hp (b+1) (fun _ ha => (mem_filter.mp ha).2)
  have hs : W.biUnion g ⊆ P.B k \ (S ∩ P.B k) := by
    intro x hx
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hx
    exact mem_sdiff.mpr ⟨(mem_inter.mp ha).2,fun h =>
      disjoint_left.mp (he a) (mem_inter.mp h).1 (mem_inter.mp ha).1⟩
  exact (Nat.add_le_add_right (hb.trans (card_le_card hs)) _).trans
    (card_sdiff_add_card_eq_card inter_subset_right).le

/-- If k = j test the one-point slice. Otherwise test the other zero slice. -/
theorem many_supports {S : Finset V} {j k : Fin r} {b : ℕ}
    {f : Fin r → Finset V} (hd : Pairwise fun a c => Disjoint (f a) (f c))
    (he : ∀ a, Disjoint S (f a))
    (hs : Typical P S j) (hk : 10 * (P.B k).card < 11*r)
    (hb : k = j → 1 ≤ b) (hr : 200 ≤ r) :
    ∃ A : Finset (Fin r), r ≤ 100*A.card ∧ ∀ a ∈ A,
      count P (f a) k ≤ b ∧ 3*count P (f a) j ≤ (P.B j).card ∧
      (support P j (f a)).card ≤ 12 ∧ ∀ i ∈ support P j (f a), ordinary P S i := by
  obtain ⟨hs,B,hB,hgood⟩ := hs
  let s := fun a => support P j (f a)
  let M := univ.filter fun a => (s a ∩ B).Nonempty
  let H := univ.filter fun a => (P.B j).card < 3 * count P (f a) j
  let D := univ.filter fun a => 12 < (s a).card
  let W := univ.filter fun a => b < count P (f a) k
  have hp := disjoint_support hs hd he
  have hM : M.card ≤ B.card := marked_bound s hp B
  have hH : H.card ≤ 2 := heavy_bound P j hd
  have hD : D.card * 13 ≤ r := by
    have h := (disjoint_budget D s hp 13 (fun _ ha => (mem_filter.mp ha).2)).trans (card_le_univ _)
    simpa using h
  have hW : 15 * W.card ≤ 11*r := by
    have hw : W.card * (b+1) + count P S k ≤ (P.B k).card := capacity_budget hd he P k b
    by_cases h : k = j
    · have ht := Nat.mul_le_mul_left W.card (show 2 ≤ b+1 by have := hb h; omega)
      omega
    have ht := Nat.mul_le_mul_left W.card (show 1 ≤ b+1 by omega)
    have := hs k h
    omega
  let A := univ \ (M ∪ H ∪ D ∪ W)
  have hA : A.card + (M ∪ H ∪ D ∪ W).card = r := by
    simpa [A] using card_sdiff_add_card_eq_card (subset_univ (M ∪ H ∪ D ∪ W))
  refine ⟨A,?_,?_⟩
  · have h₁ := card_union_le M H
    have h₂ := card_union_le (M ∪ H) D
    have h₃ := card_union_le (M ∪ H ∪ D) W
    omega
  intro a ha
  have hn := (mem_sdiff.mp ha).2
  simp only [mem_union,not_or] at hn
  refine ⟨le_of_not_gt (fun h => hn.2 (mem_filter.mpr ⟨mem_univ _,h⟩)),
    le_of_not_gt (fun h => hn.1.1.2 (mem_filter.mpr ⟨mem_univ _,h⟩)),
    le_of_not_gt (fun h => hn.1.2 (mem_filter.mpr ⟨mem_univ _,h⟩)),?_⟩
  intro i hi
  exact hgood i (mem_filter.mp hi).2.1 (fun h =>
    hn.1.1.1 (mem_filter.mpr ⟨mem_univ _,i,mem_inter.mpr ⟨hi,h⟩⟩))

def targets (P : Blocks V r) (F : Finset (Finset V)) (k : Fin r) (b : ℕ) :=
  (slice P k).filter fun X =>
    ∃ Z ∈ (P.B k).powerset, b ≤ Z.card ∧ X ∪ Z ∉ F

theorem fail_projection (hv : Valid P F) {S T X : Finset V} {j k : Fin r} {b : ℕ}
    (ht : T ∈ F) (he : Disjoint S T) (htk : count P T k ≤ b)
    (htj : 3*count P T j ≤ (P.B j).card)
    (hx : X ∈ targets P F k b \ univ.biUnion (lowBlock P k)) :
    ∃ i ∈ (support P j T).erase k, count P X i < (P.B i).card - count P S i := by
  obtain ⟨hx,hl⟩ := mem_sdiff.mp hx
  obtain ⟨_,Z,hz,hc,hm⟩ := mem_filter.mp hx
  by_contra! hn
  apply hm
  apply hv.count_up ht
  intro i
  by_cases hi : i = k
  · subst i
    exact (htk.trans hc).trans (card_le_card (subset_inter subset_union_right (mem_powerset.mp hz)))
  have hlow : (P.B i).card ≤ 3 * count P X i := by
    by_contra! hu
    exact hl (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨(mem_filter.mp hx).1,hi,hu⟩⟩)
  refine le_trans ?_ (card_le_card (inter_subset_inter subset_union_left (Subset.refl _)))
  change count P T i ≤ count P X i
  by_cases h : 3 * count P T i ≤ (P.B i).card
  · omega
  have hij : i ≠ j := by rintro rfl; omega
  have hh := hn i (mem_erase.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,hij,lt_of_not_ge h⟩⟩)
  have ht' : count P (S ∪ T) i ≤ (P.B i).card := card_le_card inter_subset_right
  rw [count_union he] at ht'
  omega

/-- Under a typical omission, the failure probability on every competing
slice is bounded by the independent test estimate, plus the lower tail. -/
theorem tests (hv : Valid P F) {S : Finset V} {j k : Fin r} {b : ℕ}
    (hw : Witness F r S) (hs : Typical P S j) (hk : 10 * (P.B k).card < 11*r)
    (hb : k = j → 1 ≤ b) (hr : 200 ≤ r) :
    ∃ d : ℕ, r ≤ 100*d ∧ (256^12)^d * (targets P F k b \ univ.biUnion (lowBlock P k)).card ≤
      (256^12-1)^d * (slice P k).card := by
  obtain ⟨f,hf,hd,he⟩ := hw
  obtain ⟨A,ha,ht⟩ := many_supports hd he hs hk hb hr
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥A = A.card by simp)).symm
  let I := fun a : Fin A.card => (support P j (f (e a))).erase k
  let U := fun a => (I a).biUnion P.B
  let M := targets P F k b \ univ.biUnion (lowBlock P k)
  have hu : ∀ a, U a ⊆ univ \ P.B k := by
    intro a x hx
    exact mem_sdiff.mpr ⟨mem_univ _,fun h =>
      disjoint_left.mp (block_disjoint P (notMem_erase k _)) h hx⟩
  have hp : Pairwise fun a c => Disjoint (U a) (U c) := by
    intro a c hac
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨i,hi,h₁⟩ := mem_biUnion.mp hx
    obtain ⟨t,ht',h₂⟩ := mem_biUnion.mp hx'
    have hne : (e a).val ≠ (e c).val := fun h => hac (e.injective (Subtype.ext h))
    have hh := disjoint_left.mp (disjoint_support hs.1 hd he hne) (mem_erase.mp hi).2
    have hit : i ≠ t := by
      rintro rfl
      exact hh (mem_erase.mp ht').2
    exact disjoint_left.mp (P.sep hit) h₁ h₂
  have hsub : M ⊆ slice P k := sdiff_subset.trans (filter_subset _ _)
  have hh (a : Fin A.card) :
      256^12 * (M.image (fun X => X ∩ U a)).card ≤ (256^12-1) * 2^(U a).card := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ht (e a) (e a).property
    exact test_bound (I := I a) (fun i hi => h₄ i (mem_erase.mp hi).2)
      ((card_le_card (erase_subset _ _)).trans h₃)
      (fun _ hx => fail_projection hv (hf _) (he _) h₁ h₂ hx)
  refine ⟨A.card,ha,?_⟩
  rw [slice,card_powerset]
  exact disjoint_projection _ _ hsub U hu hp hh

/-- Uniform cutoff for polynomially rare slices, with slack for both errors. -/
def cutoff (C : ℕ) :=
  15000 + 15000*(2*C) + 1000*((2*C+1)*400^2*(256^12-1)^3 + 1)

theorem cutoff_low {r C : ℕ} (hr : cutoff C ≤ r) : 15000+15000*(2*C) ≤ r :=
  le_trans (Nat.le_add_right _ _) hr

theorem cutoff_trials {r C d : ℕ} (hr : cutoff C ≤ r) (hd : r ≤ 100*d) :
    (2*C+1)*r^2*(256^12-1)^d ≤ (256^12)^d := by
  have h := many_trials (256^12-1) (2*C) d r (le_trans (Nat.le_add_left _ _) hr) hd
  rwa [Nat.sub_add_cancel (by decide : 1 ≤ (256:ℕ)^12)] at h

theorem small_target (hv : Valid P F) {S : Finset V} {j k : Fin r} {b C : ℕ}
    (hw : Witness F r S) (hs : Typical P S j) (hk : 10 * (P.B k).card < 11*r)
    (hb : k = j → 1 ≤ b) (hr : cutoff C ≤ r) (hl : Large P r) :
    C*r^2*(targets P F k b).card ≤ (slice P k).card := by
  have h₀ := cutoff_low hr
  obtain ⟨d,hd,ht⟩ := tests hv hw hs hk hb (by omega)
  let M := targets P F k b
  let D := univ.biUnion (lowBlock P k)
  have h₁ : (2*C+1)*r^2*(M \ D).card ≤ (slice P k).card := by
    have h := Nat.mul_le_mul_left ((2*C+1)*r^2) ht
    rw [← Nat.mul_assoc, Nat.mul_comm _ ((256^12)^d),Nat.mul_assoc,← Nat.mul_assoc _ ((256^12-1)^d)] at h
    exact Nat.le_of_mul_le_mul_left
      (h.trans (Nat.mul_le_mul_right _ (cutoff_trials hr hd))) (Nat.pow_pos (by decide))
  have h₂ : (2*C+1)*r^2*D.card ≤ (slice P k).card := low_union P k _ h₀ hl
  have h₃ : M ⊆ M \ D ∪ D := by
    intro X hx
    by_cases h : X ∈ D
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  refine (Nat.mul_le_mul_left _ ((card_le_card h₃).trans (card_union_le _ _))).trans ?_
  rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc C]
  rw [Nat.mul_assoc,Nat.add_mul, Nat.mul_assoc] at h₁ h₂
  omega


theorem slice_size (P : Blocks V r) (k : Fin r) :
    2^(P.B k).card * (slice P k).card = 2^Fintype.card V := by
  have he := card_sdiff_add_card_eq_card (subset_univ (P.B k))
  rw [card_univ] at he
  rw [slice,card_powerset,← pow_add,Nat.add_comm,he]

/-- Lift subsets avoiding k back into samples using either no point or
one point on k, and allow all midpoint coins. -/
def liftSamples (P : Blocks V r) (k : Fin r) (A : Finset (Finset V)) :=
  (univ : Finset (Sample V r)).filter fun s =>
    10*(P.B k).card < 11*r ∧ count P s.1 k ≤ 1 ∧ s.1 \ P.B k ∈ A

theorem lift_size (P : Blocks V r) (k : Fin r) (A : Finset (Finset V))
    :
    (liftSamples P k A).card ≤ 2*r * (2^r * A.card) := by
  by_cases hk : 10*(P.B k).card < 11*r
  · let B := (P.B k).image fun x => ({x} : Finset V)
    let D := insert (∅ : Finset V) B
    have hc : D.card ≤ 2*r := by
      have hh : B.card ≤ (P.B k).card := card_image_le
      have ht : D.card ≤ B.card + 1 := card_insert_le _ _
      omega
    let T := D ×ˢ ((univ : Finset (Finset (Fin r))) ×ˢ A)
    have hT : T.card ≤ 2*r * (2^r * A.card) := by
      unfold T; rw [card_product,card_product,card_univ,Fintype.card_finset,Fintype.card_fin]
      exact Nat.mul_le_mul_right _ hc
    refine le_trans ?_ hT
    apply card_le_card_of_injOn (fun s => (s.1 ∩ P.B k,s.2,s.1 \ P.B k))
    · intro s hs
      obtain ⟨_,_,hl,ha⟩ := mem_filter.mp hs
      refine mem_product.mpr ⟨?_,mem_product.mpr ⟨mem_univ _,ha⟩⟩
      unfold count at hl
      by_cases hz : (s.1 ∩ P.B k).card = 0
      · exact mem_insert.mpr (Or.inl (card_eq_zero.mp hz))
      obtain ⟨x,hx⟩ := card_eq_one.mp (show (s.1 ∩ P.B k).card = 1 by omega)
      have ht : x ∈ s.1 ∩ P.B k := by rw [hx]; simp
      exact mem_insert_of_mem (mem_image.mpr ⟨x,(mem_inter.mp ht).2,hx.symm⟩)
    intro s _ t _ h
    have h₁ : s.1 ∩ P.B k = t.1 ∩ P.B k := congrArg Prod.fst h
    have h₂ : s.2 = t.2 := congrArg (fun x => x.2.1) h
    have h₃ : s.1 \ P.B k = t.1 \ P.B k := congrArg (fun x => x.2.2) h
    exact Prod.ext (by
      calc
        _ = s.1 \ P.B k ∪ s.1 ∩ P.B k := (sdiff_union_inter _ _).symm
        _ = _ := by rw [h₁,h₃,sdiff_union_inter]) h₂
  have he : liftSamples P k A = ∅ := eq_empty_of_forall_notMem
    (fun _ hx => hk (mem_filter.mp hx).2.1)
  simp [he]

theorem lift_total (P : Blocks V r) {L : ℕ} (hr : 2 ≤ r) (hl : Large P r)
    (A : Fin r → Finset (Finset V))
    (ha : ∀ k, 10*(P.B k).card < 11*r → 2*L * r^2 * (A k).card ≤ (slice P k).card) :
    L * (univ.biUnion fun k => liftSamples P k (A k)).card ≤ 2^Fintype.card V := by
  have hu (k : Fin r) (_ : k ∈ (univ : Finset (Fin r))) :
      r * L * (liftSamples P k (A k)).card ≤ 2^Fintype.card V := by
    by_cases hk : 10*(P.B k).card < 11*r
    · refine (Nat.mul_le_mul_left _ (lift_size P k (A k))).trans ?_
      have hh := (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (hl k)) (ha k hk)).trans
        (slice_size P k).le
      have hm : r * L * (2*r) = 2*L * r^2 := by
        rw [pow_two,Nat.mul_mul_mul_comm r L 2 r,Nat.mul_comm r 2,Nat.mul_mul_mul_comm 2 r L r]
      rw [← Nat.mul_assoc,hm,Nat.mul_left_comm]
      exact hh
    have he : liftSamples P k (A k) = ∅ := eq_empty_of_forall_notMem
      (fun _ hx => hk (mem_filter.mp hx).2.1)
    simp [he]
  have h := union_budget univ (fun k => liftSamples P k (A k)) _ _ hu
  rw [card_univ,Fintype.card_fin,Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (by omega)

set_option maxRecDepth 8192 in
theorem rare_total (P : Blocks V r) {L : ℕ}
    (hr : cutoff (2*L) ≤ r) (hl : Large P r) :
    L * (univ.biUnion fun k => liftSamples P k (univ.biUnion (rareSlice P k))).card ≤
      2^Fintype.card V := by
  have h₀ := cutoff_low hr
  apply lift_total P (by omega) hl
  intro k _
  have h₁ : 1000*((2*L+1)*400^2*1^3+1) ≤ r := by
    have hu := Nat.mul_le_mul (show 2*L+1 ≤ 2*(2*L)+1 by omega)
      (show 400^2*1^3 ≤ 400^2*(256^12-1)^3 by decide)
    rw [← Nat.mul_assoc,← Nat.mul_assoc] at hu
    unfold cutoff at hr
    omega
  have ht := many_trials 1 (2*L) (r/3) r h₁ (by omega)
  rw [one_pow,Nat.mul_one] at ht
  exact (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (Nat.le_succ (2*L))).trans ht)).trans
    (rare_union P k)

theorem off_count_eq (P : Blocks V r) {i j : Fin r} (h : i ≠ j) (S : Finset V) :
    count P (S \ P.B j) i = count P S i := by
  have he : (S \ P.B j) ∩ P.B i = S ∩ P.B i := by
    ext x
    constructor
    · intro hx
      obtain ⟨ha,hb⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨(mem_sdiff.mp ha).1,hb⟩
    intro hx
    obtain ⟨ha,hb⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨ha,disjoint_left.mp (P.sep h) hb⟩,hb⟩
  unfold count
  rw [he]

theorem typical_of_regular {s : Sample V r} {L : ℕ} (h : Regular P s.1 L)
    (hn : s ∉ univ.biUnion fun k => liftSamples P k (univ.biUnion (rareSlice P k))) :
    ∃ j, Typical P s.1 j := by
  classical
  obtain ⟨j,hj,hc,ho,_⟩ := h
  let B := univ.filter fun i => i ≠ j ∧ ¬ ordinary P s.1 i
  refine ⟨j,ho,B,?_,?_⟩
  · by_contra! hle
    apply hn
    refine mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,hj,hc,?_⟩⟩
    refine mem_biUnion.mpr ⟨B,mem_univ _,mem_filter.mpr ⟨mem_slice.mpr sdiff_disjoint,?_,hle,?_⟩⟩
    · exact fun h' => (mem_filter.mp h').2.1 rfl
    intro i hi
    obtain ⟨hij,hg⟩ := (mem_filter.mp hi).2
    unfold ordinary at *
    rw [off_count_eq P hij]
    exact hg
  intro i hi hn'
  by_contra hg
  exact hn' (mem_filter.mpr ⟨mem_univ _,hi,hg⟩)

open scoped Classical in
noncomputable def remaining (P : Blocks V r) (F : Finset (Finset V)) (L : ℕ) :=
  (outside P F).filter fun s => Regular P s.1 L

theorem outside_missing {s : Sample V r} (hx : s ∈ outside P F) : s.1 ∉ F :=
  (mem_sdiff.mp (mem_product.mp (mem_sdiff.mp hx).1).1).2

open scoped Classical in
theorem remaining_mass (hv : Valid P F) (hl : Large P r)
    (hd : 2^Fintype.card V ≤ scaledMissing F r) (hp : 0 < (foldedWins P F).card)
    {L : ℕ} (hL : 4 ≤ L) (hr : 150+120*L ≤ r)
    (he : L * ((outside P F).filter fun s => ¬ Regular P s.1 L).card ≤ (foldedWins P F).card) :
    L * 2^Fintype.card V ≤ L * (remaining P F L).card + 2 * 2^Fintype.card V := by
  let E := (outside P F).filter fun s => ¬ Regular P s.1 L
  have hbal := folded_balance hv
  have hu : outside P F ⊆ remaining P F L ∪ E := by
    intro s hs
    by_cases h : Regular P s.1 L
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hs,h⟩)
  have hh := (card_le_card hu).trans (card_union_le _ _)
  change L * E.card ≤ (foldedWins P F).card at he
  have hn : (remaining P F L).Nonempty := by
    apply card_pos.mp
    have h₀ := Nat.mul_le_mul_right E.card hL
    omega
  obtain ⟨s,hs⟩ := hn
  obtain ⟨hx,j,_,_,h₁,G,hj,hg,hG⟩ := mem_filter.mp hs
  have ht := folded_density hv hj hg h₁ (outside_missing hx) L hG hr hl
  have hN : (univ \ foldedWins P F).card + (foldedWins P F).card = 2^Fintype.card V := by
    simpa using card_sdiff_add_card_eq_card (subset_univ (foldedWins P F))
  have hm := congrArg (fun n => L * n) hN
  simp only [Nat.mul_add] at hm
  have hw := Nat.mul_le_mul_left L (show (foldedWins P F).card ≤
    (remaining P F L).card + E.card by omega)
  rw [Nat.mul_add] at hw
  omega

theorem find_typical (P : Blocks V r) (F : Finset (Finset V)) {L : ℕ} (hL : 4 ≤ L)
    (hr : cutoff (2*L) ≤ r) (hl : Large P r)
    (hm : L * 2^Fintype.card V ≤ L * (remaining P F L).card + 2 * 2^Fintype.card V) :
    ∃ S ∉ F, ∃ j, Typical P S j := by
  classical
  let T := univ.biUnion fun k => liftSamples P k (univ.biUnion (rareSlice P k))
  obtain ⟨s,hs,hn⟩ : ∃ s ∈ remaining P F L, s ∉ T := by
    by_contra! hn
    have ht : remaining P F L ⊆ T := fun x hx => hn x hx
    have hh := (Nat.mul_le_mul_left _ (card_le_card ht)).trans (rare_total P hr hl)
    have h₁ := Nat.pow_pos (by decide : 0 < 2) (n := Fintype.card V)
    have h₂ := Nat.mul_le_mul_right (2^Fintype.card V) hL
    omega
  obtain ⟨hx,h⟩ := mem_filter.mp hs
  exact ⟨s.1,outside_missing hx,typical_of_regular h hn⟩


def zeroSamples (P : Blocks V r) (F : Finset (Finset V)) (j : Fin r) :=
  (slice P j \ F) ×ˢ (univ : Finset (Finset (Fin r)))

theorem zero_size (P : Blocks V r) (F : Finset (Finset V)) (j : Fin r) :
    (zeroSamples P F j).card = 2^r * (slice P j \ F).card := by
  simp [zeroSamples,Nat.mul_comm]

def competitors (P : Blocks V r) (F : Finset (Finset V)) (j k : Fin r) :=
  targets P F k (if k = j then 1 else 0)

theorem cover (P : Blocks V r) (F : Finset (Finset V)) (j : Fin r) (L : ℕ) :
    remaining P F L ⊆ zeroSamples P F j ∪
      univ.biUnion (fun k => liftSamples P k (competitors P F j k)) := by
  classical
  intro s hs
  obtain ⟨hx,k,hk,hc,_⟩ := mem_filter.mp hs
  have hm := outside_missing hx
  by_cases h : k = j ∧ count P s.1 k = 0
  · obtain ⟨rfl,hz⟩ := h
    have hd : Disjoint s.1 (P.B k) := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hz)
    exact mem_union_left _ (mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_slice.mpr hd,hm⟩,mem_univ _⟩)
  apply mem_union_right
  refine mem_biUnion.mpr ⟨k,mem_univ _,mem_filter.mpr ⟨mem_univ _,hk,hc,?_⟩⟩
  refine mem_filter.mpr ⟨mem_slice.mpr sdiff_disjoint,s.1 ∩ P.B k,
    mem_powerset.mpr inter_subset_right,?_,?_⟩
  · change (if k = j then 1 else 0) ≤ count P s.1 k
    split <;> omega
  rwa [sdiff_union_inter]

theorem zero_mass (hv : Valid P F) (hl : Large P r) {L : ℕ} (hL : 4 ≤ L)
    (hr : cutoff (2*L) ≤ r)
    (hm : L * 2^Fintype.card V ≤ L * (remaining P F L).card + 2 * 2^Fintype.card V) :
    ∃ j, L * 2^Fintype.card V ≤ L * (zeroSamples P F j).card + 3 * 2^Fintype.card V := by
  obtain ⟨S,hs,j,ht⟩ := find_typical P F hL hr hl hm
  have h₀ := cutoff_low hr
  have hw := (hv.all_missing (by omega) hl S).mp hs
  have hb := lift_total P (L := L) (by omega) hl (competitors P F j) (fun k hk =>
    small_target hv hw ht hk (by intro h; simp [h]) hr hl)
  have hh := Nat.mul_le_mul_left L ((card_le_card (cover P F j L)).trans (card_union_le _ _))
  rw [Nat.mul_add] at hh
  exact ⟨j,by omega⟩

theorem exact_size (P : Blocks V r) (F : Finset (Finset V)) (hl : Large P r)
    {L : ℕ} (hL : 7 ≤ L) {j : Fin r}
    (hz : L * 2^Fintype.card V ≤ L * (zeroSamples P F j).card + 3 * 2^Fintype.card V) :
    (P.B j).card = r := by
  have hj := hl j
  by_contra hne
  have hh := (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show r+1 ≤ (P.B j).card by omega))
    (card_le_card (show slice P j \ F ⊆ slice P j from sdiff_subset))).trans (slice_size P j).le
  rw [pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc,← zero_size] at hh
  have ht := Nat.mul_le_mul_left L hh
  rw [Nat.mul_left_comm] at ht
  have h₁ := Nat.pow_pos (by decide : 0 < 2) (n := Fintype.card V)
  have h₂ := Nat.mul_le_mul_right (2^Fintype.card V) hL
  omega

theorem small_defect (P : Blocks V r) (F : Finset (Finset V))
    {L M : ℕ} (hL : 3*M ≤ L) {j : Fin r} (hj : (P.B j).card = r)
    (hz : L * 2^Fintype.card V ≤ L * (zeroSamples P F j).card + 3 * 2^Fintype.card V) :
    M * defect P F j ≤ (slice P j).card := by
  have hN := slice_size P j
  rw [hj] at hN
  rw [← hN,zero_size,Nat.mul_left_comm L,Nat.mul_left_comm L (2^r),
    Nat.mul_left_comm 3,← Nat.mul_add] at hz
  have h := Nat.le_of_mul_le_mul_left hz (Nat.pow_pos (by decide))
  have hh : (slice P j \ F).card + defect P F j = (slice P j).card :=
    card_sdiff_add_card_inter _ _
  have he := congrArg (fun n => L * n) hh
  simp only [Nat.mul_add] at he
  have hm := Nat.mul_le_mul_right (defect P F j) hL
  rw [Nat.mul_assoc] at hm
  omega

/-- All of Section 3, with the relative exceptional estimate of Section 2
as the only hypothesis. The error multiplier 3 accounts for folded losses,
discarded outside samples, and the sum of all competing slices. -/
theorem slice_of_exceptional (he : ExceptionalLimit) : SliceLimit := by
  intro M
  let L := 7+3*M
  obtain ⟨R,hR⟩ := he L
  refine ⟨max R (cutoff (2*L)), ?_⟩
  intro k hk X _ _ Q G hl hv hd hp
  obtain ⟨hr,ht⟩ := max_le_iff.mp hk
  have h₀ := cutoff_low ht
  have h := remaining_mass hv hl hd hp (L := L) (by omega) (by omega) (hR k hr X Q G hl hv)
  obtain ⟨j,hj⟩ := zero_mass hv hl (by omega) ht h
  have hs := exact_size Q G hl (by omega) hj
  exact ⟨j,hs,small_defect Q G (by omega) hs hj⟩


end EK.SliceProof
