module

public import Many.Prefix
public import Many.WeightedShadow
public import Mathlib.Tactic

@[expose] public section

/-! Real sparsity rates, one per row, and row-dependent reflection length.
Adapted from Many.Layers, Many.WeightedShadow, Many.Prefix and Many.Reflection (Apache-2.0),
where the rate is `1/(2r)` for every row and the reflection length is one. The private helpers
`shift`, `shift_inj`, `degree_le`, `avg_degree`, `shift_count` and `flipAt` are copied. -/

open Finset EMC
namespace Unequal
open EF (Right Family PointSet suffix mem_suffix suffix_mono card_suffix UnionBound)
open ThreeWise (degree count)
variable {n : ℕ} {E : Family n} {p : Fin n} {c : ℝ}

/-- Fewer than `c*h` points in every nonempty final interval of length `h`. -/
def Thin (c : ℝ) (X : Finset (Fin n)) : Prop :=
  ∀ h, 0 < h → h ≤ n → ((X ∩ suffix n h).card : ℝ) < c*h

def shift (i p : Fin n) (X : Finset (Fin n)) := if p ∈ X then X else insert p (X.erase i)

theorem shift_inj (i p : Fin n) (X : Finset (Fin n)) (hi : i ∈ X) :
    shift p i (shift i p X) = X := by
  by_cases h : p ∈ X
  · simp [shift,h,hi]
  have hne : i ≠ p := by rintro rfl; contradiction
  have he : i ∉ insert p (X.erase i) := by simp [hne]
  simp [shift,h,he,erase_insert (show p ∉ X.erase i by simp [h]),insert_erase hi]

theorem degree_le (i : Fin n) (h : ∀ X ∈ E, i ∈ X → shift i p X ∈ E) :
    degree E i ≤ degree E p := by
  apply card_le_card_of_injOn (shift i p)
  · intro X hx
    obtain ⟨he,hi⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨h X he hi,?_⟩
    unfold shift
    split <;> simp_all only [mem_insert_self]
  · intro X hx Y hy he
    have e := congrArg (shift p i) he
    rwa [shift_inj i p X (mem_filter.mp hx).2,shift_inj i p Y (mem_filter.mp hy).2] at e

theorem avg_degree (W : Finset (Fin n)) (h : ∀ i ∈ W, degree E i ≤ degree E p) :
    ∑ X ∈ E, (X ∩ W).card ≤ W.card * degree E p := by
  have eq : ∑ X ∈ E, (X ∩ W).card = ∑ i ∈ W, degree E i := by
    unfold degree
    simp_rw [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun X _ => ?_
    rw [← card_filter]
    congr 1
    ext i
    simp [and_comm]
  rw [eq,← smul_eq_mul,← sum_const]
  exact sum_le_sum h

theorem shift_mem (hr : Right E) (hp : ∀ i, i ≤ p) (i : Fin n)
    (X : Finset (Fin n)) (hx : X ∈ E) (hi : i ∈ X) : shift i p X ∈ E := by
  unfold shift
  split
  · exact hx
  · next hh =>
    exact hr X hx i hi p (lt_of_le_of_ne (hp i) (by rintro rfl; contradiction)) hh

theorem shift_count {X : Finset (Fin n)} {i : Fin n} {W : Finset (Fin n)}
    (hi : i ∈ X) (hw : i ∈ W) (hp : p ∈ W) : (shift i p X ∩ W).card = (X ∩ W).card := by
  unfold shift
  split
  · rfl
  · next hh =>
    have e : insert p (X.erase i) ∩ W = insert p ((X ∩ W).erase i) := by
      ext
      simp only [mem_insert,mem_erase,mem_inter]
      grind
    rw [e,card_insert_of_notMem (by simp [hh]),card_erase_of_mem (mem_inter.mpr ⟨hi,hw⟩)]
    have := card_pos.mpr (show (X ∩ W).Nonempty from ⟨i,mem_inter.mpr ⟨hi,hw⟩⟩)
    omega

/-! ### Frequency of the last label above the sparse rank -/

noncomputable def bad (c : ℝ) (X : Finset (Fin n)) : Finset ℕ := by
  classical exact (range (n+1)).filter fun h => 0 < h ∧ c*h ≤ ((X ∩ suffix n h).card:ℝ)

theorem mem_bad {X : Finset (Fin n)} {h : ℕ} :
    h ∈ bad c X ↔ h ≤ n ∧ 0 < h ∧ c*h ≤ ((X ∩ suffix n h).card:ℝ) := by
  unfold bad; rw [mem_filter, mem_range, Nat.lt_succ_iff]

noncomputable def window (c : ℝ) (X : Finset (Fin n)) : ℕ := (bad c X).sup id

theorem window_mem {X : Finset (Fin n)} (h : ¬Thin c X) : window c X ∈ bad c X := by
  unfold Thin at h
  push Not at h
  obtain ⟨i,h0,hi,he⟩ := h
  obtain ⟨j,hj,e⟩ := exists_mem_eq_sup (bad c X) ⟨i,mem_bad.mpr ⟨hi,h0,he⟩⟩ id
  rwa [window,e]

theorem window_stable (hp : ∀ i, i ≤ p) {X : Finset (Fin n)} {i : Fin n} (hn : ¬Thin c X)
    (hi : i ∈ X) (hw : i ∈ suffix n (window c X)) :
    window c (shift i p X) = window c X := by
  have equiv (h : ℕ) (hl : window c X ≤ h) : h ∈ bad c (shift i p X) ↔ h ∈ bad c X := by
    have hit := suffix_mono hl hw
    have hp' : p ∈ suffix n h := by rw [mem_suffix] at hit ⊢; have := hp i; omega
    rw [mem_bad,mem_bad,shift_count hi hit hp']
  apply le_antisymm
  · apply Finset.sup_le
    intro h hh
    rcases le_total h (window c X) with he|he
    · exact he
    exact le_sup (f := id) ((equiv h he).mp hh)
  exact le_sup (f := id) ((equiv _ le_rfl).mpr (window_mem hn))

/-- A shifted family without `c`-thin members uses the last label with frequency at least `c`. -/
theorem rate_degree (hr : Right E) (hp : ∀ i, i ≤ p) (hs : ∀ X ∈ E, ¬Thin c X) :
    c*E.card ≤ degree E p := by
  let I := E.image (window c)
  let C := fun l => E.filter fun X => window c X = l
  have hdegree : degree E p = ∑ l ∈ I, degree (C l) p := by
    unfold degree C
    have e : Set.MapsTo (window c) (↑(E.filter fun X => p ∈ X) : Set _) I :=
      fun X hx => mem_image_of_mem _ (mem_filter.mp hx).1
    refine (card_eq_sum_card_fiberwise e).trans (sum_congr rfl fun l _ => ?_)
    simp [filter_filter,and_comm]
  rw [hdegree,card_eq_sum_card_image (window c) E]
  push_cast
  rw [mul_sum]
  refine sum_le_sum fun l hl => ?_
  obtain ⟨X,hx,hxl⟩ := mem_image.mp hl
  have hw := mem_bad.mp (window_mem (hs X hx))
  rw [hxl] at hw
  have lp : (0:ℝ) < l := by exact_mod_cast hw.2.1
  have low : ((C l).card:ℝ)*(c*l) ≤ ∑ A ∈ C l, ((A ∩ suffix n l).card:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun A ha => ?_
    obtain ⟨ha,e⟩ := mem_filter.mp ha
    have := (mem_bad.mp (window_mem (hs A ha))).2.2
    rwa [e] at this
  have up := avg_degree (E := C l) (p := p) (suffix n l) (by
    intro i hi
    refine degree_le i fun A ha hia => ?_
    obtain ⟨he,e⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨shift_mem hr hp i A he hia,
      (window_stable hp (hs A he) hia (by rw [e]; exact hi)).trans e⟩)
  rw [card_suffix hw.1] at up
  have up' : (∑ A ∈ C l, ((A ∩ suffix n l).card:ℝ)) ≤ l*degree (C l) p := by exact_mod_cast up
  apply le_of_mul_le_mul_left _ lp
  change (l:ℝ)*(c*(C l).card) ≤ _
  linarith

open EF.Weighted (deg rel layers deg_layers moment z S_pos)
/-- The ball comparison at a real rate `c`, for a row with its own weight `w` and cap `k`. -/
theorem rate_shadow {w ρ : ℝ} {k : ℕ} (hw : 0 < w) (hr : Right E)
    (hp : ∀ i, i ≤ p) (cap : ∀ X ∈ E, Thin c X → X.card ≤ k) (hn : 0 < n)
    (hk : (k:ℝ) ≤ c*n) (hf : deg w E p ≤ ρ*EF.weight w E) :
    EF.weight w E*(c-ρ) ≤ EF.S w n k*(c-z w n k) := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have h1 (i : ℕ) (hi : i ≤ k) :
      (n:ℝ)*(c*count E i - degree (layer i univ ∩ E) p) ≤ ThreeWise.bin n i * (c*n-i) := by
    have h := ThreeWise.total_degree (ThreeWise.layer_right hr i) hp
    rw [sum_const_nat (m := i) (fun X hx => (mem_powersetCard.mp (mem_inter.mp hx).1).2)] at h
    have h0 : (count E i:ℝ)*i ≤ (n:ℝ)*degree (layer i univ ∩ E) p := by exact_mod_cast h
    have h2 : 0 ≤ c*n-i := sub_nonneg.mpr (le_trans (by exact_mod_cast hi) hk)
    linarith only [h0,mul_le_mul_of_nonneg_right (ThreeWise.count_le E i) h2]
  have h2 (i : ℕ) (hi : k < i) : c*count E i - degree (layer i univ ∩ E) p ≤ 0 := by
    apply sub_nonpos.mpr
    exact rate_degree (ThreeWise.layer_right hr i) hp fun X hx hs => by
      obtain ⟨h,hx⟩ := mem_inter.mp hx
      have := cap X hx hs
      rw [(mem_powersetCard.mp h).2] at this
      omega
  have hh : (n:ℝ)*(c*EF.weight w E - deg w E p) ≤ c*n*EF.S w n k - moment w n k 1 := by
    rw [layers w E (show n ≤ k+n by omega),deg_layers w E p (show n ≤ k+n by omega),
      mul_sum,← sum_sub_distrib,mul_sum,show range (k+n+1) = range (k+1+n) by congr 1; omega,
      sum_range_add]
    refine add_le_of_le_of_nonpos ?_ (sum_nonpos fun i _ => by
      rw [← mul_assoc c,← sub_mul]
      exact mul_nonpos_of_nonneg_of_nonpos np.le
        (mul_nonpos_of_nonpos_of_nonneg (h2 _ (by omega)) (by positivity)))
    unfold EF.S moment
    rw [mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    have b := mul_le_mul_of_nonneg_right (h1 i (by rw [mem_range] at hi; omega))
      (show 0 ≤ w^i by positivity)
    unfold ThreeWise.bin at b
    linarith only [b]
  have ez : z w n k*(n*EF.S w n k) = moment w n k 1 :=
    div_mul_cancel₀ _ (mul_pos np (S_pos hw _ _)).ne'
  apply le_of_mul_le_mul_left _ np
  rw [← ez] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hf np.le]

/-! ### Suffix budget with different rates -/

variable {r u : ℕ} {G : Fin r → Family n}

theorem thin_budget (hs : ∀ i, Right (G i)) (hu : UnionBound u G) (X : Fin r → PointSet n)
    (hx : ∀ i, X i ∈ G i) (c : Fin r → ℝ) (hc : ∑ i, c i ≤ 1) (ht : ∀ i, Thin (c i) (X i)) :
    ∑ i, (X i).card ≤ u := by
  obtain ⟨h,hn,hh⟩ := EF.prefix_of_right hs hu X hx
  have b : ∑ i, (X i ∩ suffix n h).card ≤ h := by
    rcases Nat.eq_zero_or_pos h with e | h0
    · have e0 : suffix n h = ∅ := card_eq_zero.mp ((card_suffix hn).trans e)
      simp [e0]
    have : (∑ i, ((X i ∩ suffix n h).card:ℝ)) ≤ 1*h :=
      (sum_le_sum fun i _ => (ht i h h0 hn).le).trans
        ((sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg h)))
    rw [one_mul] at this
    exact_mod_cast this
  have eq (i) : (X i).card = (X i ∩ suffix n h).card + (X i \ suffix n h).card :=
    (card_inter_add_card_sdiff _ _).symm
  simp_rw [eq,sum_add_distrib]
  omega

/-! ### Reflection of row-dependent length -/

def flipAt (X : Finset (Fin n)) (h : ℕ) := (X \ suffix n h) ∪ (suffix n h \ X)

theorem flip_twice (X : Finset (Fin n)) (h : ℕ) : flipAt (flipAt X h) h = X := by
  ext
  simp only [flipAt,mem_union,mem_sdiff]
  tauto

theorem flip_initial (X : Finset (Fin n)) {i h : ℕ} (le : i ≤ h) (hn : h ≤ n) :
    (flipAt X h ∩ suffix n i).card + (X ∩ suffix n i).card = i := by
  have eq : flipAt X h ∩ suffix n i = suffix n i \ X := by
    ext x
    have sub : x ∈ suffix n i → x ∈ suffix n h := fun hx => suffix_mono le hx
    simp only [flipAt,mem_inter,mem_union,mem_sdiff]
    tauto
  rw [eq,inter_comm X,card_sdiff_add_card_inter,card_suffix (by omega)]

/-- Twice the count exceeds the length by more than `m`. -/
def Hit (X : Finset (Fin n)) (m h : ℕ) : Prop := h ≤ n ∧ h + m < 2*(X ∩ suffix n h).card

theorem first_hit {X : Finset (Fin n)} {m : ℕ} (he : ∃ h, Hit X m h) :
    ∃ h, Hit X m h ∧ (∀ i < h, ¬Hit X m i) ∧ (flipAt X h).card + m+1 = X.card := by
  classical
  let h := Nat.find he
  have hh : Hit X m h := Nat.find_spec he
  have least : ∀ i < h, ¬Hit X m i := fun _ hi => Nat.find_min he hi
  refine ⟨h,hh,least,?_⟩
  obtain ⟨hn,ht⟩ := hh
  have hp : 0 < h := by
    have := card_le_card (show X ∩ suffix n h ⊆ suffix n h from inter_subset_right)
    rw [card_suffix hn] at this
    omega
  have prev := least (h-1) (by omega)
  unfold Hit at prev
  have inc : (X ∩ suffix n h).card ≤ (X ∩ suffix n (h-1)).card + 1 := by
    have sub : X ∩ suffix n h ⊆ (X ∩ suffix n (h-1)) ∪ (suffix n h \ suffix n (h-1)) := by
      intro x
      simp only [mem_inter,mem_union,mem_sdiff]
      tauto
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    rw [card_sdiff_of_subset (suffix_mono (by omega)),card_suffix hn,card_suffix (by omega)]
    omega
  unfold flipAt
  rw [card_union_of_disjoint (by
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1)]
  have h1 := card_sdiff_add_card_inter X (suffix n h)
  have h2 := card_sdiff_add_card_inter (suffix n h) X
  rw [inter_comm,card_suffix hn] at h2
  omega

/-- Reflection length `a` for row `i` when the other rows have total rate at most `1/(a+1)`. -/
theorem long_reflection (hr : 2 ≤ r) (hs : ∀ j, Right (G j)) {K : Fin r → ℕ}
    (hu : UnionBound (∑ j, K j) G) (W : Fin r → PointSet n) (hW : ∀ j, W j ∈ G j)
    (cW : ∀ j, (W j).card = K j) (c : Fin r → ℝ) (tW : ∀ j, Thin (c j) (W j))
    (i : Fin r) {a : ℕ} (ha : 1 ≤ a) (hc : ((a:ℝ)+1)*∑ j ∈ univ.erase i, c j ≤ 1)
    {s : ℕ} (hp : 0 < s) :
    (a*s < K i → count (G i) (K i+s) ≤ n.choose (K i-a*s-1)) ∧
    (K i ≤ a*s → count (G i) (K i+s) = 0) := by
  have hit (X) (hx : X ∈ G i) (cx : X.card = K i+s) : ∃ h, Hit X ((a+1)*s) h := by
    let Y := Function.update W i X
    have hy (j) : Y j ∈ G j := by
      by_cases h : j = i
      · subst j; simpa [Y] using hx
      simpa [Y,h] using hW j
    obtain ⟨h,hn,hh⟩ := EF.prefix_of_right hs hu Y hy
    let J := (univ : Finset (Fin r)).erase i
    have sum : (∑ j, (Y j).card) = (∑ j, K j)+s := by
      rw [← add_sum_erase _ (fun j => (Y j).card) (mem_univ i),← add_sum_erase _ K (mem_univ i)]
      have hj : (∑ j ∈ univ.erase i, (Y j).card) = ∑ j ∈ univ.erase i, K j :=
        sum_congr rfl fun j hj => by simp [Y,(mem_erase.mp hj).1,cW]
      rw [hj,show Y i = X from Function.update_self ..,cx]
      exact add_right_comm _ _ _
    have eq : (∑ j, (Y j \ suffix n h).card) + ∑ j, (Y j ∩ suffix n h).card = (∑ j, K j)+s := by
      rw [← sum_add_distrib]
      simp_rw [card_sdiff_add_card_inter]
      exact sum
    have ht : 0 < h := by
      by_contra! h0
      have e := card_eq_zero.mp ((card_suffix hn).trans (by omega : h = 0))
      simp only [e,sdiff_empty] at hh
      omega
    have jn : J.Nonempty := card_pos.mp (by simp [J]; omega)
    have strict : (∑ j ∈ J, ((Y j ∩ suffix n h).card:ℝ)) < (∑ j ∈ J, c j)*h := by
      rw [sum_mul]
      refine sum_lt_sum_of_nonempty jn fun j hj => ?_
      simp only [Y,Function.update_of_ne (mem_erase.mp hj).1]
      exact tW j h ht hn
    rw [← add_sum_erase _ (fun j => (Y j ∩ suffix n h).card) (mem_univ i),
      show Y i = X from Function.update_self ..] at eq
    have big : h+s ≤ (X ∩ suffix n h).card + ∑ j ∈ J, (Y j ∩ suffix n h).card := by
      unfold J; omega
    have big' : (h:ℝ)+s ≤ (X ∩ suffix n h).card + ∑ j ∈ J, ((Y j ∩ suffix n h).card:ℝ) := by
      exact_mod_cast big
    have lh : ((X ∩ suffix n h).card:ℝ) ≤ h := by
      have := card_le_card (show X ∩ suffix n h ⊆ suffix n h from inter_subset_right)
      rw [card_suffix hn] at this
      exact_mod_cast this
    have hpos : (0:ℝ) < h := by exact_mod_cast ht
    have a1 : (1:ℝ) ≤ a := by exact_mod_cast ha
    have o : ((a:ℝ)+1)*(∑ j ∈ J, ((Y j ∩ suffix n h).card:ℝ)) < h := by
      have h1 := mul_lt_mul_of_pos_left strict (show (0:ℝ) < a+1 by positivity)
      have h2 := mul_le_mul_of_nonneg_right hc hpos.le
      change ((a:ℝ)+1)*(∑ j ∈ J, c j)*h ≤ _ at h2
      linarith
    have b1 := mul_le_mul_of_nonneg_left big' (show (0:ℝ) ≤ a+1 by positivity)
    have b2 : ((a:ℝ)+1)*s < h := by
      have := mul_le_mul_of_nonneg_left lh (show (0:ℝ) ≤ a+1 by positivity)
      linarith
    have b3 := mul_le_mul_of_nonneg_left b2.le (show (0:ℝ) ≤ a-1 by linarith)
    refine ⟨h,hn,?_⟩
    have fin : (h:ℝ)+((a:ℝ)+1)*s < 2*(X ∩ suffix n h).card := by
      apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ a+1 by positivity)
      linarith
    exact_mod_cast fin
  let L := layer (K i+s) univ ∩ G i
  have hits (X) (hx : X ∈ L) := first_hit (hit X (mem_inter.mp hx).2
    (mem_powersetCard.mp (mem_inter.mp hx).1).2)
  have em : (a+1)*s = a*s+s := by ring
  constructor
  · intro hlt
    choose h ht hl he using hits
    rw [show n.choose (K i-a*s-1) = (layer (K i-a*s-1) (univ : Finset (Fin n))).card by
      rw [card_powersetCard,card_fin]]
    unfold ThreeWise.count
    apply card_le_card_of_injective (f := fun X : ↥L =>
      (⟨flipAt X.1 (h X.1 X.2),mem_powersetCard.mpr ⟨subset_univ _,by
        have := he X.1 X.2
        have := (mem_powersetCard.mp (mem_inter.mp X.2).1).2
        omega⟩⟩ : ↥(layer (K i-a*s-1) (univ : Finset (Fin n)))))
    intro X Y eq
    have e : flipAt X.1 (h X.1 X.2) = flipAt Y.1 (h Y.1 Y.2) := congrArg Subtype.val eq
    have le (A B : ↥L) (e : flipAt A.1 (h A.1 A.2) = flipAt B.1 (h B.1 B.2)) :
        h B.1 B.2 ≤ h A.1 A.2 := by
      by_contra! lt
      obtain ⟨hn,hh⟩ := ht A.1 A.2
      have d := flip_initial A.1 (le_refl _) hn
      rw [e] at d
      have d' := flip_initial B.1 lt.le (ht B.1 B.2).1
      exact hl B.1 B.2 _ lt ⟨hn,by omega⟩
    have heq := le_antisymm (le X Y e) (le Y X e.symm)
    rw [heq] at e
    exact Subtype.ext (by simpa only [flip_twice] using congrArg (fun W => flipAt W (h X.1 X.2)) e)
  · intro hle
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro X hx
    obtain ⟨_,_,_,e⟩ := hits X hx
    have := (mem_powersetCard.mp (mem_inter.mp hx).1).2
    omega

end Unequal
