module
public import CrossMany.Beta
@[expose] public section
noncomputable section
open EF Finset Unequal
open ThreeWise (degree)
namespace CrossMany.Prefix
variable {n k l : ℕ} {E : Family n} {X : PointSet n} {c : ℝ} {p : Fin n}

def band (n k l : ℕ) := suffix n (k+l) \ suffix n k
def Slim (c : ℝ) (k : ℕ) (X : PointSet n) :=
  ∀ l, 0 < l → k+l ≤ n → ((X ∩ band n k l).card:ℝ) < c*l
def Edge (k : ℕ) (p : Fin n) := p.val+k+1 = n

theorem edge_exists (hk : k < n) : ∃ p : Fin n, Edge k p :=
  ⟨⟨n-k-1,by omega⟩,by unfold Edge; simp; omega⟩

@[simp] theorem mem_band {i : Fin n} :
    i ∈ band n k l ↔ n ≤ i.val+(k+l) ∧ i.val+k < n := by
  simp [band]

theorem card_band (h : k+l ≤ n) : (band n k l).card = l := by
  rw [band,card_sdiff_of_subset (suffix_mono (by omega)),card_suffix h,card_suffix (by omega)]
  omega

theorem band_mono {s : ℕ} (h : l ≤ s) : band n k l ⊆ band n k s :=
  sdiff_subset_sdiff (suffix_mono (by omega)) Subset.rfl

theorem slim_subset {Y : PointSet n} (h : Slim c k X)
    (sub : Y \ suffix n k ⊆ X) : Slim c k Y := by
  intro s hs sm
  apply lt_of_le_of_lt _ (h s hs sm)
  have e : Y ∩ band n k s ⊆ X ∩ band n k s := fun y hy =>
    mem_inter.mpr ⟨sub (mem_sdiff.mpr ⟨(mem_inter.mp hy).1,
      (mem_sdiff.mp (mem_inter.mp hy).2).2⟩),(mem_inter.mp hy).2⟩
  exact_mod_cast card_le_card e

-- The window argument from Unequal.Rates, restricted to the prefix.
open scoped Classical in
def crossings (c : ℝ) (k : ℕ) (X : PointSet n) :=
  (range (n+1)).filter fun l => k+l ≤ n ∧ 0 < l ∧ c*l ≤ ((X ∩ band n k l).card:ℝ)

theorem mem_crossings : l ∈ crossings c k X ↔
    k+l ≤ n ∧ 0 < l ∧ c*l ≤ ((X ∩ band n k l).card:ℝ) := by
  unfold crossings
  rw [mem_filter,mem_range]
  exact and_iff_right_of_imp (fun h => by omega)

def last (c : ℝ) (k : ℕ) (X : PointSet n) := (crossings c k X).sup id

theorem last_mem (h : ¬Slim c k X) : last c k X ∈ crossings c k X := by
  unfold Slim at h
  push Not at h
  obtain ⟨i,h0,hi,he⟩ := h
  obtain ⟨j,hj,e⟩ := exists_mem_eq_sup (crossings c k X)
    ⟨i,mem_crossings.mpr ⟨hi,h0,he⟩⟩ id
  rwa [last,e]

theorem stable (hp : Edge k p) {i : Fin n} (hn : ¬Slim c k X)
    (hi : i ∈ X) (hw : i ∈ band n k (last c k X)) :
    last c k (Unequal.shift i p X) = last c k X := by
  have equiv (s : ℕ) (hl : last c k X ≤ s) :
      s ∈ crossings c k (Unequal.shift i p X) ↔ s ∈ crossings c k X := by
    have hit := band_mono hl hw
    have h0 := (mem_crossings.mp (last_mem hn)).2.1
    have hp' : p ∈ band n k s := mem_band.mpr (by unfold Edge at hp; omega)
    rw [mem_crossings,mem_crossings,shift_count hi hit hp']
  apply le_antisymm
  · apply Finset.sup_le
    intro s hs
    rcases le_total s (last c k X) with he|he
    · exact he
    exact le_sup (f := id) ((equiv s he).mp hs)
  exact le_sup (f := id) ((equiv _ le_rfl).mpr (last_mem hn))

theorem last_degree (hp : Edge k p)
    (hr : ∀ i : Fin n, i ≤ p → ∀ X ∈ E, i ∈ X → Unequal.shift i p X ∈ E)
    (hs : ∀ X ∈ E, ¬ Slim c k X) : c*E.card ≤ degree E p := by
  let I := E.image (last c k)
  let C := fun l => E.filter fun X => last c k X = l
  have hdegree : degree E p = ∑ l ∈ I, degree (C l) p := by
    unfold degree C
    have e : Set.MapsTo (last c k) (↑(E.filter fun X => p ∈ X) : Set _) I :=
      fun X hx => mem_image_of_mem _ (mem_filter.mp hx).1
    refine (card_eq_sum_card_fiberwise e).trans (sum_congr rfl fun l _ => ?_)
    simp [filter_filter,and_comm]
  rw [hdegree,card_eq_sum_card_image (last c k) E]
  push_cast
  rw [mul_sum]
  refine sum_le_sum fun l hl => ?_
  obtain ⟨X,hx,hxl⟩ := mem_image.mp hl
  have hw := mem_crossings.mp (last_mem (hs X hx))
  rw [hxl] at hw
  have lp : (0:ℝ) < l := by exact_mod_cast hw.2.1
  have low : ((C l).card:ℝ)*(c*l) ≤ ∑ A ∈ C l, ((A ∩ band n k l).card:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun A ha => ?_
    obtain ⟨ha,e⟩ := mem_filter.mp ha
    have := (mem_crossings.mp (last_mem (hs A ha))).2.2
    rwa [e] at this
  have up := avg_degree (E := C l) (p := p) (band n k l) (by
    intro i hi
    refine degree_le i fun A ha hia => ?_
    obtain ⟨he,e⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hr i (by have := (mem_band.mp hi).2; unfold Edge at hp; omega) A he hia,
      (stable hp (hs A he) hia (by rw [e]; exact hi)).trans e⟩)
  rw [card_band hw.1] at up
  have up' : (∑ A ∈ C l, ((A ∩ band n k l).card:ℝ)) ≤ l*degree (C l) p := by exact_mod_cast up
  apply le_of_mul_le_mul_left _ lp
  change (l:ℝ)*(c*(C l).card) ≤ _
  linarith

theorem shift_card {i : Fin n} (hi : i ∈ X) :
    (Unequal.shift i p X).card = X.card := by
  unfold Unequal.shift
  split
  · rfl
  next h =>
    rw [card_insert_of_notMem (by simp [h]),card_erase_of_mem hi]
    have := card_pos.mpr (show X.Nonempty from ⟨i,hi⟩)
    omega

theorem shift_pattern (hp : Edge k p) {i : Fin n} (le : i ≤ p) (X : PointSet n) :
    Unequal.shift i p X ∩ suffix n k = X ∩ suffix n k := by
  ext j
  unfold Edge at hp
  unfold Unequal.shift
  split
  · rfl
  simp only [mem_inter,mem_insert,mem_erase,mem_suffix]
  grind

theorem shift_in (hr : Right E) {i : Fin n} (le : i ≤ p) (hx : X ∈ E) (hi : i ∈ X) :
    Unequal.shift i p X ∈ E := by
  unfold Unequal.shift
  split
  · exact hx
  next f => exact hr X hx i hi p (lt_of_le_of_ne le (by rintro rfl; contradiction)) f

theorem slim_budget {r t : ℕ} {G : Fin r → Family n} {X : Fin r → PointSet n}
    (hs : ∀ i, Right (G i)) (hu : UnionBound t G)
    (hx : ∀ i, X i ∈ G i) {b : Fin r → ℝ} (hc : ∑ i, b i ≤ 1)
    (ht : ∀ i, Slim (b i) k (X i))
    (dis : ∀ i j, i ≠ j → Disjoint (X i ∩ suffix n k) (X j ∩ suffix n k)) :
    ∑ i, (X i).card ≤ t := by
  obtain ⟨s,sm,u⟩ := prefix_of_right hs hu X hx
  have small (j) (jk : j ≤ k) (jm : j ≤ n) : ∑ i, (X i ∩ suffix n j).card ≤ j := by
    let f := fun i => X i ∩ suffix n j
    have le (i) : f i ⊆ X i ∩ suffix n k := inter_subset_inter Subset.rfl (suffix_mono jk)
    have e : (univ.biUnion f).card = ∑ i, (f i).card :=
      card_biUnion fun i _ l _ ne => (dis i l ne).mono (le i) (le l)
    rw [show (∑ i, (X i ∩ suffix n j).card) = _ from e.symm,← card_suffix jm]
    exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)
  have y : ∑ i, (X i ∩ suffix n s).card ≤ s := by
    rcases le_or_gt s k with e|e
    · exact small _ e sm
    let j := s-k
    have jk : k+j = s := by unfold j; omega
    have b : ∑ i, ((X i ∩ band n k j).card:ℝ) ≤ 1*j :=
      (sum_le_sum fun i _ => (ht i j (by omega) (by omega)).le).trans
        ((sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg j)))
    rw [one_mul] at b
    have g : ∑ i, (X i ∩ band n k j).card ≤ j := by exact_mod_cast b
    have a (i) : (X i ∩ suffix n s).card =
        (X i ∩ suffix n k).card+(X i ∩ band n k j).card := by
      have eq : (X i ∩ suffix n s) \ suffix n k = X i ∩ band n k j := by
        ext; simp only [band,jk,mem_sdiff,mem_inter]; tauto
      have v := card_inter_add_card_sdiff (X i ∩ suffix n s) (suffix n k)
      rw [eq,inter_assoc,inter_eq_right.mpr (suffix_mono e.le)] at v
      exact v.symm
    simp_rw [a,sum_add_distrib]
    exact (Nat.add_le_add (small k le_rfl (by omega)) g).trans_eq jk
  have b := sum_le_sum (s := (univ : Finset (Fin r))) (fun i _ =>
    (card_inter_add_card_sdiff (X i) (suffix n s)).ge)
  rw [sum_add_distrib] at b
  omega
end CrossMany.Prefix
