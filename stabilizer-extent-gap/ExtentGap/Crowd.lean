module
public import ExtentGap.Common
public import ExtentGap.Collision

noncomputable section
@[expose] public section
open Classical Finset Module
namespace ExtentGap
variable {ι : Type} [Fintype ι] {k j m p d s : ℕ}

/-- A code of dimension at most d is covered by a span of d vectors,
using zero padding when there are fewer basis vectors. -/
private theorem crowd_cover (H : BCode (Fin j)) (hd : dim H ≤ d) :
    ∃ f : Fin d → BinarySpace j, H ≤ Submodule.span F (Set.range f) := by
  let f := fun i : Fin d => if h : i.val < dim H then
    (finBasis F H ⟨i.val,h⟩).val else 0
  refine ⟨f,?_⟩
  have e : Submodule.span F (Set.range (H.subtype ∘ finBasis F H)) = H := by
    rw [Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  apply e.ge.trans
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨i.castLE hd,by simp [f,show i.val < dim H from i.isLt]⟩

/-- Project off H. The discarded component identifies a point within each
fiber, and two labels with difference in H project to the same label. -/
private theorem crowd_projection (H : BCode (Fin j)) :
    ∃ π : Bits j → Bits j, AffineMap π ∧
      (∀ y, (univ.filter fun x => π x = y).card ≤ 2^dim H) ∧
      ∀ x y, vec x + vec y ∈ H → π x = π y := by
  obtain ⟨a,ha⟩ := H.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr H.subtype_injective)
  let P := LinearMap.id - H.subtype.comp a
  let π := fun x : Bits j => bits (P (vec x))
  refine ⟨π,?_,?_,?_⟩
  · intro x y z
    simp [π]
  · intro y
    rw [← code_card H,← card_univ]
    apply card_le_card_of_injOn (fun x => a (vec x)) (fun _ _ => mem_univ _)
    intro x hx z hz h
    have he := congrArg vec ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm)
    change vec (bits (P (vec x))) = vec (bits (P (vec z))) at he
    rw [vec_bits,vec_bits] at he
    change vec x - (a (vec x)).val = vec z - (a (vec z)).val at he
    change a (vec x) = a (vec z) at h
    rw [h] at he
    exact vec_inj (sub_left_inj.mp he)
  · intro x y h
    have hz : P (vec x + vec y) = 0 := by
      have he : a (vec x + vec y) = ⟨_,h⟩ := DFunLike.congr_fun ha ⟨_,h⟩
      change vec x + vec y - (a (vec x + vec y)).val = 0
      rw [he,sub_self]
    rw [map_add] at hz
    exact congrArg bits (add_right_cancel (hz.trans (cancel_two (P (vec y))).symm))

private theorem crowd_compose (g : Bits k → Bits j) (hg : AffineMap g)
    (hf : ∀ y, (univ.filter fun x => g x = y).card ≤ 2^(k-j))
    (f : Fin d → BinarySpace j) :
    ∃ π : Bits k → Bits j, AffineMap π ∧
      (∀ y, (univ.filter fun x => π x = y).card ≤ 2^(k-j+d)) ∧
      ∀ x y, vec (g x) + vec (g y) ∈ Submodule.span F (Set.range f) → π x = π y := by
  obtain ⟨a,ha,hc,he⟩ := crowd_projection (Submodule.span F (Set.range f))
  refine ⟨a ∘ g,fun x y z => (congrArg a (hg x y z)).trans (ha _ _ _),?_,
    fun x y => he (g x) (g y)⟩
  intro y
  have hle := (finrank_range_le_card (R := F) f).trans_eq (Fintype.card_fin _)
  rw [pow_add]
  apply le_trans _ (Nat.mul_le_mul_left _ ((hc y).trans (Nat.pow_le_pow_right (by decide) hle)))
  apply card_le_mul_card_image_of_maps_to (f := g)
  · exact fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  · intro x _
    exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hf x)

/-- Use a maximal family size in the union bound, keeping the moment
estimate in natural numbers without taking roots. -/
private theorem crowd_union (g : Bits k → Bits j) (hg : AffineMap g)
    (hf : ∀ y, (univ.filter fun x => g x = y).card ≤ 2^(k-j))
    (Z : ℕ) (h : ∀ a : Bits k → Bits j, AffineMap a →
      (∀ y, (univ.filter fun x => a x = y).card ≤ 2^(k-j+d)) →
      (univ.filter fun X : ι → Bits k => balanced X ∧ Paired p (a ∘ X)).card ^ m ≤ Z) :
    (univ.filter fun X : ι → Bits k => balanced X ∧ Crowded p d (g ∘ X)).card ^ m ≤
      (2^(j*d))^m * Z := by
  choose a ha hc he using fun f : Fin d → BinarySpace j => crowd_compose g hg hf f
  let T := fun f => univ.filter fun X : ι → Bits k => balanced X ∧ Paired p (a f ∘ X)
  have hsub : (univ.filter fun X : ι → Bits k => balanced X ∧ Crowded p d (g ∘ X)) ⊆
      univ.biUnion T := by
    intro X hX
    obtain ⟨hbal,H,hd,e,hpairs⟩ := (mem_filter.mp hX).2
    obtain ⟨f,hf'⟩ := crowd_cover H hd
    exact mem_biUnion.mpr ⟨f,mem_univ _,mem_filter.mpr ⟨mem_univ _,hbal,e,
      fun i => he f _ _ (hf' (hpairs i))⟩⟩
  obtain ⟨b,_,hb⟩ := exists_max_image univ (fun f => (T f).card) univ_nonempty
  have hsum : (univ.biUnion T).card ≤ 2^(j*d) * (T b).card := by
    apply card_biUnion_le.trans
    apply (sum_le_sum hb).trans
    simp [BinarySpace,ZMod.card,← pow_mul]
  apply (Nat.pow_le_pow_left ((card_le_card hsub).trans hsum) m).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (h (a b) (ha b) (hc b))

/-- Count balanced tuples with p disjoint pairs of projected differences
in some subspace of dimension at most d. -/
theorem crowd_count (g : Bits k → Bits j) (hg : AffineMap g)
    (hf : ∀ y, (univ.filter fun x => g x = y).card ≤ 2^(k-j))
    (ht : Fintype.card ι = 2*m) (hp : p ≤ m) (hm : 0 < m) (hs : 0 < s)
    (hs' : m ≤ s^2) (hk : 2*(k-j+d) + 4*s ≤ k) :
    (univ.filter (fun X : ι → Bits k => balanced X ∧ Crowded p d (g ∘ X))).card ^ m ≤
      (2^(j*d) * (2*m)^(2*p) * 2^((k+1)*p))^m * momentCount k m ^ (m-p) := by
  rw [mul_assoc (2^(j*d)), mul_pow (2^(j*d)),mul_assoc ((2^(j*d))^m)]
  exact crowd_union g hg hf _ (fun a ha hc => collision_count a ha hc ht hp hm hs hs' hk)

end ExtentGap
