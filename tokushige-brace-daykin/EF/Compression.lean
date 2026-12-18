module

public import EF.Union
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! Simultaneous down-compression for XOR traces, following the direct
argument in review/uniform.md (Cambie–Girão–Kang, Lemma 2.1). -/
open Finset
namespace EF
variable {n r u : ℕ} {x y : Fin n} {A B : PointSet n} {G : Family n}

def lower (x : Fin n) (G : Family n) (A : PointSet n) :=
  if A.erase x ∈ G then A else A.erase x

def compress (x : Fin n) (G : Family n) := G.image (lower x G)

theorem lower_inj (x : Fin n) (G : Family n) :
    Set.InjOn (lower x G) (G : Set (PointSet n)) := by
  intro A ha B hb he
  change A ∈ G at ha
  change B ∈ G at hb
  unfold lower at he
  split at he <;> split at he
  · exact he
  · subst A; contradiction
  · subst B; contradiction
  · have h1 : x ∈ A := by
      by_contra hn
      rw [erase_eq_of_notMem hn] at *
      contradiction
    have h2 : x ∈ B := by
      by_contra hn
      rw [erase_eq_of_notMem hn] at *
      contradiction
    exact (insert_erase h1).symm.trans ((congrArg (insert x) he).trans (insert_erase h2))

@[simp] theorem card_compress (x : Fin n) (G : Family n) :
    (compress x G).card = G.card := card_image_of_injOn (lower_inj x G)

theorem lower_off (G : Family n) (A : PointSet n) (hy : y ≠ x) :
    y ∈ lower x G A ↔ y ∈ A := by unfold lower; split <;> simp [hy]

theorem lower_double (_ha : A ∈ G) (hx : x ∈ lower x G A) : A.erase x ∈ G ∧ x ∈ A := by
  unfold lower at hx
  split at hx
  · exact ⟨by assumption,hx⟩
  · simp at hx

theorem xor_off {X Y : Fin r → PointSet n} (h : ∀ i, y ∈ X i ↔ y ∈ Y i) :
    y ∈ xorSet X ↔ y ∈ xorSet Y := by
  have he : (univ.filter fun i => y ∈ X i) = (univ.filter fun i => y ∈ Y i) := by
    ext i; simp [h]
  simp only [xorSet,mem_filter,he]

theorem xor_toggle (X : Fin r → PointSet n) (j : Fin r) (hx : x ∈ X j) :
    x ∈ xorSet (Function.update X j ((X j).erase x)) ↔ x ∉ xorSet X := by
  let H := univ.filter fun i => x ∈ X i
  have hj : j ∈ H := by simp [H,hx]
  have he : (univ.filter fun i => x ∈ Function.update X j ((X j).erase x) i) = H.erase j := by
    ext i
    by_cases hi : i = j
    · subst i; simp
    · simp [H,hi]
  have := card_pos.mpr ⟨j,hj⟩
  simp only [xorSet,mem_filter,mem_univ,true_and,he,card_erase_of_mem hj]
  change (H.card - 1) % 2 = 1 ↔ ¬ H.card % 2 = 1
  omega

theorem VCLe.compress_all {F : Fin r → Family n} (h : VCLe u F) (x : Fin n) :
    VCLe u (fun i => compress x (F i)) := by
  intro U hu
  apply h
  intro V hv
  let T := if x ∈ U then insert x V else V
  have ht : T ⊆ U := by unfold T; split; exact insert_subset (by assumption) hv; exact hv
  obtain ⟨Y,hy,he⟩ := hu T ht
  choose X hx hl using fun i => mem_image.mp (hy i)
  have off (y : Fin n) (hne : y ≠ x) : y ∈ xorSet X ∩ U ↔ y ∈ V := by
    have hh : y ∈ xorSet X ↔ y ∈ xorSet Y :=
      xor_off fun i => by rw [← hl i,lower_off _ _ hne]
    rw [mem_inter,hh,← mem_inter,he]
    unfold T; split <;> simp [hne]
  by_cases ok : x ∈ xorSet X ∩ U ↔ x ∈ V
  · refine ⟨X,hx,?_⟩
    ext y
    by_cases e : y = x
    · subst y; exact ok
    exact off y e
  have hu' : x ∈ U := by
    by_contra hn
    exact ok (by simp [hn,show x ∉ V from fun h => hn (hv h)])
  have hxy : x ∈ xorSet Y := (mem_inter.mp (show x ∈ xorSet Y ∩ U by rw [he]; simp [T,hu'])).1
  obtain ⟨j,hj⟩ := mem_biUnion.mp (xor_subset Y hxy)
  have hd := lower_double (hx j) (show x ∈ lower x (F j) (X j) by rw [hl]; exact hj.2)
  refine ⟨Function.update X j ((X j).erase x),?_,?_⟩
  · intro i
    by_cases hij : i = j
    · subst i; simpa using hd.1
    simpa [hij] using hx i
  ext y
  by_cases e : y = x
  · subst y
    simp only [mem_inter,hu',and_true,xor_toggle X j hd.2] at ok ⊢
    tauto
  have eq : y ∈ xorSet (Function.update X j ((X j).erase x)) ↔ y ∈ xorSet X := by
    apply xor_off
    intro i
    by_cases hi : i = j
    · subst i; simp [e]
    simp [hi]
  rw [mem_inter,eq,← mem_inter]
  exact off y e

def mass (G : Family n) := ∑ A ∈ G, A.card

theorem mass_compress (x : Fin n) (G : Family n) :
    mass (compress x G) ≤ mass G ∧
    (mass (compress x G) = mass G → ∀ A ∈ G, A.erase x ∈ G) := by
  unfold mass compress
  rw [sum_image (lower_inj x G)]
  have le (A : PointSet n) (_ : A ∈ G) : (lower x G A).card ≤ A.card := by
    unfold lower
    split
    · exact le_rfl
    exact card_le_card (erase_subset _ _)
  refine ⟨sum_le_sum le,?_⟩
  intro he A ha
  by_contra hn
  have hx : x ∈ A := by
    by_contra h
    rw [erase_eq_of_notMem h] at hn
    contradiction
  apply ne_of_lt (sum_lt_sum le ⟨A,ha,?_⟩) he
  rw [lower,if_neg hn]
  exact card_erase_lt_of_mem hx

def Downward (G : Family n) : Prop := ∀ A ∈ G, ∀ B ⊆ A, B ∈ G

theorem downward_of_erase (h : ∀ x, ∀ A ∈ G, A.erase x ∈ G) : Downward G := by
  intro A ha B hb
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases eq : A ⊆ B
    · rwa [Subset.antisymm hb eq]
    obtain ⟨x,hx,hn⟩ := not_subset.mp eq
    exact ih _ (erase_ssubset hx) (h x A ha) (subset_erase.mpr ⟨hb,hn⟩)

theorem compressed_exists (F : Fin r → Family n) (h : VCLe u F) :
    ∃ G : Fin r → Family n, VCLe u G ∧ (∀ i, (G i).card = (F i).card) ∧
      ∀ i, Downward (G i) := by
  classical
  let good := univ.filter fun G : Fin r → Family n =>
    VCLe u G ∧ ∀ i, (G i).card = (F i).card
  have hf : F ∈ good := mem_filter.mpr ⟨mem_univ _,h,fun _ => rfl⟩
  obtain ⟨G,hg,hmin⟩ := exists_min_image good (fun G => ∑ i, mass (G i)) ⟨F,hf⟩
  obtain ⟨hv,hc⟩ := (mem_filter.mp hg).2
  refine ⟨G,hv,hc,fun i => downward_of_erase fun x => (mass_compress x (G i)).2 ?_⟩
  have hm := hmin (fun j => compress x (G j)) (mem_filter.mpr
    ⟨mem_univ _,hv.compress_all x,fun j => (card_compress _ _).trans (hc j)⟩)
  refine le_antisymm (mass_compress _ _).1 (le_of_not_gt fun hlt => ?_)
  exact (not_lt_of_ge hm) (sum_lt_sum (fun j _ => (mass_compress x (G j)).1)
    ⟨i,mem_univ _,hlt⟩)

theorem VCLe.union_of_down {F : Fin r → Family n} (h : VCLe u F)
    (hd : ∀ i, Downward (F i)) : UnionBound u F := by
  classical
  intro X hx
  apply h
  intro V hv
  have witness (v : V) : ∃ i, v.val ∈ X i := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (hv v.property)
    exact ⟨i,hi⟩
  choose owner ho using witness
  let Y (i : Fin r) := V.filter fun v => ∃ h : v ∈ V, owner ⟨v,h⟩ = i
  have sub (i) : Y i ⊆ X i := by
    intro v h
    obtain ⟨hv,he⟩ := (mem_filter.mp h).2
    rw [← he]
    exact ho _
  refine ⟨Y, fun i => hd i _ (hx i) _ (sub i),?_⟩
  ext v
  by_cases hmem : v ∈ V
  · have he : (univ.filter fun i => v ∈ Y i) = {owner ⟨v,hmem⟩} := by
      ext i; simp [Y,hmem,eq_comm]
    simp [xorSet,he,hmem,hv hmem]
  have he : (univ.filter fun i => v ∈ Y i) = ∅ := by ext; simp [Y,hmem]
  simp [xorSet,he,hmem]

theorem vc_reduction {F : Fin r → Family n} (h : VCLe u F) :
    ∃ G : Fin r → Family n, UnionBound u G ∧ ∀ i, (G i).card = (F i).card := by
  obtain ⟨G,hv,hc,hd⟩ := compressed_exists F h
  exact ⟨G,hv.union_of_down hd,hc⟩
end EF
