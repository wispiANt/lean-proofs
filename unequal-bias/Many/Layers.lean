module

-- Trimmed copy for the unequal-bias theorem: imports changed only.
-- Adapted from ThreeWise.Frequency, Layers, Ratios, Moments and Filtration (Apache-2.0).
-- Keep only the layer and degree interface. Use the local EF prefix primitives.
public import Many.WeightedCover

@[expose] public section

open Finset
namespace EMC
abbrev layer {α : Type*} [DecidableEq α] (k : ℕ) (s : Finset α) := s.powersetCard k
end EMC
open EMC
namespace ThreeWise
open EF (Right Sparse suffix mem_suffix suffix_mono card_suffix)
variable {n d k l : ℕ} {E : Family n} {p : Fin n}
def count (F : Family n) (k : ℕ) := ((layer k univ) ∩ F).card
noncomputable def bin (n k : ℕ) : ℝ := n.choose k
theorem count_le (E : Family n) (i : ℕ) : (count E i : ℝ) ≤ bin n i := by
  unfold count bin
  have hh := card_le_card (show layer i univ ∩ E ⊆ layer i univ from inter_subset_left)
  rw [card_powersetCard,card_fin] at hh
  exact_mod_cast hh
def degree (E : Family n) (i : Fin n) := (E.filter (fun X => i ∈ X)).card

private def shift (i p : Fin n) (X : Finset (Fin n)) :=
  if p ∈ X then X else insert p (X.erase i)

private theorem shift_inj (i p : Fin n) (X : Finset (Fin n)) (hi : i ∈ X) :
    shift p i (shift i p X) = X := by
  by_cases h : p ∈ X
  · simp [shift,h,hi]
  have hne : i ≠ p := by rintro rfl; contradiction
  have he : i ∉ insert p (X.erase i) := by simp [hne]
  simp [shift,h,he,erase_insert (show p ∉ X.erase i by simp [h]),insert_erase hi]

private theorem degree_le (i : Fin n)
    (h : ∀ X ∈ E, i ∈ X → shift i p X ∈ E) : degree E i ≤ degree E p := by
  apply card_le_card_of_injOn (shift i p)
  · intro X hx
    obtain ⟨he,hi⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨h X he hi,?_⟩
    unfold shift
    split <;> simp_all only [mem_insert_self]
  · intro X hx Y hy he
    have e := congrArg (shift p i) he
    rwa [shift_inj i p X (mem_filter.mp hx).2,shift_inj i p Y (mem_filter.mp hy).2] at e

private theorem avg_degree (W : Finset (Fin n))
    (h : ∀ i ∈ W, degree E i ≤ degree E p) :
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

private theorem shift_mem (hr : Right E) (hp : ∀ i, i ≤ p) (i : Fin n)
    (X : Finset (Fin n)) (hx : X ∈ E) (hi : i ∈ X) : shift i p X ∈ E := by
  unfold shift
  split
  · exact hx
  · next hh =>
    exact hr X hx i hi p (lt_of_le_of_ne (hp i) (by rintro rfl; contradiction)) hh

theorem total_degree (hr : Right E) (hp : ∀ i, i ≤ p) :
    ∑ X ∈ E, X.card ≤ n * degree E p := by
  simpa using avg_degree univ (fun i _ => degree_le i (shift_mem hr hp i))
private def window (d : ℕ) (X : Finset (Fin n)) :=
  ((range (n+1)).filter fun l => l ≤ (X ∩ suffix n (d*l)).card).sup id

private theorem window_spec (d : ℕ) (X : Finset (Fin n)) :
    window d X ≤ (X ∩ suffix n (d*window d X)).card := by
  unfold window
  obtain ⟨l,h,e⟩ := exists_mem_eq_sup
    ((range (n+1)).filter fun l => l ≤ (X ∩ suffix n (d*l)).card) ⟨0,by simp⟩ id
  rw [e]
  exact (mem_filter.mp h).2

private theorem le_window {X : Finset (Fin n)} (h : l ≤ (X ∩ suffix n (d*l)).card) :
    l ≤ window d X :=
  le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr
    (Nat.lt_succ_iff.mpr (h.trans (card_finset_fin_le _))),h⟩)

private theorem window_pos {X : Finset (Fin n)} (h : ¬Sparse d X) : 0 < window d X := by
  unfold Sparse at h
  push Not at h
  obtain ⟨i,hp,_,he⟩ := h
  have h0 : 0 < (X ∩ suffix n i).card := Nat.pos_of_ne_zero (by
    intro e
    rw [e,mul_zero] at he
    omega)
  exact h0.trans_le (le_window (card_le_card (inter_subset_inter
    (Subset.refl _) (suffix_mono he))))

private theorem shift_count {X : Finset (Fin n)} {i : Fin n} {W : Finset (Fin n)}
    (hi : i ∈ X) (hw : i ∈ W) (hp : p ∈ W) :
    (shift i p X ∩ W).card = (X ∩ W).card := by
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

private theorem stable (hp : ∀ i, i ≤ p) {X : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ X) (hw : i ∈ suffix n (d*window d X)) : window d (shift i p X) = window d X := by
  have eq (l : ℕ) (hl : window d X ≤ l) :
      (shift i p X ∩ suffix n (d*l)).card = (X ∩ suffix n (d*l)).card := by
    have hit := suffix_mono (Nat.mul_le_mul_left d hl) hw
    refine shift_count hi hit ?_
    rw [mem_suffix] at hit ⊢
    have := hp i
    omega
  have hle : window d X ≤ window d (shift i p X) := by
    apply le_window
    rw [eq _ le_rfl]
    exact window_spec _ _
  apply le_antisymm _ hle
  apply le_window
  rw [← eq _ hle]
  exact window_spec _ _

theorem nonsparse_degree (hr : Right E) (hp : ∀ i, i ≤ p)
    (hs : ∀ X ∈ E, ¬Sparse d X) : E.card ≤ d*degree E p := by
  let I := E.image (window d)
  let C := fun l => E.filter fun X => window d X = l
  have hdegree : degree E p = ∑ l ∈ I, degree (C l) p := by
    unfold degree C
    have e : Set.MapsTo (window d) (↑(E.filter fun X => p ∈ X) : Set _) I :=
      fun X hx => mem_image_of_mem _ (mem_filter.mp hx).1
    refine (card_eq_sum_card_fiberwise e).trans (sum_congr rfl fun l _ => ?_)
    simp [filter_filter,and_comm]
  rw [hdegree,mul_sum,card_eq_sum_card_image (window d) E]
  refine sum_le_sum fun l hl => ?_
  obtain ⟨X,hx,hxl⟩ := mem_image.mp hl
  have h0 := window_pos (hs X hx)
  rw [hxl] at h0
  let W := suffix n (d*l)
  have le : (C l).card*l ≤ ∑ X ∈ C l, (X ∩ W).card := by
    rw [← smul_eq_mul,← sum_const]
    refine sum_le_sum fun A ha => ?_
    have eq := (mem_filter.mp ha).2
    unfold W
    rw [← eq]
    exact window_spec _ _
  have hW : W.card ≤ d*l := by
    by_cases h : d*l ≤ n
    · exact (card_suffix h).le
    exact (card_finset_fin_le _).trans (by omega)
  have hh := avg_degree (E := C l) (p := p) W (by
    intro i hi
    refine degree_le i fun A ha hia => ?_
    obtain ⟨he,e⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨shift_mem hr hp i A he hia,(stable (d := d) hp hia
      (by rw [e]; exact hi)).trans e⟩)
  apply le_of_mul_le_mul_right _ h0
  exact (le.trans hh).trans ((Nat.mul_le_mul_right _ hW).trans_eq (by ring))

theorem rank_right (hr : Right E) (P : ℕ → Prop) [DecidablePred P] :
    Right (E.filter fun X => P X.card) := by
  intro X hx i hi j hij hj
  obtain ⟨he,h⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hr X he i hi j hij hj,?_⟩
  have eq : (insert j (X.erase i)).card = X.card := by
    rw [card_insert_of_notMem (by simp [hj]),card_erase_of_mem hi]
    have := card_pos.mpr ⟨i,hi⟩
    omega
  rwa [eq]

theorem layer_right (hr : Right E) (i : ℕ) : Right (layer i univ ∩ E) := by
  rw [show layer i univ ∩ E = E.filter (fun X => X.card = i) by ext; simp [layer,and_comm]]
  exact rank_right hr (· = i)

def Cap (E : Family n) (d k : ℕ) : Prop := ∀ X ∈ E, Sparse d X → X.card ≤ k
end ThreeWise
