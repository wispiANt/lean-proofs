module

public import DegreeRatio.Basic

@[expose] public section

/-! Self-dual monotone predicates all of whose minimal winners have the same size `m`, with the
Erdős–Lovász block step and the strict majority of odd many copies. The composition idea is prior
art, see Majumder, arXiv 1411.1480v2, Theorem 2.11. -/

set_option linter.unusedSectionVars false

open Finset
open scoped Nat
namespace DegreeRatio
variable {U : Type} [Fintype U] [DecidableEq U]

/-- `A` is monotone, exactly one of `S` and `Sᶜ` wins, and the minimal winners have size `m`. -/
structure Sys (A : Finset U → Prop) (m : ℕ) : Prop where
  mono : ∀ S T, S ⊆ T → A S → A T
  dual : ∀ S, A Sᶜ ↔ ¬ A S
  small : ∀ S, A S → ∃ T ⊆ S, T.card = m ∧ A T
  ge : ∀ S, A S → m ≤ S.card

/-- There is such a system on `N` points, with a point on exactly `D` minimal winners. -/
def Good (m N D : ℕ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (A : Finset U → Prop) (z : U),
    Sys A m ∧ Fintype.card U = N ∧ degree (layer m A) z = D

lemma good_one : Good 1 1 1 := by
  refine ⟨Unit, inferInstance, inferInstance, fun S => () ∈ S, (), ?_, rfl, ?_⟩
  · refine ⟨fun S T h hS => h hS, fun S => by simp, fun S hS => ⟨{()}, by simpa using hS, rfl, by simp⟩,
      fun S hS => card_pos.2 ⟨_, hS⟩⟩
  · unfold degree
    rw [card_eq_one]
    refine ⟨{()}, ?_⟩
    ext S
    simp only [mem_filter, mem_layer, mem_singleton]
    constructor
    · intro h; ext x; simpa using h.2
    · rintro rfl; simp

/-! ### Adjoining a block -/

/-- For `j > 0` a full new block wins, an empty one loses, otherwise the old predicate decides. -/
def raise (A : Finset U → Prop) (j : ℕ) (S : Finset (U ⊕ Fin j)) : Prop :=
  S.toRight = univ ∨ (S.toRight.Nonempty ∧ A S.toLeft)

lemma toLeft_compl {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (S : Finset (α ⊕ β)) : Sᶜ.toLeft = S.toLeftᶜ := by ext; simp

lemma toRight_compl {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (S : Finset (α ⊕ β)) : Sᶜ.toRight = S.toRightᶜ := by ext; simp

lemma Sys.raise {A : Finset U → Prop} {m : ℕ} (h : Sys A m) : Sys (raise A (m + 1)) (m + 1) where
  mono S T hST := by
    rintro (hS | ⟨hS, hA⟩)
    · exact Or.inl (univ_subset_iff.1 (hS ▸ toRight_subset_toRight hST))
    · exact Or.inr ⟨hS.mono (toRight_subset_toRight hST), h.mono _ _ (toLeft_subset_toLeft hST) hA⟩
  dual S := by
    unfold DegreeRatio.raise
    rw [toLeft_compl, toRight_compl, h.dual, compl_eq_univ_iff, nonempty_iff_ne_empty, Ne,
      compl_eq_empty_iff, nonempty_iff_ne_empty]
    have : S.toRight = ∅ → S.toRight ≠ univ := by
      intro h1 h2
      exact (univ_nonempty (α := Fin (m + 1))).ne_empty (h2 ▸ h1)
    tauto
  small S := by
    rintro (hS | ⟨⟨x, hx⟩, hA⟩)
    · refine ⟨disjSum ∅ univ, ?_, by simp, Or.inl toRight_disjSum⟩
      rw [disjSum_subset]; exact ⟨empty_subset _, hS.ge⟩
    · obtain ⟨T, hTS, hT, hAT⟩ := h.small _ hA
      refine ⟨disjSum T {x}, ?_, by simp [hT], Or.inr ⟨by simp, by simpa using hAT⟩⟩
      rw [disjSum_subset]; exact ⟨hTS, by simpa using hx⟩
  ge S := by
    rw [← card_toLeft_add_card_toRight]
    rintro (hS | ⟨hS, hA⟩)
    · simp [hS]
    · have := h.ge _ hA
      have := hS.card_pos
      omega

lemma degree_raise {A : Finset U → Prop} {m : ℕ} (h : Sys A m) (z : U) :
    degree (layer (m + 1) (raise A (m + 1))) (Sum.inl z) = degree (layer m A) z * (m + 1) := by
  unfold degree
  have : ((layer m A).filter fun S => z ∈ S).card * (m + 1)
      = (((layer m A).filter fun S => z ∈ S) ×ˢ (univ : Finset (Fin (m + 1)))).card := by
    simp [card_product]
  rw [this]
  symm
  refine card_bij (fun p _ => disjSum p.1 {p.2}) ?_ ?_ ?_
  · rintro ⟨T, x⟩ hp
    simp only [mem_product, mem_filter, mem_layer, mem_univ, and_true] at hp
    simp only [mem_filter, mem_layer, card_disjSum, card_singleton, hp.1.1, inl_mem_disjSum, hp.2,
      and_true, true_and]
    exact Or.inr ⟨by simp, by simpa using hp.1.2⟩
  · rintro ⟨T, x⟩ - ⟨T', x'⟩ - he
    have h1 := congrArg toLeft he
    have h2 := congrArg toRight he
    simp only [toLeft_disjSum, toRight_disjSum, singleton_inj] at h1 h2
    rw [h1, h2]
  · intro S hS
    simp only [mem_filter, mem_layer] at hS
    obtain ⟨⟨hc, hw⟩, hz⟩ := hS
    rw [← card_toLeft_add_card_toRight] at hc
    have hz' : z ∈ S.toLeft := by simpa using hz
    rcases hw with hR | ⟨hR, hA⟩
    · have := card_pos.2 ⟨z, hz'⟩
      simp [hR] at hc
      simp [hc] at hz'
    · have h1 := h.ge _ hA
      have h2 := hR.card_pos
      obtain ⟨x, hx⟩ := card_eq_one.1 (by omega : S.toRight.card = 1)
      refine ⟨(S.toLeft, x), ?_, ?_⟩
      · simp only [mem_product, mem_filter, mem_layer, mem_univ, and_true]
        exact ⟨⟨by omega, hA⟩, hz'⟩
      · simp only
        rw [← hx, toLeft_disjSum_toRight]

lemma Good.raise {m N D : ℕ} (h : Good m N D) : Good (m + 1) (N + (m + 1)) (D * (m + 1)) := by
  obtain ⟨U, _, _, A, z, hA, hN, hD⟩ := h
  exact ⟨U ⊕ Fin (m + 1), inferInstance, inferInstance, DegreeRatio.raise A (m + 1), Sum.inl z,
    hA.raise, by simp [hN], by rw [degree_raise hA, hD]⟩

/-- The Erdős–Lovász family of rank `m+1`. -/
lemma good_factorial (m : ℕ) : Good (m + 1) ((m + 2).choose 2) (m + 1)! := by
  induction m with
  | zero => exact good_one
  | succ m ih =>
    have := ih.raise
    convert this using 1
    · rw [Nat.choose_succ_succ' (m + 2) 1]; simp; omega
    · rw [Nat.factorial_succ (m + 1), mul_comm]

/-! ### Majority of `2c+1` copies -/

/-- The part of `S` in copy `i`. -/
def slice {ι : Type} (S : Finset (ι × U)) [DecidableEq ι] (i : ι) : Finset U :=
  univ.filter fun u => (i, u) ∈ S

@[simp] lemma mem_slice {ι : Type} [DecidableEq ι] {S : Finset (ι × U)} {i : ι} {u : U} :
    u ∈ slice S i ↔ (i, u) ∈ S := by simp [slice]

lemma card_eq_sum_slice {ι : Type} [DecidableEq ι] [Fintype ι] (S : Finset (ι × U)) :
    S.card = ∑ i, (slice S i).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (by intro x _; simp)]
  refine sum_congr rfl fun i _ => ?_
  symm
  refine card_bij (fun u _ => (i, u)) ?_ ?_ ?_
  · intro u hu; simpa using hu
  · intro u _ v _ h; simpa using h
  · rintro ⟨j, u⟩ h
    simp only [mem_filter] at h
    obtain ⟨h1, rfl⟩ := h
    exact ⟨u, by simpa using h1, rfl⟩

open Classical in
/-- The copies won by `S`. -/
noncomputable def wins (A : Finset U → Prop) (c : ℕ) (S : Finset (Fin (2 * c + 1) × U)) :
    Finset (Fin (2 * c + 1)) := univ.filter fun i => A (slice S i)

/-- `S` wins a strict majority of the copies. -/
def maj (A : Finset U → Prop) (c : ℕ) (S : Finset (Fin (2 * c + 1) × U)) : Prop :=
  c + 1 ≤ (wins A c S).card

/-- Glue the sets `T i` in the copies indexed by `i ∈ I`. -/
def glue {ι : Type} [DecidableEq ι] [Fintype ι] (I : Finset ι) (T : ι → Finset U) :
    Finset (ι × U) := univ.filter fun p => p.1 ∈ I ∧ p.2 ∈ T p.1

lemma slice_glue {ι : Type} [DecidableEq ι] [Fintype ι] (I : Finset ι) (T : ι → Finset U) (i : ι) :
    slice (glue I T) i = if i ∈ I then T i else ∅ := by
  ext u; by_cases h : i ∈ I <;> simp [glue, h]

lemma card_glue {ι : Type} [DecidableEq ι] [Fintype ι] (I : Finset ι) (T : ι → Finset U) {m : ℕ}
    (hT : ∀ i ∈ I, (T i).card = m) : (glue I T).card = I.card * m := by
  rw [card_eq_sum_slice]
  simp only [slice_glue, apply_ite card, card_empty]
  rw [sum_ite_mem, univ_inter, sum_congr rfl hT, sum_const, smul_eq_mul]

lemma maj_glue {A : Finset U → Prop} {c : ℕ} (I : Finset (Fin (2 * c + 1)))
    (T : Fin (2 * c + 1) → Finset U) (hI : I.card = c + 1) (hT : ∀ i ∈ I, A (T i)) :
    maj A c (glue I T) := by
  unfold maj
  rw [← hI]
  refine card_le_card fun i hi => ?_
  simp only [wins, mem_filter, mem_univ, true_and, slice_glue, hi, ite_true]
  exact hT i hi

lemma Sys.maj {A : Finset U → Prop} {m : ℕ} (h : Sys A m) (c : ℕ) :
    Sys (maj A c) ((c + 1) * m) where
  mono S T hST hS := by
    refine hS.trans (card_le_card fun i hi => ?_)
    simp only [wins, mem_filter, mem_univ, true_and] at hi ⊢
    exact h.mono _ _ (fun u hu => by simpa using hST (by simpa using hu)) hi
  dual S := by
    have : wins A c Sᶜ = (wins A c S)ᶜ := by
      ext i
      have : slice Sᶜ i = (slice S i)ᶜ := by ext; simp
      simp [wins, this, h.dual]
    unfold DegreeRatio.maj
    rw [this, card_compl, Fintype.card_fin]
    omega
  small S hS := by
    obtain ⟨I, hI, hIc⟩ := exists_subset_card_eq hS
    have : ∀ i, ∃ T, i ∈ I → T ⊆ slice S i ∧ T.card = m ∧ A T := by
      intro i
      by_cases hi : i ∈ I
      · have hw := hI hi
        simp only [wins, mem_filter, mem_univ, true_and] at hw
        obtain ⟨T, h1, h2, h3⟩ := h.small _ hw
        exact ⟨T, fun _ => ⟨h1, h2, h3⟩⟩
      · exact ⟨∅, fun h => absurd h hi⟩
    choose T hT using this
    refine ⟨glue I T, ?_, ?_, maj_glue I T hIc fun i hi => (hT i hi).2.2⟩
    · rintro ⟨i, u⟩ hp
      simp only [glue, mem_filter, mem_univ, true_and] at hp
      simpa using (hT i hp.1).1 hp.2
    · rw [card_glue I T fun i hi => (hT i hi).2.1, hIc]
  ge S hS := by
    rw [card_eq_sum_slice]
    calc (c + 1) * m ≤ (wins A c S).card * m := Nat.mul_le_mul_right _ hS
      _ = ∑ i ∈ wins A c S, m := by simp
      _ ≤ ∑ i ∈ wins A c S, (slice S i).card := sum_le_sum fun i hi => h.ge _ (by simpa [wins] using hi)
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

lemma degree_maj {A : Finset U → Prop} {m : ℕ} (c : ℕ) (z : U) :
    degree (layer m A) z ^ (c + 1) ≤ degree (layer ((c + 1) * m) (maj A c)) (0, z) := by
  have h1 : degree (layer m A) z ^ (c + 1)
      = (Fintype.piFinset fun _ : Fin (c + 1) => (layer m A).filter fun S => z ∈ S).card := by
    simp [degree]
  rw [h1]
  let I : Finset (Fin (2 * c + 1)) := univ.filter fun i => i.val < c + 1
  have hI : I.card = c + 1 := by
    rw [show I = (univ : Finset (Fin (c + 1))).map (Fin.castLEEmb (by omega)) from ?_]
    · simp
    · ext i
      simp only [I, mem_filter, mem_univ, true_and, mem_map]
      constructor
      · intro hi; exact ⟨⟨i, hi⟩, by ext; simp⟩
      · rintro ⟨j, rfl⟩; exact j.isLt
  let g (f : Fin (c + 1) → Finset U) : Fin (2 * c + 1) → Finset U :=
    fun i => if hi : i.val < c + 1 then f ⟨i, hi⟩ else ∅
  refine card_le_card_of_injOn (fun f => glue I (g f)) ?_ ?_
  · intro f hf
    simp only [coe_filter, Set.mem_ofPred_eq, mem_coe, Fintype.mem_piFinset, mem_filter, mem_layer]
      at hf ⊢
    have hg : ∀ i ∈ I, (g f i).card = m ∧ A (g f i) := by
      intro i hi
      have hi' : i.val < c + 1 := by simpa [I] using hi
      simp only [g, hi', dite_true]
      exact (hf _).1
    refine ⟨⟨by rw [card_glue I _ fun i hi => (hg i hi).1, hI], maj_glue I _ hI fun i hi => (hg i hi).2⟩, ?_⟩
    simp [glue, I, g, (hf _).2]
  · intro f _ f' _ he
    funext i
    have := congrArg (fun S => slice S ⟨i.val, by omega⟩) he
    simpa [slice_glue, I, g, Nat.lt_succ_iff.1 i.isLt] using this

lemma Good.maj {m N D : ℕ} (h : Good m N D) (c : ℕ) :
    ∃ D', D ^ (c + 1) ≤ D' ∧ Good ((c + 1) * m) ((2 * c + 1) * N) D' := by
  obtain ⟨U, _, _, A, z, hA, hN, rfl⟩ := h
  exact ⟨_, degree_maj c z, Fin (2 * c + 1) × U, inferInstance, inferInstance, DegreeRatio.maj A c,
    (0, z), hA.maj c, by simp [hN], rfl⟩

/-- Repeated block steps. -/
lemma Good.raise_many {m N D : ℕ} (h : Good m N D) (b : ℕ) :
    ∃ N' D', N' ≤ N + b * (m + b) ∧ D * (m + 1) ^ b ≤ D' ∧ Good (m + b) N' D' := by
  induction b with
  | zero => exact ⟨N, D, by simp, by simp, h⟩
  | succ b ih =>
    obtain ⟨N', D', h1, h2, h3⟩ := ih
    refine ⟨_, _, ?_, ?_, h3.raise⟩
    · nlinarith
    · rw [pow_succ, ← mul_assoc]
      exact Nat.mul_le_mul h2 (by omega)

end DegreeRatio
