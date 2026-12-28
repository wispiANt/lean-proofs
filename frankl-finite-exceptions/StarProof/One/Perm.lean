module

public import StarProof.One.Power
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! Random partitions of `{0, …, n-1}` into blocks of prescribed sizes, as images of a fixed partition under a
uniformly random permutation. -/
open Finset
namespace One
open StarProofLastStretch
variable {n r d : ℕ}

theorem ext_perm {s : Finset (Fin n)} {f : Fin n → Fin n} (hf : Set.InjOn f s) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i ∈ s, σ i = f i := by
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := (univ : Finset (Fin n))) (by simp)
    (subset_univ (s.image f)) hf
  exact ⟨g.trans (Equiv.subtypeUnivEquiv mem_univ), fun i hi => hg i hi⟩

theorem move {I B : Finset (Fin n)} (h : B.card = I.card) :
    ∃ τ : Equiv.Perm (Fin n), I.map τ.toEmbedding = B := by
  let e : {x // x ∈ I} ≃ {x // x ∈ B} := Finset.equivOfCardEq h.symm
  refine ⟨e.extendSubtype, eq_of_subset_of_card_le ?_ (by rw [card_map, h])⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
  exact e.extendSubtype_mem x hx

/-- the block of `{0, …, n-1}` belonging to `I` -/
def bl (I : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) : Finset ℕ :=
  (I.map σ.toEmbedding).map Fin.valEmbedding

theorem perm_avg (I : Finset (Fin n)) (φ : Finset ℕ → ℝ) :
    ∑ σ : Equiv.Perm (Fin n), φ (bl I σ) = (n.factorial : ℝ) * avg (range n) I.card φ := by
  classical
  let N := (univ.filter fun σ : Equiv.Perm (Fin n) => I.map σ.toEmbedding = I).card
  have hN : ∀ B ∈ (univ : Finset (Fin n)).powersetCard I.card,
      (univ.filter fun σ : Equiv.Perm (Fin n) => I.map σ.toEmbedding = B).card = N := by
    intro B hB
    obtain ⟨τ, hτ⟩ := move (mem_powersetCard.mp hB).2
    have key : ∀ σ : Equiv.Perm (Fin n), I.map (τ * σ).toEmbedding = (I.map σ.toEmbedding).map τ.toEmbedding := by
      intro σ; rw [map_map]; rfl
    refine card_nbij' (fun σ => τ⁻¹ * σ) (fun σ => τ * σ) ?_ ?_ ?_ ?_
    · intro σ hσ
      have hσ : I.map σ.toEmbedding = B := (mem_filter.mp hσ).2
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, map_injective τ.toEmbedding ?_⟩)
      rw [← key, mul_inv_cancel_left, hσ, hτ]
    · intro σ hσ
      have hσ : I.map σ.toEmbedding = I := (mem_filter.mp hσ).2
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      rw [key, hσ, hτ]
    · intro σ _; exact mul_inv_cancel_left _ _
    · intro σ _; exact inv_mul_cancel_left _ _
  have hmaps : ∀ σ ∈ (univ : Finset (Equiv.Perm (Fin n))), I.map σ.toEmbedding ∈
      (univ : Finset (Fin n)).powersetCard I.card :=
    fun σ _ => mem_powersetCard.mpr ⟨subset_univ _, card_map _⟩
  have h1 : ∀ ψ : Finset (Fin n) → ℝ, ∑ σ : Equiv.Perm (Fin n), ψ (I.map σ.toEmbedding) =
      N * ∑ B ∈ (univ : Finset (Fin n)).powersetCard I.card, ψ B := by
    intro ψ
    rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
    refine sum_congr rfl fun B hB => ?_
    rw [← hN B hB, sum_congr rfl fun σ hσ => by rw [(mem_filter.mp hσ).2], sum_const, nsmul_eq_mul]
  have h2 := h1 (fun _ => 1)
  simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, card_powersetCard, nsmul_eq_mul,
    mul_one] at h2
  have hle : I.card ≤ n := by simpa using card_le_univ I
  have h3 : ∑ B ∈ (univ : Finset (Fin n)).powersetCard I.card, φ (B.map Fin.valEmbedding) =
      ∑ A ∈ (range n).powersetCard I.card, φ A := by
    rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, powersetCard_map, sum_map]
    rfl
  have h4 := h1 (fun B => φ (B.map Fin.valEmbedding))
  change ∑ σ : Equiv.Perm (Fin n), φ ((I.map σ.toEmbedding).map Fin.valEmbedding) = _
  rw [h4, h3, h2, avg, card_range]
  have : (0:ℝ) < n.choose I.card := by exact_mod_cast Nat.choose_pos hle
  field_simp

/-- a colouring with prescribed class sizes -/
theorem exists_col (e : Fin r → ℕ) (he : ∑ i, e i = n) :
    ∃ c : Fin n → Fin r, ∀ i, (univ.filter fun x => c x = i).card = e i := by
  classical
  have hc : Fintype.card (Fin n) = Fintype.card (Σ i, Fin (e i)) := by simp [he]
  let g := Fintype.equivOfCardEq hc
  refine ⟨fun x => (g x).1, fun i => ?_⟩
  have : (univ.filter fun x => (g x).1 = i).card = (univ : Finset (Fin (e i))).card := by
    symm
    refine card_bij (fun y _ => g.symm ⟨i, y⟩) (fun y _ => by simp) ?_ ?_
    · intro a _ b _ h
      have := g.symm.injective h
      simpa using this
    · intro x hx
      have hx := (mem_filter.mp hx).2
      subst hx
      exact ⟨(g x).2, mem_univ _, by simp⟩
  simpa using this

/-- `B` lies in a member of `D` -/
def Hs (n d : ℕ) (D : Finset ℕ → Prop) (B : Finset ℕ) : Prop :=
  ∃ A ⊆ range n, A.card = d ∧ D A ∧ B ⊆ A

theorem hs_sh {D : Finset ℕ → Prop} {e : ℕ} : Sh (range n) d e D (Hs n d D) :=
  fun A hA hc hD _ hB _ => ⟨A, hA, hc, hD, hB⟩

/-- no choice of members covers `{0, …, n-1}` -/
def NoCover (n d : ℕ) (D : Fin r → Finset ℕ → Prop) : Prop :=
  ∀ X : Fin r → Finset ℕ, (∀ i, X i ⊆ range n ∧ (X i).card = d ∧ D i (X i)) → ¬ range n ⊆ univ.biUnion X

theorem mem_bl {c : Fin n → Fin r} {σ : Equiv.Perm (Fin n)} {i : Fin r} {x : Fin n} :
    (x : ℕ) ∈ bl (univ.filter fun x => c x = i) σ ↔ c (σ.symm x) = i := by
  unfold bl
  constructor
  · intro h
    obtain ⟨y, hy, hxy⟩ := mem_map.mp h
    have hxy : y = x := Fin.ext hxy
    subst hxy
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
    simpa using hz
  · intro h
    exact mem_map.mpr ⟨x, mem_map.mpr ⟨σ.symm x, by simpa using h, by simp⟩, rfl⟩

theorem bl_sum_le {D : Fin r → Finset ℕ → Prop} (h : NoCover n d D) (c : Fin n → Fin r)
    (σ : Equiv.Perm (Fin n)) :
    ∑ i, ch (Hs n d (D i)) (bl (univ.filter fun x => c x = i) σ) ≤ (r:ℝ) - 1 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, ¬ Hs n d (D i) (bl (univ.filter fun x => c x = i) σ) := by
    by_contra hn
    push Not at hn
    choose X h1 h2 h3 h4 using hn
    refine h X (fun i => ⟨h1 i, h2 i, h3 i⟩) fun x hx => ?_
    have hx := mem_range.mp hx
    exact mem_biUnion.mpr ⟨_, mem_univ _, h4 _ (mem_bl (x := ⟨x, hx⟩).mpr rfl)⟩
  rw [← add_sum_erase _ _ (mem_univ i), ch_not hi, zero_add]
  refine (sum_le_card_nsmul _ _ 1 fun j _ => ch_le _).trans ?_
  rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_sub (by have := i.2; omega)]
  simp

/-- **coupling** -/
theorem couple {D : Fin r → Finset ℕ → Prop} (h : NoCover n d D) {c : Fin n → Fin r} {e : Fin r → ℕ}
    (hc : ∀ i, (univ.filter fun x => c x = i).card = e i) :
    ∑ i, avg (range n) (e i) (ch (Hs n d (D i))) ≤ (r:ℝ) - 1 ∧
    ((r:ℝ) - 1 ≤ ∑ i, avg (range n) (e i) (ch (Hs n d (D i))) → ∀ σ,
      ∑ i, ch (Hs n d (D i)) (bl (univ.filter fun x => c x = i) σ) = (r:ℝ) - 1) := by
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h1 : ∑ σ : Equiv.Perm (Fin n), ∑ i, ch (Hs n d (D i)) (bl (univ.filter fun x => c x = i) σ) =
      n.factorial * ∑ i, avg (range n) (e i) (ch (Hs n d (D i))) := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [perm_avg, hc]
  have h2 : ∑ _σ : Equiv.Perm (Fin n), ((r:ℝ) - 1) = n.factorial * ((r:ℝ) - 1) := by
    rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have h3 := fun σ (_ : σ ∈ (univ : Finset (Equiv.Perm (Fin n)))) => bl_sum_le h c σ
  constructor
  · refine le_of_mul_le_mul_left ?_ hf
    rw [← h1, ← h2]
    exact sum_le_sum h3
  · intro h4 σ
    refine (sum_eq_sum_iff_of_le h3).mp (le_antisymm (sum_le_sum h3) ?_) σ (mem_univ _)
    rw [h1, h2]
    gcongr

end One
