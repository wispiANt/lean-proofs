module

public import FixedProof.Locate.Tilt2
public import FixedProof.Locate.Bridge
public import FixedProof.Locate.Design
public import FixedProof.Locate.Averages

@[expose] public section

/-!
# Revealing packets

The projection of a function of words does not lose mass on average when some letters are fixed. With a small share of the packets revealed the
weights of a tilted design can be averaged.
-/

open Finset LastTools
open scoped BigOperators

namespace Locate

section words
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}

/-- the word with letters `α` in `J` and `β` outside -/
def glue (J : Finset ι) (α : {p // p ∈ J} → Fin r) (β : {p // p ∉ J} → Fin r) (p : ι) : Fin r :=
  if h : p ∈ J then α ⟨p, h⟩ else β ⟨p, h⟩

lemma ex_glue (J : Finset ι) (H : (ι → Fin r) → ℝ) : 𝔼 ω, H ω = 𝔼 α, 𝔼 β, H (glue J α β) := by
  rw [← expect_product (s := univ) (t := univ) (f := fun x : ({p // p ∈ J} → Fin r) × ({p // p ∉ J} → Fin r) => H (glue J x.1 x.2)), univ_product_univ]
  exact Fintype.expect_equiv (Equiv.piEquivPiSubtypeProd (fun p => p ∈ J) fun _ => Fin r) _ _ fun ω => congrArg H (funext fun p => by
    unfold glue; split <;> rfl)

lemma aff_glue (J : Finset ι) (a : ℝ) (φ : ι → Fin r → ℝ) (α : {p // p ∈ J} → Fin r) (β : {p // p ∉ J} → Fin r) :
    aff a φ univ (glue J α β) = aff (a + ∑ p : {p // p ∈ J}, φ p (α p)) (fun (p : {p // p ∉ J}) j => φ p j) univ β := by
  unfold aff
  rw [← Fintype.sum_subtype_add_sum_subtype (fun p => p ∈ J) fun p => φ p (glue J α β p), add_assoc]
  have e1 : ∀ p : {p // p ∈ J}, φ p (glue J α β p) = φ p (α p) := fun p => by unfold glue; rw [dif_pos p.2]
  have e2 : ∀ p : {p // p ∉ J}, φ p (glue J α β p) = φ p (β p) := fun p => by unfold glue; rw [dif_neg p.2]
  simp only [e1, e2]
  congr 2 <;> exact congrArg₂ _ (congrArg (@univ _) (Subsingleton.elim _ _)) rfl

theorem wordSq_reveal [NeZero r] (hr : 3 ≤ r) (J : Finset ι) (G : (ι → Fin r) → ℝ) : wordSq G ≤ 𝔼 α, wordSq fun β => G (glue J α β) := by
  have h1 := ex_mul_proj G
  have h2 := ex_proj_sq hr G
  rw [ex_glue J] at h1 h2
  have h3 : ∀ α, 𝔼 β, G (glue J α β) * proj G (glue J α β) ≤ 1 / 2 * wordSq (fun β => G (glue J α β)) + 1 / 2 * 𝔼 β, proj G (glue J α β) ^ 2 := fun α => by
    unfold proj
    simp only [aff_glue]
    have := ex_mul_aff_sq hr (fun β => G (glue J α β)) (𝔼 ω, G ω + ∑ p : {p // p ∈ J}, (letter G p (α p) - 𝔼 ω, G ω))
      (φ := fun (p : {p // p ∉ J}) j => letter G p j - 𝔼 ω, G ω) fun p => letter_centred G p
    set x := 𝔼 β, G (glue J α β) * aff (𝔼 ω, G ω + ∑ p : {p // p ∈ J}, (letter G p (α p) - 𝔼 ω, G ω)) (fun (p : {p // p ∉ J}) j => letter G p j - 𝔼 ω, G ω) univ β
    set v := 𝔼 β, aff (𝔼 ω, G ω + ∑ p : {p // p ∈ J}, (letter G p (α p) - 𝔼 ω, G ω)) (fun (p : {p // p ∉ J}) j => letter G p j - 𝔼 ω, G ω) univ β ^ 2
    have v0 : 0 ≤ v := ex_nonneg fun _ => sq_nonneg _
    have w0 := wordSq_nonneg fun β => G (glue J α β)
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [sq_nonneg (wordSq (fun β => G (glue J α β)) - v)]
  have h4 := ex_mono h3
  rw [h1, ex_add, ex_mul, ex_mul, h2] at h4
  linarith

lemma meanSq_reveal [NeZero r] (J : Finset ι) (G : (ι → Fin r) → ℝ) : (𝔼 ω, G ω) ^ 2 ≤ 𝔼 α, (𝔼 β, G (glue J α β)) ^ 2 := by
  rw [ex_glue J]; exact ex_sq_le _

end words

variable {r n d h g : ℕ} [NeZero r]

/-- the fixed positions of a row after the letters `α` -/
def Sα (L : Layout r n d h g) (i : Fin r) (J : Finset (Fin L.k)) (α : {p // p ∈ J} → Fin r) : Finset (Fin n) :=
  L.S i ∪ univ.image fun p : {p // p ∈ J} => L.pk (p, α p)

/-- the other packets -/
def pkα (L : Layout r n d h g) (J : Finset (Fin L.k)) : {p // p ∉ J} × Fin r ↪ Fin n :=
  ⟨fun q => L.pk (q.1, q.2), fun q q' (e : L.pk (q.1, q.2) = L.pk (q'.1, q'.2)) => by
    have e' := L.pk.injective e
    have h1 : (q.1 : Fin L.k) = q'.1 := (Prod.ext_iff.1 e').1
    have h2 : q.2 = q'.2 := (Prod.ext_iff.1 e').2
    exact Prod.ext (Subtype.ext h1) h2⟩

lemma pkα_apply (L : Layout r n d h g) (J : Finset (Fin L.k)) (q : {p // p ∉ J} × Fin r) : pkα L J q = L.pk (q.1, q.2) := rfl

lemma row_glue (L : Layout r n d h g) (i : Fin r) (J : Finset (Fin L.k)) (α : {p // p ∈ J} → Fin r) (β : {p // p ∉ J} → Fin r) :
    row (L.S i) L.pk (glue J α β) = row (Sα L i J α) (pkα L J) β := by
  ext x
  simp only [row, Sα, pkα_apply, mem_union, mem_image, mem_univ, true_and, or_assoc]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨p, rfl⟩
    by_cases hp : p ∈ J
    · exact Or.inl ⟨⟨p, hp⟩, by simp only [glue, dif_pos hp]⟩
    · exact Or.inr ⟨⟨p, hp⟩, by simp only [glue, dif_neg hp]⟩
  · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · exact ⟨p, by simp only [glue, dif_pos p.2]⟩
    · exact ⟨p, by simp only [glue, dif_neg p.2]⟩

lemma Sα_disj (L : Layout r n d h g) (i : Fin r) (J : Finset (Fin L.k)) (α : {p // p ∈ J} → Fin r) (q : {p // p ∉ J} × Fin r) : pkα L J q ∉ Sα L i J α := by
  unfold Sα
  rw [mem_union, not_or]
  refine ⟨L.pk_S _ i, fun hc => ?_⟩
  obtain ⟨p, -, e⟩ := mem_image.1 hc
  have h1 : (p : Fin L.k) = q.1 := congrArg Prod.fst (L.pk.injective e)
  exact q.1.2 (h1 ▸ p.2)

lemma Sα_card (L : Layout r n d h g) (i : Fin r) (J : Finset (Fin L.k)) (α : {p // p ∈ J} → Fin r) : (Sα L i J α).card = (L.S i).card + J.card := by
  unfold Sα
  rw [card_union_of_disjoint, card_image_of_injective, card_univ, Fintype.card_coe]
  · intro p p' e; exact Subtype.ext (congrArg Prod.fst (L.pk.injective e))
  · rw [disjoint_left]; intro x hx hx'
    obtain ⟨p, -, rfl⟩ := mem_image.1 hx'
    exact L.pk_S _ i hx

/-- the positions outside the row and the other packets -/
def Oα (L : Layout r n d h g) (i : Fin r) (J : Finset (Fin L.k)) (α : {p // p ∈ J} → Fin r) : Finset (Fin n) :=
  (Sα L i J α ∪ univ.image (pkα L J))ᶜ

lemma Oα_card (hr : 2 ≤ r) (L : Layout r n d h g) (i : Fin r) (J : Finset (Fin L.k)) (α : {p // p ∈ J} → Fin r) : J.card ≤ (Oα L i J α).card := by
  have : ∀ a : Fin r, ∃ b : Fin r, b ≠ a := fun a => by
    haveI : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 hr
    exact exists_ne a
  choose o ho using this
  rw [← Fintype.card_coe J, ← card_univ, ← card_image_of_injective (s := univ) (f := fun p : {p // p ∈ J} => L.pk ((p : Fin L.k), o (α p)))
    fun p p' e => Subtype.ext (congrArg Prod.fst (L.pk.injective e))]
  refine card_le_card fun x hx => ?_
  obtain ⟨p, -, rfl⟩ := mem_image.1 hx
  unfold Oα Sα
  simp only [mem_compl, mem_union, not_or, mem_image, mem_univ, true_and, not_exists, pkα_apply]
  refine ⟨⟨L.pk_S _ i, fun q e => ?_⟩, fun q e => ?_⟩
  · have h1 := L.pk.injective e
    have h2 : q = p := Subtype.ext (congrArg Prod.fst h1)
    subst h2
    exact ho _ (congrArg Prod.snd h1).symm
  · have h1 : (q.1 : Fin L.k) = p := congrArg Prod.fst (L.pk.injective e)
    exact q.1.2 (h1 ▸ p.2)

theorem tilt_words (hr : 3 ≤ r) {p₀ : ℝ} (hp : 0 < p₀) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {n d h g : ℕ} {f w : Fin n → ℝ} {A z β Λ : ℝ} (W : Wt n h g f w A z) (L : Layout r n d h g)
    (i : Fin r) (G : Finset (Fin n) → ℝ), p₀ ≤ (d : ℝ) / n → (d : ℝ) / n ≤ 1 - p₀ → 0 < β → β ≤ 1 → 1 ≤ β * n → β * n + 1 ≤ L.k → 0 ≤ Λ →
      384 * (1 + Λ) ^ 2 * (A * z ^ 2) ≤ β → (∀ X, |G X| ≤ 1) →
      𝔼 σ, tw L.hol L.rep f w σ * wordSq (fun ω => G (lab L i σ ω)) ≤ (𝔼 σ, tw L.hol L.rep f w σ) *
        (4 * (layerSq d G + C * (((np L).card : ℝ) / n + β) * E d (fun X => G X ^ 2) + Real.exp (-Λ))) ∧
      𝔼 σ, tw L.hol L.rep f w σ * (𝔼 ω, G (lab L i σ ω)) ^ 2 ≤ (𝔼 σ, tw L.hol L.rep f w σ) *
        (4 * (E d G ^ 2 + C * (((np L).card : ℝ) / n + β) * E d (fun X => G X ^ 2) + Real.exp (-Λ))) := by
  obtain ⟨C, C0, DA⟩ := designAveraging hr p₀ hp
  refine ⟨C * (2 * r + 1) + 1, by have : 0 ≤ C * (2 * r + 1) := by positivity
                                  linarith, fun {n d h g f w A z β Λ} W L i G lo hi β0 β1 βn βk Λ0 hs hG => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast W.n0
  -- the revealed packets
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈β * n⌉₊ := ⟨_, rfl⟩
  have m1 : β * n ≤ m := by rw [hm]; exact Nat.le_ceil _
  have m2 : (m : ℝ) ≤ 2 * (β * n) := by rw [hm]; linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ β * n)]
  have m3 : m ≤ L.k := by rw [hm]; exact Nat.ceil_le.2 (by linarith)
  obtain ⟨J, -, hJ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin L.k))) (n := m) (by simpa using m3)
  have cI : Fintype.card {p // p ∉ J} + m = L.k := by
    have := Fintype.card_subtype_compl (fun p : Fin L.k => p ∈ J)
    rw [Fintype.card_coe, Fintype.card_fin, hJ] at this
    change Fintype.card {p // ¬ p ∈ J} + m = L.k
    omega
  have e2 : 0 ≤ E d fun X => G X ^ 2 := E_nonneg fun X _ => sq_nonneg _
  have share : C * (((n : ℝ) - r * Fintype.card {p // p ∉ J} + 1) / n) * E d (fun X => G X ^ 2) ≤
      (C * (2 * r + 1) + 1) * (((np L).card : ℝ) / n + β) * E d (fun X => G X ^ 2) := by
    refine mul_le_mul_of_nonneg_right ?_ e2
    have h1 : ((np L).card : ℝ) + r * L.k = n := by exact_mod_cast (card_np L).1
    have h2 : (Fintype.card {p // p ∉ J} : ℝ) = L.k - m := by
      have : (Fintype.card {p // p ∉ J} : ℝ) + m = L.k := by exact_mod_cast cI
      linarith
    have h3 : ((n : ℝ) - r * Fintype.card {p // p ∉ J} + 1) / n ≤ (2 * r + 1) * (((np L).card : ℝ) / n + β) := by
      rw [h2, div_le_iff₀ n0]
      have e : (2 * (r : ℝ) + 1) * (((np L).card : ℝ) / n + β) * n = (2 * r + 1) * ((np L).card + β * n) := by field_simp
      rw [e]
      have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have := mul_le_mul_of_nonneg_left m2 r0
      have np0 : (0 : ℝ) ≤ (np L).card := Nat.cast_nonneg _
      nlinarith [mul_nonneg r0 np0]
    have h4 : 0 ≤ ((np L).card : ℝ) / n + β := by positivity
    calc _ ≤ C * ((2 * r + 1) * (((np L).card : ℝ) / n + β)) := mul_le_mul_of_nonneg_left h3 C0.le
      _ ≤ _ := by linarith
  -- functions of the pools
  have core : ∀ (Q : (({p // p ∉ J} → Fin r) → ℝ) → ℝ) (T : ℝ), (∀ u, 0 ≤ Q u) → (∀ u, (∀ ω, |u ω| ≤ 1) → Q u ≤ 1) →
      (∀ α, 𝔼 σ : Equiv.Perm (Fin n), Q (fun β' => G ((row (Sα L i J α) (pkα L J) β').image σ)) ≤ T) →
      𝔼 σ, tw L.hol L.rep f w σ * (𝔼 α, Q fun β' => G (lab L i σ (glue J α β'))) ≤ (𝔼 σ, tw L.hol L.rep f w σ) * (4 * (T + Real.exp (-Λ))) := by
    intro Q T Q0 Q1 QT
    have : ∀ σ, tw L.hol L.rep f w σ * (𝔼 α, Q fun β' => G (lab L i σ (glue J α β'))) =
        𝔼 α, tw L.hol L.rep f w σ * Q fun β' => G (lab L i σ (glue J α β')) := fun σ => (ex_mul _ _).symm
    simp only [this]
    rw [expect_comm]
    refine ex_le fun α => ?_
    have uP : (L.rep ∩ Sα L i J α) ∪ (L.rep \ Sα L i J α) = L.rep := by ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    have hH : L.hol ⊆ Oα L i J α := fun x hx => by
      unfold Oα Sα
      simp only [mem_compl, mem_union, not_or, mem_image, mem_univ, true_and, not_exists]
      exact ⟨⟨L.hol_S i x hx, fun p e => L.pk_hol _ (e ▸ hx)⟩, fun q e => L.pk_hol (q.1, q.2) ((show L.pk ((q.1 : Fin L.k), q.2) = x from e) ▸ hx)⟩
    have hP : L.rep \ Sα L i J α ⊆ Oα L i J α := fun x hx => by
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
      unfold Oα
      rw [mem_compl, mem_union, not_or]
      refine ⟨h2, fun hc => ?_⟩
      obtain ⟨q, -, e⟩ := mem_image.1 hc
      have e' : L.pk ((q.1 : Fin L.k), q.2) = x := e
      exact L.pk_rep _ (e' ▸ h1)
    have hSO : Disjoint (Sα L i J α) (Oα L i J α) := by
      rw [disjoint_left]; intro x hx hx'; exact mem_compl.1 hx' (mem_union_left _ hx)
    have inv : Inv (Sα L i J α) (Oα L i J α) fun σ => Q fun β' => G (lab L i σ (glue J α β')) := fun σ π h1 h2 h3 => by
      refine congrArg Q (funext fun β' => congrArg G ?_)
      unfold lab
      rw [row_glue]
      have fx : ∀ q, π (pkα L J q) = pkα L J q := fun q => h3 _ (Sα_disj L i J α q) (by
        unfold Oα; rw [mem_compl, not_not]; exact mem_union_right _ (mem_image_of_mem _ (mem_univ q)))
      unfold row
      rw [image_union, image_union]
      congr 1
      · ext y; rw [mem_image, mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨π x, (h1 x).2 hx, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨π.symm x, (h1 _).1 (by simpa using hx), by simp⟩
      · rw [image_image, image_image]
        exact image_congr fun p _ => by simp only [Function.comp, Equiv.Perm.mul_apply, fx]
    have K := W.pool_tilt hSO hH inter_subset_right hP (disjoint_of_subset_right sdiff_subset L.hol_rep) L.hol_card (by rw [uP]; exact L.rep_card) β0 β1
      (by rw [Sα_card, hJ]; push_cast; linarith [(Nat.cast_nonneg (L.S i).card : (0 : ℝ) ≤ _)])
      (m1.trans (by rw [← hJ]; exact_mod_cast Oα_card (by omega) L i J α)) Λ0 hs (fun σ => Q0 _) (fun σ => Q1 _ fun ω => hG _) inv
    rw [uP] at K
    refine K.trans (mul_le_mul_of_nonneg_left ?_ (ex_nonneg fun σ => tw_nonneg W.f0 W.w0 σ))
    have := QT α
    simp only [← row_glue] at this
    unfold lab
    linarith
  have cd : ∀ α : {p // p ∈ J} → Fin r, (Sα L i J α).card + Fintype.card {p // p ∉ J} = d := fun α => by
    rw [Sα_card, hJ]; have := L.card i; omega
  have sq1 : ∀ u : ({p // p ∉ J} → Fin r) → ℝ, (∀ ω, |u ω| ≤ 1) → 𝔼 ω, u ω ^ 2 ≤ 1 := fun u hu => ex_le fun ω => (sq_le_one_iff_abs_le_one _).2 (hu ω)
  constructor
  · refine le_trans (ex_mono fun σ => mul_le_mul_of_nonneg_left (wordSq_reveal hr J _) (tw_nonneg W.f0 W.w0 σ)) ?_
    refine core wordSq _ wordSq_nonneg (fun u hu => (wordSq_le hr u).trans (sq1 u hu)) fun α => ?_
    have := (DA n d {p // p ∉ J} (Sα L i J α) (pkα L J) (Sα_disj L i J α) (cd α) lo hi G).1
    linarith
  · refine le_trans (ex_mono fun σ => mul_le_mul_of_nonneg_left (meanSq_reveal J _) (tw_nonneg W.f0 W.w0 σ)) ?_
    refine core (fun u => (𝔼 ω, u ω) ^ 2) _ (fun _ => sq_nonneg _) (fun u hu => (ex_sq_le u).trans (sq1 u hu)) fun α => ?_
    have := (DA n d {p // p ∉ J} (Sα L i J α) (pkα L J) (Sα_disj L i J α) (cd α) lo hi G).2
    linarith

end Locate
