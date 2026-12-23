module

public import ArStar.Random
public import ArStar.Reps
public import ArStar.Exchange
public import ArStar.Degree
public import ArStar.Even

@[expose] public section

/-! Structure of a colouring whose top representatives nearly fill the star of a point. -/

namespace ArStar

open Finset Pointwise

variable {k : ℕ}

/-- Subsets of `Fin (2k+1)` avoiding `v`. -/
def phi (v : Fin (2 * k + 1)) (A : Finset (Fin (2 * k))) : Finset (Fin (2 * k + 1)) :=
  A.map (Fin.succAboveEmb v)

section phi
variable {v : Fin (2 * k + 1)}

lemma mem_phi {A : Finset (Fin (2 * k))} {x : Fin (2 * k + 1)} :
    x ∈ phi v A ↔ ∃ a ∈ A, v.succAbove a = x := by simp [phi]

@[simp] lemma succAbove_mem_phi {A : Finset (Fin (2 * k))} {a : Fin (2 * k)} :
    v.succAbove a ∈ phi v A ↔ a ∈ A := by
  rw [mem_phi]
  exact ⟨fun ⟨b, hb, h⟩ => Fin.succAbove_right_injective h ▸ hb, fun h => ⟨a, h, rfl⟩⟩

@[simp] lemma notMem_phi {A : Finset (Fin (2 * k))} : v ∉ phi v A := by
  rw [mem_phi]; rintro ⟨a, -, h⟩; exact Fin.succAbove_ne v a h

lemma card_phi (A : Finset (Fin (2 * k))) : (phi v A).card = A.card := card_map _

lemma card_insert_phi (A : Finset (Fin (2 * k))) : (insert v (phi v A)).card = A.card + 1 := by
  rw [card_insert_of_notMem notMem_phi, card_phi]

lemma phi_inj : Function.Injective (phi v) := Finset.map_injective _

lemma phi_union (A D : Finset (Fin (2 * k))) : phi v (A ∪ D) = phi v A ∪ phi v D := map_union _ _

lemma exists_succAbove {x : Fin (2 * k + 1)} (h : x ≠ v) : ∃ a, v.succAbove a = x :=
  Fin.exists_succAbove_eq h

lemma exists_phi {S : Finset (Fin (2 * k + 1))} (h : v ∉ S) : ∃ A, phi v A = S := by
  refine ⟨univ.filter fun a => v.succAbove a ∈ S, ?_⟩
  ext x
  by_cases hx : x = v
  · subst hx; simp [h]
  · obtain ⟨a, rfl⟩ := exists_succAbove hx
    simp

lemma phi_compl (A : Finset (Fin (2 * k))) : (phi v A)ᶜ = insert v (phi v Aᶜ) := by
  ext x
  by_cases hx : x = v
  · subst hx; simp
  · obtain ⟨a, rfl⟩ := exists_succAbove hx
    simp [Fin.succAbove_ne]

lemma phi_disj {A D : Finset (Fin (2 * k))} (h : Disjoint A D) : Disjoint (phi v A) (phi v D) := by
  rw [Finset.disjoint_left] at h ⊢
  intro x hx hx'
  obtain ⟨a, ha, rfl⟩ := mem_phi.1 hx
  rw [succAbove_mem_phi] at hx'
  exact h ha hx'

lemma phi_ne_empty {A : Finset (Fin (2 * k))} (h : 0 < A.card) : phi v A ≠ ∅ := by
  intro h'; have := card_phi (v := v) A; rw [h'] at this; simp at this; omega

lemma phi_ne_univ {A : Finset (Fin (2 * k))} : phi v A ≠ univ := by
  intro h; have := notMem_phi (v := v) (A := A); rw [h] at this; simp at this

lemma insert_ne_univ {A : Finset (Fin (2 * k))} (h : A.card < 2 * k) : insert v (phi v A) ≠ univ := by
  intro h'; have := card_insert_phi (v := v) A
  rw [h', card_univ, Fintype.card_fin] at this; omega
end phi

lemma disjoint_smul {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) {A E : Finset α}
    (h : Disjoint A E) : Disjoint (σ • A) (σ • E) := by
  rw [Finset.disjoint_left] at h ⊢
  intro x hx hx'
  obtain ⟨y, hy, rfl⟩ := mem_smul_finset.1 hx
  obtain ⟨z, hz, hz'⟩ := mem_smul_finset.1 hx'
  have : z = y := σ.injective hz'
  subst this; exact h hy hz

/-- Two disjoint sets of given sizes. -/
lemma exists_disjoint {α : Type*} [Fintype α] [DecidableEq α] {a d : ℕ} (h : a + d ≤ Fintype.card α) :
    ∃ A D : Finset α, Disjoint A D ∧ A.card = a ∧ D.card = d := by
  obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset α)) (n := a) (by rw [card_univ]; omega)
  obtain ⟨D, hD, hDc⟩ := exists_subset_card_eq (s := Aᶜ) (n := d) (by rw [card_compl]; omega)
  exact ⟨A, D, disjoint_compl_right.mono_right hD, hA, hDc⟩

set_option maxHeartbeats 1600000 in
theorem near_count (hk : 3 ≤ k) {f : Finset (Fin (2 * k + 1)) → ℕ} (hf : Good f)
    {R : ℕ → Finset (Fin (2 * k + 1))} (hR : IsRep f R) (v : Fin (2 * k + 1))
    (F : Finset (Finset (Fin (2 * k + 1))))
    (hF : ∀ S ∈ F, S.card = k ∧ ∀ E : Finset (Fin (2 * k + 1)), E ≠ ∅ → E ≠ univ → f E = f S → k ≤ E.card)
    (hbad : 6 * (badAt k F v).card < (2 * k).choose (k - 1)) :
    ∃ Δ : Finset ℕ, Δ.card ≤ cZ (k + 1) ∧ (∀ x, f {x} ∈ Δ) ∧
      ∀ I : Finset ℕ, I ⊆ colours f → Disjoint I Δ → (∀ i ∈ I, (R i).card < k) →
        ∀ u, 1 ≤ u → u ≤ 2 * k →
          (((powersetCard u (univ : Finset (Fin (2 * k + 1)))).filter fun D => f D ∈ I).card : ℚ) *
            (2 * k).choose (k - 1) ≤ 2 * (badAt k F v).card * (2 * k + 1).choose u := by
  classical
  let α := Fin (2 * k)
  have hα : Fintype.card α = 2 * k := Fintype.card_fin _
  set β := (badAt k F v).card with hβ
  set B := (2 * k).choose (k - 1) with hB
  have hBpos : (0 : ℚ) < B := by exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ 2 * k)
  have hbadq : 6 * (β : ℚ) < B := by exact_mod_cast hbad
  -- bad sets
  let ℬ : Finset (Finset α) := (powersetCard (k - 1) univ).filter fun E => insert v (phi v E) ∉ F
  have mℬ : ∀ E : Finset α, E ∈ ℬ ↔ E.card = k - 1 ∧ insert v (phi v E) ∉ F := by
    intro E; simp only [ℬ, mem_filter, mem_powersetCard, subset_univ, true_and]
  have hℬc : ℬ.card ≤ β := by
    refine card_le_card_of_injOn (phi v) ?_ (phi_inj.injOn)
    intro E hE
    obtain ⟨h1, h2⟩ := (mℬ E).1 hE
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, by rw [card_phi, h1]⟩, h2⟩
    intro x hx; exact mem_erase.2 ⟨fun h => notMem_phi (h ▸ hx), mem_univ _⟩
  have hℬq : (ℬ.card : ℚ) ≤ β := by exact_mod_cast hℬc
  -- a good star set split into two parts
  have hstar : ∀ A E : Finset α, Disjoint A E → 0 < A.card → A.card + E.card = k - 1 → A ∪ E ∉ ℬ →
      f (phi v A) = f (insert v (phi v E)) := by
    intro A E hd hA hc hb
    have hu : (A ∪ E).card = k - 1 := by rw [card_union_of_disjoint hd, hc]
    have h1 : insert v (phi v (A ∪ E)) ∈ F := by
      by_contra h; exact hb ((mℬ _).2 ⟨hu, h⟩)
    have h2 : phi v A ∪ insert v (phi v E) = insert v (phi v (A ∪ E)) := by
      rw [phi_union, union_insert]
    have hs := (hF _ h1).2
    refine hf.split (phi_ne_empty hA) (insert_ne_empty _ _) ?_ ?_ ?_ ?_
    · rw [disjoint_insert_right]; exact ⟨notMem_phi, phi_disj hd⟩
    · rw [h2]; exact insert_ne_univ (by omega)
    · rw [h2]; intro h
      have := hs _ (phi_ne_empty hA) phi_ne_univ h.symm
      rw [card_phi] at this; omega
    · rw [h2]; intro h
      have := hs _ (insert_ne_empty _ _) (insert_ne_univ (by omega)) h.symm
      rw [card_insert_phi] at this; omega
  -- the complement of a good star set split into two parts
  have hco : ∀ A D : Finset α, Disjoint A D → 0 < A.card → 0 < D.card → A.card < k → D.card < k →
      (A ∪ D)ᶜ.card = k - 1 → (A ∪ D)ᶜ ∉ ℬ → f (phi v A) = f (phi v D) := by
    intro A D hd hA hD hA' hD' hc hb
    have h1 : insert v (phi v (A ∪ D)ᶜ) ∈ F := by
      by_contra h; exact hb ((mℬ _).2 ⟨hc, h⟩)
    have hs := (hF _ h1).2
    have hu0 : 0 < (A ∪ D).card := lt_of_lt_of_le hA (card_le_card subset_union_left)
    have h2 : f (phi v A ∪ phi v D) = f (insert v (phi v (A ∪ D)ᶜ)) := by
      rw [← phi_union, ← phi_compl, hf.compl _ (phi_ne_empty hu0) phi_ne_univ]
    refine hf.split (phi_ne_empty hA) (phi_ne_empty hD) (phi_disj hd) ?_ ?_ ?_
    · rw [← phi_union]; exact phi_ne_univ
    · rw [h2]; intro h
      have := hs _ (phi_ne_empty hA) phi_ne_univ h.symm
      rw [card_phi] at this; omega
    · rw [h2]; intro h
      have := hs _ (phi_ne_empty hD) phi_ne_univ h.symm
      rw [card_phi] at this; omega
  -- dominant colours of the subsets of X
  have hdomA : ∀ s, 1 ≤ s ∧ s ≤ k - 1 → ∃ c : ℕ,
      (((powersetCard s (univ : Finset α)).filter fun A => f (phi v A) ≠ c).card : ℚ) * B ≤
        2 * β * (2 * k).choose s := by
    rintro s ⟨h1, h2⟩
    obtain ⟨A₀, -, h⟩ := dominate (α := α) (s := s) (t := k - 1 - s) (by rw [hα]; omega)
      (fun A => f (phi v A)) (fun E => f (insert v (phi v E))) ℬ
      (fun E hE => by rw [((mℬ E).1 hE).1]; omega)
      (fun A E hd hA hE hb => hstar A E hd (by omega) (by omega) hb)
    rw [hα, show s + (k - 1 - s) = k - 1 by omega] at h
    refine ⟨f (phi v A₀), h.trans ?_⟩
    gcongr
  have hdomE : ∀ e, e ≤ k - 2 → ∃ c : ℕ,
      (((powersetCard e (univ : Finset α)).filter fun E => f (insert v (phi v E)) ≠ c).card : ℚ) * B ≤
        2 * β * (2 * k).choose e := by
    intro e h2
    obtain ⟨A₀, -, h⟩ := dominate (α := α) (s := e) (t := k - 1 - e) (by rw [hα]; omega)
      (fun E => f (insert v (phi v E))) (fun A => f (phi v A)) ℬ
      (fun E hE => by rw [((mℬ E).1 hE).1]; omega)
      (fun E A hd hE hA hb => (hstar A E hd.symm (by omega) (by omega)
        (by rw [union_comm]; exact hb)).symm)
    rw [hα, show e + (k - 1 - e) = k - 1 by omega] at h
    refine ⟨f (insert v (phi v A₀)), h.trans ?_⟩
    gcongr
  choose! δ hδ using hdomA
  choose! ε hε using hdomE
  let N : ℕ → Finset (Finset α) := fun s => (powersetCard s univ).filter fun A => f (phi v A) ≠ δ s
  let M : ℕ → Finset (Finset α) := fun e =>
    (powersetCard e univ).filter fun E => f (insert v (phi v E)) ≠ ε e
  have mN : ∀ s A, A ∈ N s ↔ A.card = s ∧ f (phi v A) ≠ δ s := by
    intro s A; simp only [N, mem_filter, mem_powersetCard, subset_univ, true_and]
  have mM : ∀ s A, A ∈ M s ↔ A.card = s ∧ f (insert v (phi v A)) ≠ ε s := by
    intro s A; simp only [M, mem_filter, mem_powersetCard, subset_univ, true_and]
  have hfr : ∀ (n s : ℕ), s ≤ 2 * k → (n : ℚ) * B ≤ 2 * β * (2 * k).choose s →
      (n : ℚ) / (2 * k).choose s < 1 / 3 := by
    intro n s hs h
    have hc : (0 : ℚ) < (2 * k).choose s := by exact_mod_cast Nat.choose_pos hs
    rw [div_lt_div_iff₀ hc (by norm_num)]
    nlinarith
  have hN : ∀ s, 1 ≤ s → s ≤ k - 1 → ((N s).card : ℚ) / (2 * k).choose s < 1 / 3 := fun s h1 h2 =>
    hfr _ _ (by omega) (hδ s ⟨h1, h2⟩)
  have hM : ∀ e, e ≤ k - 2 → ((M e).card : ℚ) / (2 * k).choose e < 1 / 3 := fun e h1 =>
    hfr _ _ (by omega) (hε e h1)
  have hBf : (ℬ.card : ℚ) / (2 * k).choose (k - 1) < 1 / 6 := by
    rw [div_lt_div_iff₀ hBpos (by norm_num)]; linarith
  -- three families at once
  have h3 : ∀ (S₁ S₂ S₃ : Finset α) (𝒳₁ 𝒳₂ 𝒳₃ : Finset (Finset α)),
      (∀ T ∈ 𝒳₁, T.card = S₁.card) → (∀ T ∈ 𝒳₂, T.card = S₂.card) → (∀ T ∈ 𝒳₃, T.card = S₃.card) →
      (𝒳₁.card : ℚ) / (2 * k).choose S₁.card + 𝒳₂.card / (2 * k).choose S₂.card +
        𝒳₃.card / (2 * k).choose S₃.card < 1 →
      ∃ σ : Equiv.Perm α, σ • S₁ ∉ 𝒳₁ ∧ σ • S₂ ∉ 𝒳₂ ∧ σ • S₃ ∉ 𝒳₃ := by
    intro S₁ S₂ S₃ 𝒳₁ 𝒳₂ 𝒳₃ h1 h2 h3 h
    obtain ⟨σ, hσ⟩ := exists_perm_avoid (univ : Finset (Fin 3)) ![S₁, S₂, S₃] ![𝒳₁, 𝒳₂, 𝒳₃]
      (by
        intro i _; fin_cases i
        · exact h1
        · exact h2
        · exact h3)
      (by rw [hα, Fin.sum_univ_three]; exact h)
    exact ⟨σ, hσ 0 (mem_univ _), hσ 1 (mem_univ _), hσ 2 (mem_univ _)⟩
  -- the two kinds of dominant colours agree
  have hlink : ∀ e, e ≤ k - 2 → ε e = δ (k - 1 - e) := by
    intro e he
    obtain ⟨A, E, hd, hA, hE⟩ := exists_disjoint (α := α) (a := k - 1 - e) (d := e) (by rw [hα]; omega)
    have hAE : (A ∪ E).card = k - 1 := by rw [card_union_of_disjoint hd]; omega
    obtain ⟨σ, h1, h2, h4⟩ := h3 A E (A ∪ E) (N (k - 1 - e)) (M e) ℬ
      (fun T hT => by rw [hA]; exact ((mN _ _).1 hT).1) (fun T hT => by rw [hE]; exact ((mM _ _).1 hT).1)
      (fun T hT => by rw [hAE]; exact ((mℬ _).1 hT).1) (by
        rw [hA, hE, hAE]
        have := hN (k - 1 - e) (by omega) (by omega)
        have := hM e he
        linarith)
    rw [mN, card_smul_finset] at h1; rw [mM, card_smul_finset] at h2
    rw [smul_finset_union] at h4
    have h5 := hstar _ _ (disjoint_smul σ hd) (by rw [card_smul_finset]; omega)
      (by rw [card_smul_finset, card_smul_finset]; omega) h4
    have h6 : f (phi v (σ • A)) = δ (k - 1 - e) := by by_contra h; exact h1 ⟨hA, h⟩
    have h7 : f (insert v (phi v (σ • E))) = ε e := by by_contra h; exact h2 ⟨hE, h⟩
    rw [← h6, ← h7, h5]
  have hsym : ∀ s, 2 ≤ s → s ≤ k - 1 → δ (k + 1 - s) = δ s := by
    intro s h1 h2
    obtain ⟨A, D, hd, hA, hD⟩ := exists_disjoint (α := α) (a := s) (d := k + 1 - s) (by rw [hα]; omega)
    have hAD : (A ∪ D)ᶜ.card = k - 1 := by rw [card_compl, hα, card_union_of_disjoint hd]; omega
    obtain ⟨σ, h4, h5, h6⟩ := h3 A D (A ∪ D)ᶜ (N s) (N (k + 1 - s)) ℬ
      (fun T hT => by rw [hA]; exact ((mN _ _).1 hT).1) (fun T hT => by rw [hD]; exact ((mN _ _).1 hT).1)
      (fun T hT => by rw [hAD]; exact ((mℬ _).1 hT).1) (by
        rw [hA, hD, hAD]
        have := hN s (by omega) h2
        have := hN (k + 1 - s) (by omega) (by omega)
        linarith)
    rw [mN, card_smul_finset] at h4 h5
    have hcm : σ • (A ∪ D)ᶜ = (σ • A ∪ σ • D)ᶜ := by
      rw [← smul_finset_union]
      ext x
      simp only [mem_compl, mem_smul_finset]
      constructor
      · rintro ⟨y, hy, rfl⟩ ⟨y', hy', h⟩; exact hy (σ.injective h ▸ hy')
      · intro h; exact ⟨σ⁻¹ • x, fun h' => h ⟨_, h', by simp⟩, by simp⟩
    rw [hcm] at h6
    have h7 := hco _ _ (disjoint_smul σ hd) (by rw [card_smul_finset]; omega)
      (by rw [card_smul_finset]; omega) (by rw [card_smul_finset]; omega)
      (by rw [card_smul_finset]; omega) (by rw [← hcm, card_smul_finset, hAD]) h6
    have h8 : f (phi v (σ • A)) = δ s := by by_contra h; exact h4 ⟨hA, h⟩
    have h9 : f (phi v (σ • D)) = δ (k + 1 - s) := by by_contra h; exact h5 ⟨hD, h⟩
    rw [← h8, ← h9, h7]
  have htri : ∀ s t, 1 ≤ s → 1 ≤ t → s + t ≤ k - 1 →
      δ s = δ t ∨ δ (s + t) = δ s ∨ δ (s + t) = δ t := by
    intro s t hs ht hst
    obtain ⟨A, D, hd, hA, hD⟩ := exists_disjoint (α := α) (a := s) (d := t) (by rw [hα]; omega)
    have hAD : (A ∪ D).card = s + t := by rw [card_union_of_disjoint hd]; omega
    obtain ⟨σ, h4, h5, h6⟩ := h3 A D (A ∪ D) (N s) (N t) (N (s + t))
      (fun T hT => by rw [hA]; exact ((mN _ _).1 hT).1) (fun T hT => by rw [hD]; exact ((mN _ _).1 hT).1)
      (fun T hT => by rw [hAD]; exact ((mN _ _).1 hT).1) (by
        rw [hA, hD, hAD]
        have := hN s (by omega) (by omega)
        have := hN t (by omega) (by omega)
        have := hN (s + t) (by omega) hst
        linarith)
    rw [mN, card_smul_finset] at h4 h5 h6
    have h8 : f (phi v (σ • A)) = δ s := by by_contra h; exact h4 ⟨hA, h⟩
    have h9 : f (phi v (σ • D)) = δ t := by by_contra h; exact h5 ⟨hD, h⟩
    have h10 : f (phi v (σ • (A ∪ D))) = δ (s + t) := by by_contra h; exact h6 ⟨hAD, h⟩
    rw [smul_finset_union, phi_union] at h10
    by_cases hst' : δ s = δ t
    · exact Or.inl hst'
    · have := hf.tri (phi v (σ • A)) (phi v (σ • D)) (phi_ne_empty (by rw [card_smul_finset]; omega))
        (phi_ne_empty (by rw [card_smul_finset]; omega)) (phi_disj (disjoint_smul σ hd))
        (by rw [← phi_union]; exact phi_ne_univ) (by rw [h8, h9]; exact hst')
      rw [h8, h9, h10] at this
      exact Or.inr this
  -- singletons
  have hsing : ∀ x : α, f (phi v {x}) = δ 1 := by
    intro x
    by_contra hx
    let Y := (powersetCard (k - 2) (univ.erase x)).image fun E => insert x E
    have hY : (powersetCard (k - 2) ((univ : Finset α).erase x)) ⊆
        M (k - 2) ∪ (ℬ.image fun E => E.erase x) := by
      intro E hE
      obtain ⟨h1, h2⟩ := mem_powersetCard.1 hE
      have hxE : x ∉ E := fun h => by simpa using h1 h
      by_cases hb : insert x E ∈ ℬ
      · exact mem_union_right _ (mem_image.2 ⟨_, hb, erase_insert hxE⟩)
      · refine mem_union_left _ ((mM _ _).2 ⟨h2, ?_⟩)
        rw [← hstar {x} E (disjoint_singleton_left.2 hxE) (by simp) (by rw [card_singleton, h2]; omega)
          (by rw [← insert_eq]; exact hb), hlink (k - 2) le_rfl, show k - 1 - (k - 2) = 1 by omega]
        exact hx
    have h1 := (card_le_card hY).trans (card_union_le _ _)
    rw [card_powersetCard, card_erase_of_mem (mem_univ _), card_univ, hα] at h1
    have h2 : (ℬ.image fun E => E.erase x).card ≤ β := card_image_le.trans hℬc
    have h4 : ((2 * k - 1).choose (k - 2) : ℚ) ≤ (M (k - 2)).card + β := by exact_mod_cast h1.trans (by omega)
    have h5 := hε (k - 2) le_rfl
    change ((M (k - 2)).card : ℚ) * B ≤ _ at h5
    -- binomials
    have e1 : ((2 * k - 1).choose (k - 2) : ℚ) * (2 * k) = B * (k - 1) := by
      have := Nat.add_one_mul_choose_eq (2 * k - 1) (k - 2)
      rw [show 2 * k - 1 + 1 = 2 * k by omega, show k - 2 + 1 = k - 1 by omega] at this
      have h' : ((2 * k : ℕ) : ℚ) * (2 * k - 1).choose (k - 2) = B * ((k - 1 : ℕ) : ℚ) := by
        exact_mod_cast this
      rw [Nat.cast_sub (by omega)] at h'
      push_cast at h'; linarith
    have e2 : ((2 * k).choose (k - 2) : ℚ) * (k + 2) = B * (k - 1) := by
      have := Nat.choose_succ_right_eq (2 * k) (k - 2)
      rw [show k - 2 + 1 = k - 1 by omega, show 2 * k - (k - 2) = k + 2 by omega] at this
      have h' : (B : ℚ) * ((k - 1 : ℕ) : ℚ) = (2 * k).choose (k - 2) * ((k + 2 : ℕ) : ℚ) := by
        exact_mod_cast this
      rw [Nat.cast_sub (by omega)] at h'
      push_cast at h'; linarith
    have hkq : (3 : ℚ) ≤ k := by exact_mod_cast hk
    have hβ0 : (0 : ℚ) ≤ β := by positivity
    -- multiply out
    have s1 : (B : ℚ) * (k - 1) ≤ ((M (k - 2)).card + β) * (2 * k) := by
      rw [← e1]; exact mul_le_mul_of_nonneg_right h4 (by positivity)
    have s2 : ((M (k - 2)).card : ℚ) * (k + 2) ≤ 2 * β * (k - 1) := by
      have h6 : ((M (k - 2)).card : ℚ) * (k + 2) * B ≤ 2 * β * (k - 1) * B := by
        calc _ = ((M (k - 2)).card : ℚ) * B * (k + 2) := by ring
          _ ≤ 2 * β * (2 * k).choose (k - 2) * (k + 2) := mul_le_mul_of_nonneg_right h5 (by positivity)
          _ = 2 * β * ((2 * k).choose (k - 2) * (k + 2)) := by ring
          _ = _ := by rw [e2]; ring
      exact le_of_mul_le_mul_right h6 hBpos
    have s3 : (B : ℚ) * (k - 1) * (k + 2) ≤ 6 * β * (k * k) := by
      calc (B : ℚ) * (k - 1) * (k + 2) ≤ ((M (k - 2)).card + β) * (2 * k) * (k + 2) :=
            mul_le_mul_of_nonneg_right s1 (by positivity)
        _ = 2 * k * ((M (k - 2)).card * (k + 2)) + 2 * k * β * (k + 2) := by ring
        _ ≤ 2 * k * (2 * β * (k - 1)) + 2 * k * β * (k + 2) := by
            have := mul_le_mul_of_nonneg_left s2 (by positivity : (0 : ℚ) ≤ 2 * k); linarith
        _ = _ := by ring
    have s4 : 6 * (β : ℚ) * (k * k) < B * (k * k) := mul_lt_mul_of_pos_right hbadq (by positivity)
    nlinarith
  have hpt : f {v} = δ (k - 1) := by
    have h1 := hM 0 (by omega)
    have h2 : (M 0).card = 0 := by
      rw [Nat.choose_zero_right, Nat.cast_one, div_one] at h1
      have : ((M 0).card : ℚ) < 1 := by linarith
      have : (M 0).card < 1 := by exact_mod_cast this
      omega
    have h4 : (∅ : Finset α) ∉ M 0 := by rw [card_eq_zero.1 h2]; simp
    rw [mM] at h4
    have h5 : f (insert v (phi v ∅)) = ε 0 := by by_contra h; exact h4 ⟨rfl, h⟩
    rw [hlink 0 (by omega)] at h5
    simpa [phi] using h5
  -- the set of dominant colours
  let g : ℕ → ℕ := fun s => if s = k then δ 1 else δ s
  have hg1 : ∀ s, s ≤ k - 1 → g s = δ s := fun s hs => ite_eq_right (by omega)
  have hgk : g k = δ 1 := ite_eq_left rfl
  refine ⟨(Icc 1 k).image g, ?_, ?_, ?_⟩
  · refine residues (m := k + 1) (by omega) g ?_ ?_
    · intro s h1 h2
      by_cases hs1 : s = 1
      · subst hs1; rw [show k + 1 - 1 = k by omega, hgk, hg1 1 (by omega)]
      by_cases hsk : s = k
      · subst hsk; rw [show s + 1 - s = 1 by omega, hgk, hg1 1 (by omega)]
      rw [hg1 _ (by omega), hg1 _ (by omega)]
      exact hsym s (by omega) (by omega)
    · intro s t hs ht hst
      rcases Nat.lt_or_ge (s + t) k with h | h
      · rw [hg1 s (by omega), hg1 t (by omega), hg1 (s + t) (by omega)]
        exact htri s t hs ht (by omega)
      · have hstk : s + t = k := by omega
        rw [hstk, hgk, hg1 s (by omega), hg1 t (by omega)]
        by_cases hs1 : s = 1
        · subst hs1; exact Or.inr (Or.inl rfl)
        · have h5 := hsym s (by omega) (by omega)
          rw [show k + 1 - s = t + 1 by omega] at h5
          rcases htri t 1 ht le_rfl (by omega) with h6 | h6 | h6
          · exact Or.inr (Or.inr h6.symm)
          · left; rw [← h5, h6]
          · right; left; rw [← h5, h6]
  · intro x
    by_cases hx : x = v
    · subst hx
      exact mem_image.2 ⟨k - 1, by rw [mem_Icc]; omega, by rw [hpt, hg1 _ le_rfl]⟩
    · obtain ⟨a, rfl⟩ := exists_succAbove hx
      refine mem_image.2 ⟨1, by rw [mem_Icc]; omega, ?_⟩
      rw [hg1 1 (by omega), ← hsing a]
      simp [phi]
  · intro I hI hIΔ hIk
    have hnot : ∀ s, 1 ≤ s → s ≤ k - 1 → δ s ∉ I := by
      intro s h1 h2 h
      exact (Finset.disjoint_left.1 hIΔ) h (mem_image.2 ⟨s, by rw [mem_Icc]; omega, hg1 s h2⟩)
    have hnotF : ∀ S ∈ F, f S ∉ I := by
      intro S hS h
      obtain ⟨a1, a2, a3, -⟩ := hR _ (hI h)
      have := (hF S hS).2 _ a1 a2 a3
      have := hIk _ h; omega
    let Q : ℕ → Finset (Finset (Fin (2 * k + 1))) := fun u =>
      (powersetCard u univ).filter fun D => f D ∈ I
    have mQ : ∀ u D, D ∈ Q u ↔ D.card = u ∧ f D ∈ I := by
      intro u D; simp only [Q, mem_filter, mem_powersetCard, subset_univ, true_and]
    have hsplitQ : ∀ u (X Y : Finset (Finset α)),
        (∀ A : Finset α, A.card = u → f (phi v A) ∈ I → A ∈ X) →
        (∀ E : Finset α, E.card + 1 = u → f (insert v (phi v E)) ∈ I → E ∈ Y) →
        (Q u).card ≤ X.card + Y.card := by
      intro u X Y hX hY
      have h1 : Q u ⊆ X.image (phi v) ∪ Y.image (fun E => insert v (phi v E)) := by
        intro D hD
        obtain ⟨h1, h2⟩ := (mQ u D).1 hD
        by_cases hv : v ∈ D
        · obtain ⟨E, hE⟩ := exists_phi (v := v) (S := D.erase v) (by simp)
          have h4 : insert v (phi v E) = D := by rw [hE, insert_erase hv]
          refine mem_union_right _ (mem_image.2 ⟨E, hY E ?_ (by rw [h4]; exact h2), h4⟩)
          rw [← h1, ← h4, card_insert_phi]
        · obtain ⟨A, rfl⟩ := exists_phi hv
          exact mem_union_left _ (mem_image.2 ⟨A, hX A (by rw [← h1, card_phi]) h2, rfl⟩)
      exact (card_le_card h1).trans ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))
    have hsmall : ∀ u, 1 ≤ u → u ≤ k - 1 → ((Q u).card : ℚ) * B ≤ 2 * β * (2 * k + 1).choose u := by
      intro u h1 h2
      have h4 := hsplitQ u (N u) (M (u - 1))
        (fun A hA hf' => (mN _ _).2 ⟨hA, fun h => hnot u h1 h2 (h ▸ hf')⟩)
        (fun E hE hf' => (mM _ _).2 ⟨by omega, fun h => by
          rw [h, hlink (u - 1) (by omega)] at hf'
          exact hnot _ (by omega) (by omega) hf'⟩)
      have h5 : ((Q u).card : ℚ) ≤ (N u).card + (M (u - 1)).card := by exact_mod_cast h4
      have h6 := hδ u ⟨h1, h2⟩
      have h7 := hε (u - 1) (by omega)
      change ((N u).card : ℚ) * B ≤ _ at h6
      change ((M (u - 1)).card : ℚ) * B ≤ _ at h7
      have h8 : ((2 * k + 1).choose u : ℚ) = (2 * k).choose (u - 1) + (2 * k).choose u := by
        obtain ⟨w, rfl⟩ : ∃ w, u = w + 1 := ⟨u - 1, by omega⟩
        rw [Nat.choose_succ_succ]; push_cast; rfl
      rw [h8]
      have := mul_le_mul_of_nonneg_right h5 hBpos.le
      linarith
    have hmid : ((Q k).card : ℚ) * B ≤ 2 * β * (2 * k + 1).choose k := by
      let X := (powersetCard k (univ : Finset α)).filter fun A => f (phi v A) ∈ I
      have mX : ∀ A, A ∈ X ↔ A.card = k ∧ f (phi v A) ∈ I := by
        intro A; simp only [X, mem_filter, mem_powersetCard, subset_univ, true_and]
      have h1 := hsplitQ k X ℬ (fun A hA hf' => (mX A).2 ⟨hA, hf'⟩)
        (fun E hE hf' => (mℬ E).2 ⟨by omega, fun h => hnotF _ h hf'⟩)
      -- every k-set in X only extends to bad sets
      have h2 : ∀ A ∈ X, ∀ x ∉ A, (insert x A)ᶜ ∈ ℬ := by
        intro A hA x hx
        obtain ⟨a1, a2⟩ := (mX A).1 hA
        have hc : (insert x A).card = k + 1 := by rw [card_insert_of_notMem hx, a1]
        have hc' : (insert x A)ᶜ.card = k - 1 := by rw [card_compl, hα, hc]; omega
        by_contra hb
        have h4 : insert v (phi v (insert x A)ᶜ) ∈ F := by
          by_contra h; exact hb ((mℬ _).2 ⟨hc', h⟩)
        have hs := (hF _ h4).2
        have h5 : f (phi v A ∪ phi v {x}) = f (insert v (phi v (insert x A)ᶜ)) := by
          rw [← phi_union, ← phi_compl, hf.compl _ (phi_ne_empty (by simp)) phi_ne_univ,
            insert_eq, union_comm]
        have h6 : f (phi v A) ≠ f (phi v {x}) := by
          rw [hsing]; intro h; rw [h] at a2; exact hnot 1 le_rfl (by omega) a2
        have h7 := hf.tri (phi v A) (phi v {x}) (phi_ne_empty (by omega)) (phi_ne_empty (by simp))
          (phi_disj (disjoint_singleton_right.2 hx)) (by rw [← phi_union]; exact phi_ne_univ) h6
        rw [h5] at h7
        rcases h7 with h | h
        · exact hnotF _ h4 (h ▸ a2)
        · have := hs _ (phi_ne_empty (by simp)) phi_ne_univ h.symm
          rw [card_phi, card_singleton] at this; omega
      have h4 : X.card * k ≤ ℬ.card * (k + 1) := by
        refine card_mul_le_card_mul (fun (A E : Finset α) => A ⊆ Eᶜ) ?_ ?_
        · intro A hA
          have a1 := ((mX A).1 hA).1
          have h5 : (Aᶜ.image fun x => (insert x A)ᶜ).card = k := by
            rw [card_image_of_injOn, card_compl, hα, a1]; · omega
            intro x hx y hy hxy
            have h6 : insert x A = insert y A := compl_injective hxy
            have h7 : x ∈ insert y A := h6 ▸ mem_insert_self x A
            rw [mem_insert] at h7
            exact h7.resolve_right (by simpa using hx)
          refine h5.ge.trans (card_le_card fun E hE => ?_)
          obtain ⟨x, hx, rfl⟩ := mem_image.1 hE
          rw [mem_bipartiteAbove]
          exact ⟨h2 A hA x (by simpa using hx), by rw [compl_compl]; exact subset_insert _ _⟩
        · intro E hE
          have a1 := ((mℬ E).1 hE).1
          have h5 : (X.bipartiteBelow (fun (A E : Finset α) => A ⊆ Eᶜ) E) ⊆ powersetCard k Eᶜ := by
            intro A hA
            rw [mem_bipartiteBelow] at hA
            exact mem_powersetCard.2 ⟨hA.2, ((mX A).1 hA.1).1⟩
          refine (card_le_card h5).trans ?_
          rw [card_powersetCard, card_compl, hα, a1, show 2 * k - (k - 1) = k + 1 by omega,
            Nat.choose_succ_self_right]
      have e1 : ((2 * k).choose k : ℚ) * k = B * (k + 1) := by
        have := Nat.choose_succ_right_eq (2 * k) (k - 1)
        rw [show k - 1 + 1 = k by omega, show 2 * k - (k - 1) = k + 1 by omega] at this
        exact_mod_cast this
      have e2 : ((2 * k + 1).choose k : ℚ) = B + (2 * k).choose k := by
        obtain ⟨w, rfl⟩ : ∃ w, k = w + 1 := ⟨k - 1, by omega⟩
        rw [Nat.choose_succ_succ]; push_cast; rfl
      have h5 : (X.card : ℚ) * k ≤ β * (k + 1) := by
        have : (X.card : ℚ) * k ≤ ℬ.card * (k + 1) := by exact_mod_cast h4
        exact this.trans (mul_le_mul_of_nonneg_right hℬq (by positivity))
      have hkq : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
      have h6 : (X.card : ℚ) * B ≤ β * (2 * k).choose k := by
        have : (X.card : ℚ) * B * k ≤ β * (2 * k).choose k * k := by
          calc (X.card : ℚ) * B * k = (X.card : ℚ) * k * B := by ring
            _ ≤ (β : ℚ) * (k + 1) * B := mul_le_mul_of_nonneg_right h5 hBpos.le
            _ = (β : ℚ) * (((2 * k).choose k : ℚ) * k) := by rw [e1]; ring
            _ = _ := by ring
        exact le_of_mul_le_mul_right this hkq
      have h7 : ((Q k).card : ℚ) ≤ X.card + ℬ.card := by exact_mod_cast h1
      have h8 := mul_le_mul_of_nonneg_right h7 hBpos.le
      have h9 := mul_le_mul_of_nonneg_right hℬq hBpos.le
      have h10 : (0 : ℚ) ≤ β * B := by positivity
      have h11 : (0 : ℚ) ≤ β * (2 * k).choose k := by positivity
      rw [e2]; nlinarith
    have hflip : ∀ u, 1 ≤ u → u ≤ 2 * k → (Q u).card = (Q (2 * k + 1 - u)).card := by
      intro u h1 h2
      refine card_bij (fun D _ => Dᶜ) ?_ ?_ ?_
      · intro D hD
        obtain ⟨a1, a2⟩ := (mQ u D).1 hD
        have h0 : D ≠ ∅ := fun h => by rw [h] at a1; simp at a1; omega
        have hu : D ≠ univ := fun h => by rw [h, card_univ, Fintype.card_fin] at a1; omega
        exact (mQ _ _).2 ⟨by rw [card_compl, Fintype.card_fin, a1], by rw [hf.compl D h0 hu]; exact a2⟩
      · intro D _ E _ h; exact compl_injective h
      · intro D hD
        obtain ⟨a1, a2⟩ := (mQ _ D).1 hD
        have h0 : D ≠ ∅ := fun h => by rw [h] at a1; simp at a1; omega
        have hu : D ≠ univ := fun h => by rw [h, card_univ, Fintype.card_fin] at a1; omega
        exact ⟨Dᶜ, (mQ _ _).2 ⟨by rw [card_compl, Fintype.card_fin, a1]; omega,
          by rw [hf.compl D h0 hu]; exact a2⟩, compl_compl D⟩
    have hlow : ∀ u, 1 ≤ u → u ≤ k → ((Q u).card : ℚ) * B ≤ 2 * β * (2 * k + 1).choose u := by
      intro u h1 h2
      rcases Nat.lt_or_ge u k with h | h
      · exact hsmall u h1 (by omega)
      · obtain rfl : u = k := by omega
        exact hmid
    intro u h1 h2
    change ((Q u).card : ℚ) * B ≤ _
    rcases Nat.lt_or_ge k u with h | h
    · rw [hflip u h1 h2, ← Nat.choose_symm (by omega : u ≤ 2 * k + 1)]
      exact hlow _ (by omega) (by omega)
    · exact hlow u h1 h

end ArStar
