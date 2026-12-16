module

public import EK.Basic
public import EMC.SwapAvg

@[expose] public section


open Finset EMC Equiv
noncomputable section
namespace EK.Counting

variable {α : Type*} [DecidableEq α] [Fintype α] {A B C s : Finset α}

abbrev act (σ : Perm α) (A : Finset α) := A.map σ.toEmbedding

omit [DecidableEq α] in
lemma move (ha : A ⊆ s) (hb : B ⊆ s) (hc : A.card = B.card) :
    ∃ τ : Perm α, act τ A = B ∧ ∀ x ∉ s, τ x = x := by
  let e := A.equivOfCardEq hc
  let f : A ⊕ {x // x ∉ s} → α := Sum.elim Subtype.val Subtype.val
  let g : A ⊕ {x // x ∉ s} → α := Sum.elim (fun x => (e x).val) Subtype.val
  have hf : Function.Injective f := by
    rintro (x|x) (y|y) h <;> simp only [f, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg _ (Subtype.ext h)
    · exact (y.property (h ▸ ha x.property)).elim
    · exact (x.property (h.symm ▸ ha y.property)).elim
    · exact congrArg _ (Subtype.ext h)
  have hg : Function.Injective g := by
    rintro (x|x) (y|y) h <;> simp only [g, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg _ (e.injective (Subtype.ext h))
    · exact (y.property (h ▸ hb (e x).property)).elim
    · exact (x.property (h.symm ▸ hb (e y).property)).elim
    · exact congrArg _ (Subtype.ext h)
  obtain ⟨τ,hτ⟩ := Perm.exists_extending_pair f g hf hg
  refine ⟨τ, eq_of_subset_of_card_le ?_ (by simp [act, hc]), fun x hx => hτ (.inr ⟨x,hx⟩)⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  change τ x ∈ B
  have h : τ x = (e ⟨x,hx⟩).val := hτ (.inl ⟨x,hx⟩)
  rw [h]
  exact (e ⟨x,hx⟩).property

omit [DecidableEq α] [Fintype α] in
lemma fix (d : Disjoint A s) {τ : Perm α} (h : ∀ x ∉ s, τ x = x) : act τ A = A := by
  refine eq_of_subset_of_card_le ?_ (by simp [act])
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  change τ x ∈ A
  rwa [h x (disjoint_left.mp d hx)]

omit [DecidableEq α] [Fintype α] in
lemma act_mul (σ τ : Perm α) (A : Finset α) :
    act (σ * τ) A = act σ (act τ A) := by simp only [act, map_map]; rfl

omit [DecidableEq α] [Fintype α] in
@[simp] lemma act_one (X : Finset α) : act 1 X = X := map_refl

omit [DecidableEq α] [Fintype α] in
lemma relabel (σ : Perm α) (j : ℕ) (s : Finset α) (f : Finset α → ℝ) :
    avg (layer j (act σ s)) f = avg (layer j s) (fun T => f (act σ T)) := by
  unfold avg
  congr 1
  · symm
    apply sum_bij' (fun X _ => act σ X) (fun X _ => act σ.symm X)
    · intro X hx
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hx
      exact mem_powersetCard.mpr ⟨map_subset_map.mpr hs, by simp [act,hc]⟩
    · intro X hx
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hx
      refine mem_powersetCard.mpr ⟨?_, by simp [act,hc]⟩
      have : act σ.symm X ⊆ act σ.symm (act σ s) := map_subset_map.mpr hs
      simpa [← act_mul, show σ.symm = σ⁻¹ by rfl] using
        (show act σ.symm X ⊆ act σ.symm (act σ s) from this)
    · intro X _
      rw [← act_mul, show σ.symm = σ⁻¹ by rfl, inv_mul_cancel]
      exact act_one _
    · intro X _
      rw [← act_mul, show σ.symm = σ⁻¹ by rfl, mul_inv_cancel]
      exact act_one _
    · intros; rfl
  · simp [layer,act]

lemma roll {j : ℕ} (ha : A ∈ layer j s) (g : Perm α → Finset α → ℝ)
    (hg : ∀ τ : Perm α, (∀ x ∉ s, τ x = x) → ∀ σ T, g (σ*τ) T = g σ T) :
    avg univ (fun σ => g σ (act σ A)) =
      avg univ (fun σ => avg (layer j (act σ s)) (g σ)) := by
  obtain ⟨has,hac⟩ := mem_powersetCard.mp ha
  have e (T) (ht : T ∈ layer j s) :
      avg univ (fun σ => g σ (act σ A)) = avg univ (fun σ => g σ (act σ T)) := by
    obtain ⟨hts,htc⟩ := mem_powersetCard.mp ht
    obtain ⟨τ,rfl',hτ⟩ := move has hts (hac.trans htc.symm)
    unfold avg
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulRight τ) (fun σ => g σ (act σ A))]
    exact sum_congr rfl fun σ _ => by simp only [Equiv.coe_mulRight, act_mul, rfl', hg τ hτ]
  rw [← avg_const (show (layer j s).Nonempty from ⟨A,ha⟩)
    (avg univ (fun σ => g σ (act σ A))), avg_congr e]
  simp_rw [relabel]
  simp only [avg, ← sum_div]
  rw [sum_comm, div_right_comm]

lemma avg1 {i : ℕ} (ha : A.card = i) (f : Finset α → ℝ) :
    avg univ (fun σ : Perm α => f (act σ A)) = avg (layer i univ) f := by
  rw [roll (mem_powersetCard.mpr ⟨subset_univ A,ha⟩) (fun _ T => f T) (by intros; rfl)]
  simp [act, avg_const univ_nonempty]

lemma avg2 {i j : ℕ} (ha : A.card = i) (hb : B.card = j) (d : Disjoint A B)
    (f : Finset α → Finset α → ℝ) :
    avg univ (fun σ : Perm α => f (act σ A) (act σ B)) =
      avg (layer i univ) (fun X => avg (layer j (univ \ X)) (f X)) := by
  have bs : B ⊆ univ \ A := subset_sdiff.mpr ⟨subset_univ _,d.symm⟩
  rw [roll (mem_powersetCard.mpr ⟨bs,hb⟩) (fun σ T => f (act σ A) T) (by
    intro τ h σ T
    rw [act_mul, fix disjoint_sdiff h])]
  rw [← avg1 ha (fun X => avg (layer j (univ \ X)) (f X))]
  simp [act, Finset.map_sdiff]

lemma avg3 {i j l : ℕ} (ha : A.card = i) (hb : B.card = j) (hc : C.card = l)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (f : Finset α → Finset α → Finset α → ℝ) :
    avg univ (fun σ : Perm α => f (act σ A) (act σ B) (act σ C)) =
      avg (layer i univ) (fun X => avg (layer j (univ \ X)) (fun Y =>
        avg (layer l ((univ \ X) \ Y)) (f X Y))) := by
  have cs : C ⊆ (univ \ A) \ B := subset_sdiff.mpr
    ⟨subset_sdiff.mpr ⟨subset_univ _,ac.symm⟩,bc.symm⟩
  have ds : Disjoint A ((univ \ A) \ B) := disjoint_sdiff.mono_right sdiff_subset
  rw [roll (mem_powersetCard.mpr ⟨cs,hc⟩) (fun σ T => f (act σ A) (act σ B) T) (by
    intro τ h σ T
    rw [act_mul, act_mul, fix ds h, fix disjoint_sdiff h])]
  rw [← avg2 ha hb ab (fun X Y => avg (layer l ((univ \ X) \ Y)) (f X Y))]
  simp [act, Finset.map_sdiff]

end EK.Counting
