module

public import Many.Near

@[expose] public section


open Finset
namespace EF
variable {n r d : ℕ} {A : Family n} {p : ℝ}

lemma mass_perm (p : ℝ) (A : Family n) (e : Equiv.Perm (Fin n)) :
    μ p (relabel A e) = μ p A := by
  unfold μ relabel
  rw [sum_image (map_injective _).injOn]
  simp

lemma map_compl_eq (X : PointSet n) (e : Equiv.Perm (Fin n)) :
    (X.map e.toEmbedding)ᶜ = Xᶜ.map e.toEmbedding := by
  ext; simp

lemma identify (hn : n = r*d) (h : Tight r d (dual A))
    (small : ∀ Y : PointSet n, Y.card < d → Y ∈ dual A) :
    ∃ e, A = relabel (H n r d) e := by
  obtain ⟨x,hs⟩ := h.star
  have cut := h.cutoff small hs
  obtain ⟨e,he⟩ := transport (show (initial n (r*d-1)).card = ({x}ᶜ : PointSet n).card by
    rw [initial_card (by omega),card_compl,card_singleton,Fintype.card_fin,hn])
  refine ⟨e,?_⟩
  ext Z
  let X := Z.map e.symm.toEmbedding
  have eq : X.map e.toEmbedding = Z := by ext; simp [X]
  have mem : Z ∈ relabel (H n r d) e ↔ X ∈ H n r d := by
    rw [← eq,relabel,mem_image]
    simp only [(map_injective _).eq_iff,exists_eq_right]
  have dualZ : Zᶜ ∈ dual A ↔ Z ∈ A := by simp
  rw [mem,← dualZ]
  have card : Xᶜ.card = Zᶜ.card := by rw [← eq,map_compl_eq X e,card_map]
  have sub : Xᶜ ⊆ initial n (r*d-1) ↔ Zᶜ ⊆ ({x}ᶜ : PointSet n) := by
    rw [← eq,map_compl_eq X e,← he,map_subset_map]
  simp only [H,mem_filter,mem_univ,true_and,card,sub]
  constructor
  · intro hz
    rcases (cut _ hz).eq_or_lt with hZ|hZ
    · have hr : Zᶜ ∈ rank (dual A) d := mem_filter.mpr ⟨hz,hZ⟩
      rw [hs] at hr
      exact Or.inr ⟨hZ,(mem_powersetCard.mp hr).1⟩
    exact Or.inl hZ
  · rintro (lt|⟨hc,hsu⟩)
    · exact small _ lt
    have hr : Zᶜ ∈ rank (dual A) d := by rw [hs]; exact mem_powersetCard.mpr ⟨hsu,hc⟩
    exact (mem_filter.mp hr).1

theorem rigidity (r d : ℕ) (hr : 3 ≤ r) (hd : 2 ≤ d) (p : ℝ)
    (hp : 0 < p) (hu : p < 1) (hl : 0 < odds p) (hs : odds p < 1 / 2^(r*d)) :
    optimum (r*d) r 1 p (μ p (H (r*d) r d)) ∧
    ∀ F : Family (r*d), admissible r 1 F →
      (μ p F = μ p (H (r*d) r d) ↔ ∃ e, F = relabel (H (r*d) r d) e) := by
  have hn : 0 < r*d := by positivity
  have key (F : Family (r*d)) (hf : admissible r 1 F)
      (he : μ p (H (r*d) r d) ≤ μ p F) : ∃ e, F = relabel (H (r*d) r d) e := by
    rw [hMass hp (by omega) (by omega),measure_dual hp F] at he
    obtain ⟨sm,hi⟩ := forced (by omega : 0 < d) hl hs
      (le_of_mul_le_mul_left he (by positivity))
    exact identify rfl ⟨rfl,hr,hd,safe_dual hf hn,hi⟩ sm
  refine ⟨⟨⟨_,feasible _ _ _ _ (by omega) (by omega) (by omega) (by omega),rfl⟩,?_⟩,?_⟩
  · intro F hf
    by_contra! ht
    obtain ⟨e,rfl⟩ := key F hf ht.le
    rw [mass_perm] at ht
    exact lt_irrefl _ ht
  intro F hf
  refine ⟨fun h => key F hf h.ge,?_⟩
  rintro ⟨e,rfl⟩
  exact mass_perm _ _ _

end EF
