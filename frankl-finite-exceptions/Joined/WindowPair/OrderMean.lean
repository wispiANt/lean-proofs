module

public import Joined.WindowPair.SliceNorm

@[expose] public section

/-! Uniform orders `e : P ≃ Λ` of the labels. A function of the labels at the positions `T`
and a function of the set of labels at a disjoint set `S` of positions are correlated through
the disjoint average on the slice. This replaces the conditioning on the active sets in the
steps (2) to (6) of 17.2. -/

set_option linter.unusedSectionVars false

namespace WindowPair

open Finset Last.Lev
open scoped BigOperators

/-- The uniform mean over a finite type. -/
noncomputable def av {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ := (∑ i, f i)/Fintype.card ι

section Av
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem av_add (f g : ι → ℝ) : av (fun i => f i+g i) = av f+av g := by
  unfold av; rw [sum_add_distrib,add_div]

theorem av_sub (f g : ι → ℝ) : av (fun i => f i-g i) = av f-av g := by
  unfold av; rw [sum_sub_distrib,sub_div]

theorem av_mul_left (c : ℝ) (f : ι → ℝ) : av (fun i => c*f i) = c*av f := by
  unfold av; rw [← mul_sum,mul_div_assoc]

theorem av_mul_right (c : ℝ) (f : ι → ℝ) : av (fun i => f i*c) = av f*c := by
  unfold av; rw [← sum_mul,div_mul_eq_mul_div]

theorem av_sum {J : Type*} (s : Finset J) (f : J → ι → ℝ) :
    av (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, av (f j) := by
  unfold av; rw [sum_comm,sum_div]

theorem av_const [Nonempty ι] (c : ℝ) : av (fun _ : ι => c) = c := by
  unfold av
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ c (by positivity)

theorem av_mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

theorem av_nonneg {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ av f :=
  div_nonneg (sum_nonneg fun i _ => h i) (Nat.cast_nonneg _)

theorem av_equiv (E : κ ≃ ι) (f : ι → ℝ) : av (fun k => f (E k)) = av f := by
  unfold av; rw [Equiv.sum_comp E f,Fintype.card_congr E]

theorem av_comm (f : ι → κ → ℝ) : av (fun i => av (f i)) = av (fun k => av fun i => f i k) := by
  unfold av; rw [← sum_div,← sum_div,sum_comm,div_div,div_div,mul_comm]

theorem av_abs (f : ι → ℝ) : |av f| ≤ av fun i => |f i| := by
  unfold av
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem av_cauchy_sq (f g : ι → ℝ) :
    (av fun i => f i*g i)^2 ≤ (av fun i => f i^2)*av fun i => g i^2 := by
  unfold av
  rw [div_pow,div_mul_div_comm,← pow_two]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq univ f g) (sq_nonneg _)

theorem av_cauchy (f g : ι → ℝ) :
    |av fun i => f i*g i| ≤ Real.sqrt (av fun i => f i^2)*Real.sqrt (av fun i => g i^2) := by
  rw [← Real.sqrt_mul (av_nonneg fun i => sq_nonneg _),← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (av_cauchy_sq f g)

/-- Jensen. -/
theorem av_sq_le [Nonempty ι] (f : ι → ℝ) : (av f)^2 ≤ av fun i => f i^2 := by
  have h := av_cauchy_sq f (fun _ => 1)
  simp only [mul_one,one_pow,av_const] at h
  exact h
end Av

section Sets
variable {R P Λ : Type*} [Fintype R] [DecidableEq R] [Fintype P] [DecidableEq P]
  [Fintype Λ] [DecidableEq Λ]

theorem exists_perm_map {X Y : Finset R} (h : X.card = Y.card) :
    ∃ σ : Equiv.Perm R, X.map σ.toEmbedding = Y := by
  have h' : Fintype.card {x // x ∈ X} = Fintype.card {x // x ∈ Y} := by simpa using h
  let E := Fintype.equivOfCardEq h'
  refine ⟨E.extendSubtype,?_⟩
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact E.extendSubtype_mem x hx
  · rw [card_map,h]

/-- The image of a fixed set under a uniform permutation is a uniform set. -/
theorem perm_image (S : Finset R) (f : Finset R → ℝ) :
    av (fun τ : Equiv.Perm R => f (S.map τ.toEmbedding)) =
      realExpect (powersetCard S.card univ) f := by
  classical
  let V := powersetCard S.card (univ : Finset R)
  let F (X : Finset R) := (univ : Finset (Equiv.Perm R)).filter fun τ =>
    S.map τ.toEmbedding = X
  have hS : S ∈ V := mem_powersetCard.mpr ⟨subset_univ _,rfl⟩
  have hF (X) (hX : X ∈ V) : (F X).card = (F S).card := by
    obtain ⟨σ,hσ⟩ := exists_perm_map (mem_powersetCard.mp hX).2.symm
    symm
    apply card_bij (fun τ _ => σ*τ)
    · intro τ hτ
      simp only [F,mem_filter,mem_univ,true_and] at hτ ⊢
      have : (σ*τ).toEmbedding = τ.toEmbedding.trans σ.toEmbedding := rfl
      rw [this,← map_map,hτ,hσ]
    · intro a _ b _ h; exact mul_left_cancel h
    · intro τ hτ
      refine ⟨σ⁻¹*τ,?_,by simp⟩
      simp only [F,mem_filter,mem_univ,true_and] at hτ ⊢
      have : (σ⁻¹*τ).toEmbedding = τ.toEmbedding.trans σ.symm.toEmbedding := rfl
      rw [this,← map_map,hτ,← hσ,map_map]
      ext x; simp
  have hpos : 0 < (F S).card := card_pos.mpr ⟨1,by
    simp only [F,mem_filter,mem_univ,true_and]; exact map_refl⟩
  have h := expect_fiber (U := (univ : Finset (Equiv.Perm R))) (V := V)
    (fun τ => S.map τ.toEmbedding)
    (fun τ _ => mem_powersetCard.mpr ⟨subset_univ _,card_map _⟩) hpos hF f
  rw [expect_eq_sum_div_card] at h
  exact h

/-- The set of labels at fixed positions is a uniform set. -/
theorem order_image [Nonempty (P ≃ Λ)] (S : Finset P) (f : Finset Λ → ℝ) :
    av (fun e : P ≃ Λ => f (S.map e.toEmbedding)) =
      realExpect (powersetCard S.card univ) f := by
  obtain ⟨e₀⟩ := ‹Nonempty (P ≃ Λ)›
  let E : Equiv.Perm P ≃ (P ≃ Λ) :=
    ⟨fun τ => τ.trans e₀,fun e => e.trans e₀.symm,fun τ => by ext; simp,fun e => by ext; simp⟩
  rw [← av_equiv E]
  have h := perm_image S (fun X => f (X.map e₀.toEmbedding))
  have h₁ : (fun τ : Equiv.Perm P => f (S.map (E τ).toEmbedding)) =
      fun τ => f ((S.map τ.toEmbedding).map e₀.toEmbedding) := by
    funext τ; rw [map_map]; rfl
  rw [h₁,h]
  refine Finset.expect_equiv (Equiv.finsetCongr e₀) ?_ ?_
  · intro X; simp [mem_powersetCard]
  · intro X _; rfl

/-- Permutations of the positions outside `T`. -/
abbrev Off (T : Finset P) := Equiv.Perm {p : P // p ∉ T}

def off {T : Finset P} (τ : Off T) : Equiv.Perm P := Equiv.Perm.ofSubtype τ

theorem off_apply {T : Finset P} (τ : Off T) {p : P} (hp : p ∈ T) : off τ p = p :=
  Equiv.Perm.ofSubtype_apply_of_not_mem τ (not_not.mpr hp)

/-- Averaging over the positions off `T` is the disjoint average. -/
theorem off_image {T S : Finset P} (hST : Disjoint S T) (e : P ≃ Λ) (h : Finset Λ → ℝ) :
    av (fun τ : Off T => h (S.map ((off τ).trans e).toEmbedding)) =
      dis univ S.card h (T.map e.toEmbedding) := by
  classical
  let S' : Finset {p : P // p ∉ T} := S.subtype (· ∉ T)
  let ι : {p : P // p ∉ T} ↪ Λ := (Function.Embedding.subtype _).trans e.toEmbedding
  have hS' : S'.map (Function.Embedding.subtype _) = S := by
    rw [subtype_map]
    exact filter_true_of_mem fun p hp => disjoint_left.mp hST hp
  have hc : S'.card = S.card := by rw [← card_map (Function.Embedding.subtype _),hS']
  have h₁ (τ : Off T) : S.map ((off τ).trans e).toEmbedding = (S'.map τ.toEmbedding).map ι := by
    rw [← hS']
    simp only [map_map]
    congr 1
    ext p
    simp [ι,off]
  simp only [h₁]
  rw [perm_image S' (fun X => h (X.map ι)),hc]
  change realExpect _ _ = realExpect _ _
  have hinj : Set.InjOn (fun X : Finset {p : P // p ∉ T} => X.map ι)
      (powersetCard S.card (univ : Finset {p : P // p ∉ T}) : Set _) :=
    fun _ _ _ _ h => map_injective ι h
  have him : (powersetCard S.card (univ : Finset {p : P // p ∉ T})).image (fun X => X.map ι) =
      powersetCard S.card (univ \ T.map e.toEmbedding) := by
    have : (univ \ T.map e.toEmbedding) = (univ : Finset {p : P // p ∉ T}).map ι := by
      ext x
      simp only [mem_sdiff,mem_univ,true_and,mem_map]
      constructor
      · intro hx
        refine ⟨⟨e.symm x,fun hh => hx ⟨_,hh,by simp⟩⟩,by simp [ι]⟩
      · rintro ⟨⟨p,hp⟩,rfl⟩ ⟨q,hq,he⟩
        have : q = p := e.injective he
        exact hp (this ▸ hq)
    rw [this,powersetCard_map]
    ext X; simp [mapEmbedding]
  rw [← him]
  exact (expect_image hinj).symm

end Sets

end WindowPair
