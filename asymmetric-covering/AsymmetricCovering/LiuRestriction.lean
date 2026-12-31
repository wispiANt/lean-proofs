module
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.GroupTheory.Index

/-! Liu Lemma 4.3. Count nonzero kernel vectors instead of multiplying
conditional independence probabilities for the images of a basis. -/
@[expose] public section
namespace AsymmetricCovering.Liu
open Finset
open scoped Classical
noncomputable section
variable {K V W I : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Fintype K] [Fintype W] [Fintype I]

omit [Fintype K] in
theorem evaluation_count [Fintype (V →ₗ[K] W)] (x : V) (hx : x ≠ 0) :
    (univ.filter (fun C : V →ₗ[K] W => C x = 0)).card * Fintype.card W =
      Fintype.card (V →ₗ[K] W) := by
  let f := (LinearMap.applyₗ (R := K) (M₂ := W) x).toAddMonoidHom
  have hs : Function.Surjective f := by
    obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one K hx
    intro w
    refine ⟨φ.smulRight w, ?_⟩
    change φ x • w = w
    rw [hφ,one_smul]
  have h := AddSubgroup.card_ker_mul_card_of_surjective hs
  rw [← Fintype.card_subtype,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card]
  exact h

def bad (C : V →ₗ[K] W) (e : W →ₗ[K] V) := ¬ Function.Bijective (C.comp e)

theorem bad_charge (C : V →ₗ[K] W) (e : W →ₗ[K] V) (h : bad C e) :
    Fintype.card K - 1 ≤ ((univ.erase (0 : W)).filter (fun w => C (e w) = 0)).card := by
  have hn : ¬ Function.Injective (C.comp e) :=
    fun hi => h ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩)
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨x,y,hxy,hne⟩ := hn
  have hz : C (e (x-y)) = 0 := by
    change C (e x) = C (e y) at hxy
    rw [map_sub,map_sub,sub_eq_zero.mpr hxy]
  let S := univ.erase (0 : K)
  have hs : S.card = Fintype.card K - 1 := by simp [S,card_erase_of_mem]
  rw [← hs,← card_image_of_injective S (smul_left_injective K (sub_ne_zero.mpr hne))]
  apply card_le_card
  intro w hw
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hw
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨smul_ne_zero (mem_erase.mp hk).1 (sub_ne_zero.mpr hne),
    mem_univ _⟩,by rw [map_smul,map_smul,hz,smul_zero]⟩

theorem bad_count [Fintype (V →ₗ[K] W)] (e : W →ₗ[K] V) (he : Function.Injective e) :
    (univ.filter fun C : V →ₗ[K] W => bad C e).card * (Fintype.card K - 1) ≤
      Fintype.card (V →ₗ[K] W) := by
  let S := univ.erase (0 : W)
  let T := univ.filter (fun C : V →ₗ[K] W => bad C e)
  have bound : T.card * (Fintype.card K - 1) ≤
      ∑ C : V →ₗ[K] W, (S.filter fun w => C (e w) = 0).card := by
    rw [← smul_eq_mul,← sum_const]
    apply (sum_le_sum (s := T) (fun C hc => bad_charge C e (mem_filter.mp hc).2)).trans
    exact sum_le_sum_of_subset (subset_univ _)
  apply bound.trans
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := W))
  simp only [card_filter]
  rw [sum_comm,sum_mul]
  calc
    _ = ∑ _ ∈ S, Fintype.card (V →ₗ[K] W) := by
      apply sum_congr rfl
      intro w hw
      have hne : e w ≠ 0 := by
        rw [← map_zero e]
        exact he.ne (mem_erase.mp hw).1
      rw [← card_filter]
      exact evaluation_count _ hne
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left _ (card_le_univ S)

theorem random_restriction [Finite V] (e : I → W →ₗ[K] V) (he : ∀ i, Function.Injective (e i)) :
    ∃ C : V →ₗ[K] W, (univ.filter (fun i => bad C (e i))).card * (Fintype.card K - 1) ≤
      Fintype.card I := by
  let : Finite (V →ₗ[K] W) := Finite.of_injective
    (fun f : V →ₗ[K] W => (f : V → W)) (fun _ _ h => LinearMap.ext (congrFun h))
  let := Fintype.ofFinite (V →ₗ[K] W)
  by_contra! h
  have hlt := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun C _ => h C)
  refine (not_le.mpr hlt) ?_
  simp only [card_filter]
  rw [← sum_mul,sum_comm,sum_mul]
  rw [sum_const,smul_eq_mul,mul_comm,← smul_eq_mul,← card_univ (α := I),← sum_const,card_univ]
  refine sum_le_sum fun i _ => ?_
  rw [← card_filter]
  exact bad_count _ (he i)

end
end AsymmetricCovering.Liu
