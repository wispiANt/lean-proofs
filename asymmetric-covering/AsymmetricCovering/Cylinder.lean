module
public import AsymmetricCovering.Cells

@[expose] public section
namespace AsymmetricCovering.Cells
open Finset
open scoped Classical
noncomputable section
variable {B U A : Type} [Fintype B] [DecidableEq B] [Fintype U]

def prob (p : B → U → ℝ) (E : (B → U) → Prop) :=
  ∑ x, if E x then mass p x else 0

theorem cylinder (p : B → U → ℝ) (hp : ∀ b, ∑ u, p b u = 1)
    (S : Finset B) (E : B → U → Prop) (q : ℝ)
    (hq : ∀ b ∈ S, (∑ u, if E b u then p b u else 0) = q) :
    prob p (fun x => ∀ b ∈ S, E b (x b)) = q ^ S.card := by
  let f := fun b u => if b ∈ S → E b u then p b u else 0
  have he (x : B → U) : (if ∀ b ∈ S, E b (x b) then mass p x else 0) = mass f x := by
    split
    · rename_i h
      exact prod_congr rfl fun b _ => (ite_eq_left (h b)).symm
    · rename_i h
      push Not at h
      obtain ⟨b,hb,hu⟩ := h
      exact (prod_eq_zero (mem_univ b) (show f b (x b) = 0 by simp [f,hb,hu])).symm
  unfold prob
  trans ∑ x, mass f x
  · refine sum_congr rfl fun x _ => ?_
    convert he x using 2
  rw [total,← prod_subset (subset_univ S)]
  · rw [← prod_const]
    exact prod_congr rfl fun b hb => by simpa [f,hb] using hq b hb
  · intro b _ hb
    simp [f,hb,hp]

theorem distinct_tests [Fintype A] (p : B → U → ℝ) (hp : ∀ b, ∑ u, p b u = 1)
    (f : A → B) (hf : Function.Injective f) (E : A → U → Prop) (q : ℝ)
    (hq : ∀ a, (∑ u, if E a u then p (f a) u else 0) = q) :
    prob p (fun x => ∀ a, E a (x (f a))) = q ^ Fintype.card A := by
  let G := fun b u => ∀ a, f a = b → E a u
  have he (a : A) (u : U) : G (f a) u ↔ E a u := by simp [G,hf.eq_iff]
  have hm (b) (hb : b ∈ univ.image f) : (∑ u, if G b u then p b u else 0) = q := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hb
    simpa only [he] using hq a
  have h := cylinder p hp (univ.image f) G q (by
    intro b hb
    rw [← hm b hb]
    exact sum_congr rfl fun u _ => by congr 1)
  rw [card_image_of_injective _ hf, card_univ] at h
  simpa only [forall_mem_image,mem_univ,true_implies,he] using h

end
end AsymmetricCovering.Cells
