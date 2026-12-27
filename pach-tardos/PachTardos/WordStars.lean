module

public import PachTardos.ReverseBall
public import PachTardos.Stars

@[expose] public section
noncomputable section
namespace PT.W
open Finset
variable {n t m : ℕ} {b : Sizes n} {x y z : Word b} {A B : Row b}
  {i : Fin n} {a : Fin (b i)} {I : Finset (Fin n)}

lemma star_ball (i : Fin n) (x : Word b) : star b i (x i) = ball {i} x 0 := by
  ext y
  rw [ball_eq]
  simp [star]

lemma strict_prob (hb : valid b) (hf : binary b = ∅) (j : Fin n) : prob b j < 1/2 := by
  have h : b j ≠ 2 := fun e => by
    have h' : j ∈ binary b := mem_filter.mpr ⟨mem_univ _,e⟩
    simp [hf] at h'
  have hh := hb.2 j
  exact one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast (show 2 < b j by omega))

lemma stars (hb : valid b) (hf : binary b = ∅) (hi : top (prob b) i)
    (h : agree 1 A B) :
    value A B ≤ Q b ^ 2 * prob b i ^ 2 ∧
    (value A B = Q b ^ 2 * prob b i ^ 2 →
      ∃ j z, top (prob b) j ∧ A = ball {j} z 0 ∧ B = A) := by
  let u := center hb.2
  have hp := prob_capped hb
  have hl := strict_prob hb hf i
  refine W.induction u (fun X Y => value X Y ≤ Q b ^ 2 * prob b i ^ 2 ∧
    (value X Y = Q b ^ 2 * prob b i ^ 2 →
      ∃ j z, top (prob b) j ∧ X = ball {j} z 0 ∧ Y = X)) ?_ ?_ h
  · intro X Y hc hs _
    obtain ⟨hle,he⟩ := reduction hb hs hc (pow_pos (hp.2 i).1 2)
      fun _ _ hcd => (star_bound hp hi hl hcd).1
    refine ⟨hle,fun hv => ?_⟩
    obtain ⟨hx,hy,hh⟩ := he hv
    obtain ⟨j,hj,hX,hY⟩ := (star_bound hp hi hl (records_cross hs hc)).2 hh
    exact ⟨j,u,hj,by rw [ball_eq,hx,hX],by rw [hy,hY,← hx]⟩
  intro X Y hc j d _ ih
  rw [value_compress] at ih
  refine ⟨ih.1,fun he => ?_⟩
  obtain ⟨k,z,hk,hx,hy⟩ := ih.2 he
  obtain ⟨v,hx',hy'⟩ := reverse_ball hb.2 le_rfl (.inr rfl) (by simp)
    (by simp [hf]) hc hx (hy.trans hx)
  exact ⟨k,v,hk,hx',hy'.trans hx'.symm⟩

lemma star_attain (hb : valid b) (i : Fin n) (z : Word b) :
    agree 1 (ball {i} z 0) (ball {i} z 0) ∧
    value (ball {i} z 0) (ball {i} z 0) = Q b ^ 2 * prob b i ^ 2 := by
  rw [ball_eq,lift_value hb,star_mass,sq (prob b i)]
  exact ⟨lift_agree (star_cross i) z,rfl⟩

theorem no_binary_one (hb : valid b) (hf : binary b = ∅) (hi : top (prob b) i) :
    optimalWords b 1 (Q b ^ 2 / (b i : ℝ)^2) wordOne := by
  have he : Q b ^ 2 / (b i : ℝ)^2 = Q b ^ 2 * prob b i ^ 2 := by
    rw [prob,div_pow,one_pow,mul_one_div]
  rw [he]
  constructor
  · refine ⟨⟨_,_,star_attain hb i (center hb.2)⟩,?_⟩
    rintro v ⟨X,Y,h,rfl⟩
    exact (stars hb hf hi h).1
  intro X Y
  rw [wordOne,if_pos hf]
  constructor
  · rintro ⟨hc,hv⟩
    obtain ⟨j,z,hj,hx,hy⟩ := (stars hb hf hi hc).2 hv
    exact ⟨j,z j,hj,hx.trans (star_ball j z).symm,hy⟩
  rintro ⟨j,d,hj,hx,hy⟩
  let z := Function.update (center hb.2) j d
  have hz : z j = d := Function.update_self _ _ _
  have hh : X = ball {j} z 0 := by rw [← star_ball,hz,hx]
  rw [hy,hh,le_antisymm (hj i) (hi j)]
  exact star_attain hb j z
end PT.W
