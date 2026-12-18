module

public import Nikiforov.Indicators
public import Nikiforov.Bipartite
public import Nikiforov.Move

public section
open Finset SimpleGraph
open scoped Classical
namespace Nikiforov.Balanced
variable {n r : ℕ} {G : SimpleGraph (Fin n)} {p : ℝ}

theorem represent (hf : G.CliqueFree (r+1)) (hp : CompleteParts G) :
    ∃ c : Fin n → Fin r, G = complete c := by
  let R : Setoid (Fin n) := ⟨_,hp⟩
  let Q := Quotient R
  let : Fintype Q := Fintype.ofFinite Q
  have hcard : Fintype.card Q ≤ r := by
    let S := univ.image (Quotient.out : Q → Fin n)
    have he : S.card = Fintype.card Q := by
      rw [show S = _ from rfl, card_image_of_injective _ Quotient.out_injective, card_univ]
    have hcl : G.IsNClique S.card S := by
      refine ⟨?_,rfl⟩
      intro i hi j hj hne
      obtain ⟨u,_,rfl⟩ := mem_image.mp hi
      obtain ⟨v,_,rfl⟩ := mem_image.mp hj
      by_contra h
      have H : Quotient.mk R u.out = Quotient.mk R v.out := Quotient.sound h
      rw [Quotient.out_eq, Quotient.out_eq] at H
      exact hne (congrArg Quotient.out H)
    by_contra! hn
    exact hcl.not_cliqueFree (hf.mono (by omega))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Q ≤ Fintype.card (Fin r) by simpa using hcard)
  refine ⟨fun i => e (Quotient.mk R i), ?_⟩
  ext i j
  change G.Adj i j ↔ e (Quotient.mk R i) ≠ e (Quotient.mk R j)
  rw [ne_eq, e.injective.eq_iff, Quotient.eq]
  exact not_not.symm

theorem sum_sizes (c : Fin n → Fin r) : ∑ i, sizes c i = n := by
  unfold sizes
  norm_cast
  rw [sum_card_fiberwise_eq_card_filter]
  simp

theorem edges_eq (hn : r ≤ n) (c : Fin n → Fin r) :
    2 * edges (complete c) = (n:ℝ)^2 - ∑ i, sizes c i^2 := by
  have he := complete_energy c hn (show (0:ℝ) < 2 by norm_num)
  simp only [energy, Real.rpow_two, sq_abs] at he
  rw [← second, he, second_moment (sizes c) (fun _ => Nat.cast_nonneg _), sum_sizes]

theorem min_sq (hr : 0 < r) (c d : Fin n → Fin r)
    (h : ∀ i j, sizes c i ≤ sizes c j + 1) :
    ∑ i, sizes c i ^ 2 ≤ ∑ i, sizes d i ^ 2 := by
  let k : Fin r := ⟨0,hr⟩
  obtain ⟨i,_,hi⟩ := exists_min_image univ (sizes c) ⟨k,mem_univ _⟩
  have hu (j : Fin r) : sizes d j ≤ sizes c i ∨ sizes c i + 1 ≤ sizes d j := by
    unfold sizes
    norm_cast
    omega
  have hl (j : Fin r) :
      sizes c j^2 - (2*sizes c i+1)*sizes c j ≤ sizes d j^2 - (2*sizes c i+1)*sizes d j := by
    have H := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hi j (mem_univ _)))
      (sub_nonpos.mpr (h j i))
    rcases hu j with h₁ | h₁
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h₁)
        (show sizes d j - (sizes c i+1) ≤ 0 by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ sizes d j - sizes c i by linarith) (sub_nonneg.mpr h₁)]
  have H := sum_le_sum (s := univ) fun j _ => hl j
  simpa only [sum_sub_distrib, ← mul_sum, sum_sizes, sub_le_sub_iff_right] using H

theorem iso_of_sizes (hr : 0 < r) (hn : r ≤ n) (c : Fin n → Fin r)
    (h : ∀ i j, sizes c i ≤ sizes c j + 1) :
    Nonempty (complete c ≃g turanGraph n r) := by
  let d : Fin n → Fin r := fun i => ⟨i.val % r, Nat.mod_lt _ hr⟩
  have hd : complete d = turanGraph n r := by
    ext i j
    exact not_congr Fin.ext_iff
  have he : edges (complete d) ≤ edges (complete c) := by
    linarith [min_sq hr c d h, edges_eq hn c, edges_eq hn d]
  have ht : (complete d).IsTuranMaximal r :=
    isTuranMaximal_of_iso (by rw [hd]) hr
  have hm : (complete c).IsTuranMaximal r := by
    refine ⟨complete_free c, ?_⟩
    intro H _ hH
    exact (ht.2 hH).trans (Nat.cast_le.mp he)
  have hi := hm.nonempty_iso_turanGraph
  rw [Fintype.card_fin] at hi
  exact hi

end Nikiforov.Balanced
