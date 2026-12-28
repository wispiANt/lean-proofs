module

public import Joined.Tree.RepartitionPolynomialBootstrap
public import Joined.Tree.RepartitionRankSubsequence

@[expose] public section

open Filter
open scoped Topology

namespace WindowTree

/-- If all convergent subsequences obey the finite-rank recurrence
with common constants, the original sequence has the same
eventual bounds at each fixed rank. -/
theorem repartition_eventual_rank_powers
    (d : ℕ → ℕ → ℝ) (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hd : ∀ n k, d n k ∈ Set.Icc 0 1)
    (hpoly : ∀ k, ∀ᶠ n in atTop, d n k ≤ A/((k : ℝ)+1))
    (hrec : ∀ a : ℕ, ∀ p : ℝ, ∃ F E : ℝ, 0 ≤ F ∧ 0 ≤ E ∧
      ∀ (f : ℕ → ℕ) (u : ℕ → ℝ), StrictMono f →
        (∀ k, Tendsto (fun n => d (f n) k) atTop (𝓝 (u k))) →
        ∀ k : ℕ, 5 ≤ k →
          let b : ℕ := 2^a
          u k ≤ C*(u (k-1)*u (k/2-1))^(5/8 : ℝ)+
            (b : ℝ)⁻¹*Real.sqrt (u k*u (k/2))+
            F*(u (k/(8*b)))^2+E/((k : ℝ)+1)^p) :
    ∀ p : ℝ, ∃ B : ℝ, 0 < B ∧ ∀ k, ∀ᶠ n in atTop, d n k ≤ B/((k : ℝ)+1)^p := by
  let S := {u : ℕ → ℝ // ∃ f : ℕ → ℕ, StrictMono f ∧
    ∀ k, Tendsto (fun n => d (f n) k) atTop (𝓝 (u k))}
  have hnon (u : S) (k : ℕ) : 0 ≤ u.val k := by
    obtain ⟨f,hf,ht⟩ := u.property
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds (ht k) (fun n => (hd (f n) k).1)
  have hpoly' (u : S) (k : ℕ) : u.val k ≤ A/((k : ℝ)+1) := by
    obtain ⟨f,hf,ht⟩ := u.property
    exact le_of_tendsto_of_tendsto (ht k) tendsto_const_nhds (hf.tendsto_atTop.eventually (hpoly k))
  intro p
  obtain ⟨B,hB,hh⟩ := repartition_family_all_powers (fun u : S => u.val) A C hA hC hnon hpoly'
    (fun a p => by
      obtain ⟨F,E,hF,hE,h⟩ := hrec a p
      exact ⟨F,E,hF,hE,fun u => by obtain ⟨f,hf,ht⟩ := u.property; exact h f u.val hf ht⟩) p
  refine ⟨B+1,by positivity,?_⟩
  intro k
  by_contra h
  have hbad : ∃ᶠ n in atTop, (B+1)/((k : ℝ)+1)^p < d n k := by
    simpa only [Filter.Frequently,not_lt] using h
  obtain ⟨f,hf,hf'⟩ := extraction_of_frequently_atTop hbad
  obtain ⟨g,hg,u,_,ht⟩ := repartition_rank_subsequence (fun n => d (f n)) (fun n j => hd (f n) j)
  let u' : S := ⟨u,f ∘ g,hf.comp hg,ht⟩
  have how : (B+1)/((k : ℝ)+1)^p ≤ u k :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (ht k) (fun n => (hf' (g n)).le)
  have hdif : B/((k : ℝ)+1)^p < (B+1)/((k : ℝ)+1)^p :=
    div_lt_div_of_pos_right (lt_add_one B) (Real.rpow_pos_of_pos (by positivity) _)
  exact (not_lt_of_ge (hh u' k)) (hdif.trans_le how)

end WindowTree
