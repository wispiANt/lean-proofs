module
public import Critical.Support
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree Critical.Cert CrossMany
namespace Critical.Face
variable {s r t k d : ℕ} {e : Fin s ↪ Fin r} {p : Fin r → ℝ} {a : ℕ → Fin r → ℝ}
    {P : Data r} {X : ℕ → Data r}

open ProbabilityTheory

structure Approach (t : ℕ) (p : Fin r → ℝ) (a : ℕ → Fin r → ℝ) (X : ℕ → Data r) : Prop where
  valid : ∀ n, Parameters (a n)
  lim : Tendsto a atTop (𝓝 p)
  adm : ∀ n, Admissible (a n) t (X n)
  opt : ∀ n, root (X n) = M (a n) t

theorem Approach.subseq (h : Approach t p a X) {f : ℕ → ℕ} (m : StrictMono f) :
    Approach t p (a ∘ f) (X ∘ f) :=
  ⟨fun _ => h.valid _,h.lim.comp m.tendsto_atTop,fun _ => h.adm _,fun _ => h.opt _⟩

theorem sigma_lim (l : Tendsto a atTop (𝓝 p)) (i) :
    Tendsto (fun n => σ (a n i)) atTop (𝓝 (σ (p i))) :=
  ((tendsto_pi_nhds.mp l i).mul (tendsto_const_nhds.sub (tendsto_pi_nhds.mp l i))).sqrt

theorem cell_lim (z : Tendsto X atTop (𝓝 P)) (i) (A : PointSet k) :
    Tendsto (fun n => X n k i A) atTop (𝓝 (P k i A)) :=
  tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp z k) i) A

theorem face_cone (h : Support e p) (u : Approach t p a X) (z : Tendsto X atTop (𝓝 P))
    (A : Fin s → PointSet k) (b : k - (univ.biUnion A).card < t)
    (w : k+r ≤ (∑ i, (A i).card)+t) : Cone (p ∘ e) (fun i => P k (e i) (A i)) := by
  let B := added e A (fun _ => ∅)
  have sub : univ.biUnion A ⊆ univ.biUnion B := by
    intro x hx
    obtain ⟨i,_,g⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨e i,mem_univ _,by simpa [B]⟩
  have a' : k+r ≤ (∑ i, (B i).card)+t := by
    rw [split_sum e]
    simp only [B,added_on]
    omega
  have b' : k - (univ.biUnion B).card < t := by have := card_le_card sub; omega
  intro c g
  have ll : Tendsto Φ atBot (𝓝 0) := tendsto_cdf_atBot _
  obtain ⟨y,hy⟩ := (ll.eventually (gt_mem_nhds (by positivity : (0:ℝ) < (1/2:ℝ)^r))).exists
  let v := fun n => added e c (fun i => σ (a n i)*y)
  have o (i) : ∀ᶠ n in atTop, normalMass (a n i) (v n i) < X n k i (B i) := by
    by_cases q : i ∈ univ.map e
    · obtain ⟨j,_,rfl⟩ := mem_map.mp q
      simp only [B,v,added_on]
      have f : Tendsto (fun n => normalMass (a n (e j)) (c j)) atTop
          (𝓝 (normalMass (p (e j)) (c j))) :=
        (Phi_cont.tendsto _).comp (tendsto_const_nhds.div (sigma_lim u.lim _) (sigma_pos (h.rows.valid j)).ne')
      exact f.eventually_lt (cell_lim z _ _) (g j)
    have d : i ∈ outside e := mem_compl.mpr q
    refine Eventually.of_forall fun n => ?_
    unfold B v normalMass
    rw [added_off _ _ d,added_off _ _ d,mul_div_cancel_left₀ _ (sigma_pos ((u.valid n).valid i)).ne']
    exact lt_of_lt_of_le hy (empty_lower (u.valid n) (u.adm n) (u.opt n) _ _)
  have m : Tendsto (fun n => ∑ i ∈ outside e, σ (a n i)*y) atTop (𝓝 0) := by
    have q (i) (hi : i ∈ outside e) : Tendsto (fun n => σ (a n i)*y) atTop (𝓝 0) := by
      have f := (sigma_lim u.lim i).mul_const y
      rw [h.off _ hi,show σ 1 = 0 by simp [σ],zero_mul] at f
      exact f
    simpa only [sum_const_zero] using tendsto_finsetSum _ q
  have j := tendsto_const_nhds (x := ∑ i, c i) |>.add m
  rw [add_zero] at j
  apply le_of_tendsto j
  filter_upwards [eventually_all.mpr o] with n hn
  have f := (u.adm n).spareTest k B b' a' (v n) hn
  rw [split_sum e] at f
  simp only [v,added_on] at f
  exact f.trans' (le_of_eq (congrArg _ (sum_congr rfl fun i hi => (added_off c (fun j => σ (a n j)*y) hi).symm)))
end Critical.Face
