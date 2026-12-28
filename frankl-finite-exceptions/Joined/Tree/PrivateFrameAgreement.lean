module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic
public import Joined.Tree.PrivateFrameOrder
public import Joined.Tree.PrivateThresholds

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

private theorem relabel_nested_frame {m : ℕ} (A B : Row m)
    (hAB : A ⊆ B ∨ B ⊆ A) (ρ : Equiv.Perm (Fin m)) (hρ : ρ • A = A) :
    ∃ θ : Equiv.Perm (Fin m), θ • (ρ • B) = B ∧
      (∀ x, (x ∈ ρ • B ↔ x ∈ B) → θ x = x) ∧
      ((ρ • B) \ B).card + (B \ (ρ • B)).card ≤
        2*((B.card-A.card)+(A.card-B.card)) := by
  have hcard := Finset.card_smul_finset ρ B
  obtain ⟨θ,hθ,hfix⟩ := position_set_shuffle (ρ • B) B hcard
  have hn : (A ⊆ ρ • B ∧ A ⊆ B) ∨ (ρ • B ⊆ A ∧ B ⊆ A) := by
    rcases hAB with h | h
    · exact Or.inl ⟨hρ ▸ smul_finset_subset_smul_finset (a := ρ) h,h⟩
    · exact Or.inr ⟨hρ ▸ smul_finset_subset_smul_finset (a := ρ) h,h⟩
  have h₁ := continuation_position_distance A (ρ • B) B hcard hn
  have h₂ := continuation_position_distance A B (ρ • B) hcard.symm
    (hn.elim (fun h => Or.inl ⟨h.2,h.1⟩) (fun h => Or.inr ⟨h.2,h.1⟩))
  rw [hcard] at h₁
  exact ⟨θ,hθ,hfix,by omega⟩

private theorem average_right_translate {G : Type*} [Group G] [Fintype G] (r : G) (f : G → ℝ) :
    (𝔼 p : G, f (p*r)) = 𝔼 p : G, f p :=
  Fintype.expect_equiv (Equiv.mulRight r) _ _ fun _ => rfl

private theorem binary_bridge (f g p : ℝ) (hf : f = 0 ∨ f = 1) (hg : g = 0 ∨ g = 1)
    (hp : p ∈ Set.Icc 0 1) :
    |f-g| ≤ (f*(1-p)+(1-f)*p)+(g*(1-p)+(1-g)*p) := by
  obtain ⟨hp₀,hp₁⟩ := hp
  rcases hf with rfl | rfl <;> rcases hg with rfl | rfl <;> norm_num <;> linarith

/-- Both translated orders have the same aggregate frame. With a
conditional passing probability on that frame, their disagreement
costs at most four times the mean Bernoulli variance. The two orders
may have an arbitrary dependence within the frame. -/
theorem same_frame_binary_disagreement {G C : Type*} [Group G] [Fintype G]
    (r : G) (frame : G → C) (hfibre : ∀ p : G, frame (p*r) = frame p)
    (F : G → ℝ) (hF : ∀ p, F p = 0 ∨ F p = 1)
    (H : C → ℝ) (hH : ∀ p, H (frame p) ∈ Set.Icc 0 1)
    (hmean : (𝔼 p : G, F p*(1-2*H (frame p))) =
        𝔼 p : G, H (frame p)*(1-2*H (frame p))) :
    (𝔼 p : G, |F p-F (p*r)|) ≤ 4*(𝔼 p : G, H (frame p)*(1-H (frame p))) := by
  let B (p : G) := F p*(1-H (frame p))+(1-F p)*H (frame p)
  have hB : (𝔼 p : G, B p) = 2*(𝔼 p : G, H (frame p)*(1-H (frame p))) := by
    have he (p : G) : B p = F p*(1-2*H (frame p))+H (frame p) := by dsimp [B]; ring
    simp_rw [he,expect_add_distrib,hmean]
    rw [← expect_add_distrib,mul_expect]
    exact expect_congr rfl fun p _ => by ring
  have hh (p : G) (_ : p ∈ (univ : Finset G)) : |F p-F (p*r)| ≤ B p+B (p*r) := by
    simpa only [B,hfibre] using binary_bridge (F p) (F (p*r)) (H (frame p)) (hF p) (hF _) (hH p)
  refine (expect_le_expect hh).trans_eq ?_
  rw [expect_add_distrib,average_right_translate,hB]
  ring

set_option maxHeartbeats 650000 in
/-- For reordered private trials beginning at one central union, a
short position shuffle makes their rank frames the same. Probability
of disagreement at a tested threshold is controlled by the two
private-to-frozen errors, the extra shuffle, and the pair gain at
that rank. -/
theorem nested_union_threshold_disagreement {m N : ℕ} (A B : Row m) (C D : Row N)
    (hAB : A ⊆ B ∨ B ⊆ A) (hCD : C ⊆ D ∨ D ⊆ C)
    (G F : Equiv.Perm (Fin m) × Equiv.Perm (Fin N) → ℝ)
    (hF : ∀ p, F p = 0 ∨ F p = 1) (H : Row m → Row N → ℝ)
    (hH : ∀ p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N), H (p.1 • B) (p.2 • D) ∈ Set.Icc 0 1)
    (hmean : (𝔼 p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N), F p*(1-2*H (p.1 • B) (p.2 • D))) =
        𝔼 p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N), H (p.1 • B) (p.2 • D)*(1-2*H (p.1 • B) (p.2 • D)))
    (ε E : ℝ) (hε : (𝔼 p, |G p-F p|) ≤ ε)
    (hE : ∀ (ρ : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin N)),
      ∀ (θ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin N)),
        (∀ x, (x ∈ ρ • B ↔ x ∈ B) → θ x = x) →
        (∀ x, (x ∈ σ • D ↔ x ∈ D) → τ x = x) →
        ((ρ • B) \ B).card+(B \ (ρ • B)).card ≤ 2*((B.card-A.card)+(A.card-B.card)) →
        ((σ • D) \ D).card+(D \ (σ • D)).card ≤ 2*((D.card-C.card)+(C.card-D.card)) →
        (𝔼 p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N), |F p-F (p*(θ,τ))|) ≤ E)
    (ρ : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin N)) (hρ : ρ • A = A) (hσ : σ • C = C) :
    (𝔼 p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N), |G p-G (p*(ρ,σ))|) ≤
      2*ε+E+4*(𝔼 p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N),
        H (p.1 • B) (p.2 • D)*(1-H (p.1 • B) (p.2 • D))) := by
  have hρ' : ρ⁻¹ • A = A := (congrArg (fun X : Row m => ρ⁻¹ • X) hρ.symm).trans (inv_smul_smul ..)
  have hσ' : σ⁻¹ • C = C := (congrArg (fun X : Row N => σ⁻¹ • X) hσ.symm).trans (inv_smul_smul ..)
  obtain ⟨θ,hθ,hfix,hsize⟩ := relabel_nested_frame A B hAB ρ⁻¹ hρ'
  obtain ⟨τ,hτ,hfix',hsize'⟩ := relabel_nested_frame C D hCD σ⁻¹ hσ'
  let r := (ρ,σ)
  let c := (θ⁻¹,τ⁻¹)
  let frame (p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) := (p.1 • B,p.2 • D)
  have hθ' : θ⁻¹ • B = ρ⁻¹ • B := (congrArg (fun X : Row m => θ⁻¹ • X) hθ.symm).trans (inv_smul_smul ..)
  have hτ' : τ⁻¹ • D = σ⁻¹ • D := (congrArg (fun X : Row N => τ⁻¹ • X) hτ.symm).trans (inv_smul_smul ..)
  have hfibre (p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) : frame (p*(r*c)) = frame p := by
    change ((p.1*(ρ*θ⁻¹)) • B,(p.2*(σ*τ⁻¹)) • D) = _
    simp only [mul_smul,hθ',hτ',smul_inv_smul,frame]
  have hs := same_frame_binary_disagreement (r*c) frame hfibre F hF
    (fun X => H X.1 X.2) hH hmean
  have hiθ (x : Fin m) (hx : x ∈ ρ⁻¹ • B ↔ x ∈ B) : θ⁻¹ x = x := by
    apply θ.injective
    change θ (θ.symm x) = θ x
    rw [Equiv.apply_symm_apply,hfix x hx]
  have hiτ (x : Fin N) (hx : x ∈ σ⁻¹ • D ↔ x ∈ D) : τ⁻¹ x = x := by
    apply τ.injective
    change τ (τ.symm x) = τ x
    rw [Equiv.apply_symm_apply,hfix' x hx]
  have hd : (𝔼 p, |F p-F (p*c)|) ≤ E := hE ρ⁻¹ σ⁻¹ θ⁻¹ τ⁻¹ hiθ hiτ hsize hsize'
  have hchange : (𝔼 p, |F (p*(r*c))-F (p*r)|) ≤ E := by
    simp only [← mul_assoc]
    rw [average_right_translate r (fun p => |F (p*c)-F p|)]
    simpa only [abs_sub_comm] using hd
  have ht (p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) :
      |G p-G (p*r)| ≤ |G p-F p|+|F p-F (p*(r*c))|+|F (p*(r*c))-F (p*r)|+|F (p*r)-G (p*r)| := by
    have tri (a b c : ℝ) : |a-c| ≤ |a-b|+|b-c| := by
      simpa only [show a-b+(b-c)=a-c by ring] using abs_add_le (a-b) (b-c)
    have h₁ := tri (G p) (F p) (G (p*r))
    have h₂ := tri (F p) (F (p*(r*c))) (G (p*r))
    have h₃ := tri (F (p*(r*c))) (F (p*r)) (G (p*r))
    linarith only [h₁,h₂,h₃]
  refine (expect_le_expect fun p _ => ht p).trans ?_
  simp only [expect_add_distrib,average_right_translate r (fun p => |F p-G p|)]
  have hz : (𝔼 p, |F p-G p|) ≤ ε := by simpa only [abs_sub_comm] using hε
  linarith only [hs,hchange,hε,hz]

end WindowTree
