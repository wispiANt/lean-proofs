module

public import Threewise.Resample

public section
namespace Threewise
open scoped BigOperators

variable {n : ℕ}

private theorem pattern_mean {A : Family n} {β : ℝ} (I : Finset (Fin n))
    (hA : Up A) (hb : ∀ i, bias A i ≤ β) (hi : I.card * β ≤ 1/100) :
    (𝔼 s, err (mu A) I s) ≤ 1/100 := by
  refine (expect_err_le hA I).trans ?_
  calc
    _ ≤ ∑ _i ∈ I, β := Finset.sum_le_sum fun i _ => hb i
    _ ≤ _ := by simpa using hi

private theorem pattern_pair (f g : Cube n → ℝ) {a b : ℝ}
    (hf : (𝔼 s, f s) ≤ a) (hg : (𝔼 s, g s) ≤ b)
    (hf' : ∀ s, 0 ≤ f s) (hg' : ∀ s, 0 ≤ g s) :
    ∃ s, f s ≤ a+b ∧ g (1-s) ≤ a+b := by
  have hi : Function.Involutive (fun x : Cube n => 1 - x) := fun x => sub_sub_cancel _ _
  have he : (𝔼 s, g (1-s)) = 𝔼 s, g s :=
    Fintype.expect_equiv (hi.toPerm _) _ _ fun _ => rfl
  have h : (𝔼 s, (f s + g (1-s))) ≤ a+b := by
    rw [Finset.expect_add_distrib, he]
    exact add_le_add hf hg
  obtain ⟨s, _, hs⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty h
  exact ⟨s, (le_add_of_nonneg_right (hg' _)).trans hs, (le_add_of_nonneg_left (hf' _)).trans hs⟩

private theorem pattern_density {A D : Family n} (ha : 0 < dens A)
    (he : (𝔼 x, |ind D x / dens A - mu A x|) ≤ 1/2) :
    dens A/2 ≤ dens D := by
  have h : (𝔼 x, (mu A x - ind D x / dens A)) ≤ 1/2 := by
    refine le_trans ?_ he
    apply Finset.expect_le_expect
    intro x _

    rw [abs_sub_comm]; exact le_abs_self _
  unfold mu at h
  rw [Finset.expect_sub_distrib, ← Finset.expect_div, ← Finset.expect_div] at h
  change dens A / dens A - dens D / dens A ≤ 1/2 at h
  rw [div_self ha.ne'] at h
  have hl : 1/2 ≤ dens D / dens A := by linarith
  linarith [(le_div_iff₀ ha).mp hl]

private theorem pattern_ind (A : Family n) (I : Finset (Fin n)) (s x : Cube n) :
    ind (sect A I s) x = ind A (fixBits I s x) := by simp [ind, sect]

theorem first_pattern {A : Family n} {β : ℝ} (I : Finset (Fin n)) (hA : Up A)
    (hb : ∀ i, bias A i ≤ β) (ha : 0 < dens A) (hi : I.card * β ≤ 1/100) :
    ∃ s, dens A/2 ≤ dens (sect A I s) ∧ err (mu A) I (1-s) ≤ 1/50 := by
  have h := pattern_mean I hA hb hi
  have hn (s : Cube n) : 0 ≤ err (mu A) I s :=
    Finset.expect_nonneg fun _ _ => abs_nonneg _
  obtain ⟨s, hs, hc⟩ := pattern_pair _ _ h h hn hn
  refine ⟨s, pattern_density ha ?_, by linarith⟩
  simp_rw [pattern_ind]
  change err (mu A) I s ≤ 1/2
  linarith

theorem second_pattern {A B : Family n} {β γ : ℝ} (I J : Finset (Fin n)) (s : Cube n)
    (hA : Up A) (hb : ∀ i, bias A i ≤ β) (ha : 0 < dens A)
    (hs : err (mu A) I (1-s) ≤ 1/50) (hB : Up B) (hg : ∀ i, bias B i ≤ γ)
    (hj : J.card * β ≤ 1/100) (hk : J.card * γ ≤ 1/100) :
    ∃ t, err (mu B) J t ≤ 1/10 ∧ dens A/2 ≤ dens (sect (sect A I (1-s)) J (1-t)) := by
  let q := fun x => mu A (fixBits I (1-s) x)
  let g := fun t => 𝔼 x, |q (fixBits J t x) - mu A x|
  have hg' : (𝔼 t, g t) ≤ 1/50 + 1/100 := by
    calc
      _ ≤ (𝔼 t, 𝔼 x, |q (fixBits J t x) - mu A (fixBits J t x)|) +
          (𝔼 t, err (mu A) J t) := by
        rw [← Finset.expect_add_distrib]
        apply Finset.expect_le_expect
        intro t _
        unfold err
        rw [← Finset.expect_add_distrib]
        exact Finset.expect_le_expect fun x _ => abs_sub_le _ _ _
      _ ≤ _ := by
        rw [expect_fixBits J (fun x => |q x - mu A x|)]
        exact add_le_add hs (pattern_mean J hA hb hj)
  obtain ⟨t, ht, hc⟩ := pattern_pair _ g (pattern_mean J hB hg hk) hg'
    (fun _ => Finset.expect_nonneg fun _ _ => abs_nonneg _)
    (fun _ => Finset.expect_nonneg fun _ _ => abs_nonneg _)
  refine ⟨t, by linarith, pattern_density ha ?_⟩
  simp_rw [pattern_ind]
  change g (1-t) ≤ 1/2
  linarith

end Threewise
