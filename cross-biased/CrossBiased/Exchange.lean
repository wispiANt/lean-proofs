module

public import CrossBiased.Prices

@[expose] public section

open Finset
noncomputable section
namespace CrossBiased
variable {n t : ℕ} {A B C : Family n} {p q : ℝ} {i j : Fin n} {S : Point n}

def present (i : Fin n) (A : Family n) := A.filter (i ∈ ·)
def moment (p : ℝ) (A : Family n) (S : Point n) :=
  ∑ x ∈ A, ((x ∩ S).card : ℝ) * atom n p x.card

theorem moment_sum (p : ℝ) (A : Family n) (S : Point n) :
    moment p A S = ∑ j ∈ S, mu p (present j A) := by
  simp only [moment,mu,present,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  congr 2
  exact congrArg Finset.card (show x ∩ S = S.filter (· ∈ x) by ext; simp [and_comm])

theorem present_mass (p : ℝ) (A : Family n) (i : Fin n) :
    mu p (present i A) = p*mu p (on i A) := by
  rw [section_mass i (present i A) p]
  have h₁ : off i (present i A) = ∅ := by ext; simp [off,present]
  have h₂ : on i (present i A) = on i A := by ext; simp [present]
  rw [h₁,h₂]
  simp [mu]

theorem posterior_sum (hd : Domain n t p q) (hw : Wins t p q (A,B))
    (hs : S ⊆ active (A,B)) :
    (S.card : ℝ)*(1-q)*mu p A ≤ moment p A S := by
  rw [moment_sum,mul_assoc,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro j hj
  rw [present_mass]
  exact posterior hd hw (hs hj)

theorem exchange_one (hd : Domain n t p q) (hs : Core S A) (hj : j ∈ S)
    (hC : C ⊆ A)
    (hn : ∀ x ∈ C, i ∉ x ∧ (j ∈ x → insert i (x.erase j) ∉ A)) :
    mu p (present i A) + mu p (present j C) ≤ mu p (present j A) := by
  let U := (present i A).image (swapPt i j)
  have hU : U ⊆ present j A := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,hi⟩ := mem_filter.mp hx
    apply mem_filter.mpr
    refine ⟨?_,by simp [hi]⟩
    by_cases h : j ∈ x
    · rwa [swap_fixed (by simp [hi,h])]
    · rw [show swapPt i j x = swapPt j i x by simp only [swapPt,Equiv.swap_comm i j],
        swap_down h hi]
      exact hs _ hx j hj h i hi
  have hdis : Disjoint U (present j C) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨hc,hjx⟩ := mem_filter.mp hx'
    obtain ⟨y,hy,he⟩ := mem_image.mp hx
    have hswap : swapPt i j x = y := by rw [← he,swap_swap]
    rw [swap_down (hn x hc).1 hjx] at hswap
    exact (hn _ hc).2 hjx (hswap.symm ▸ (mem_filter.mp hy).1)
  have hm : mu p U = mu p (present i A) := by
    unfold mu U
    rw [sum_image]
    · simp
    · exact fun _ _ _ _ he => by simpa using congrArg (swapPt i j) he
  rw [← hm,mu,mu,← sum_union hdis]
  refine sum_le_sum_of_subset_of_nonneg (union_subset hU ?_) (fun _ _ _ =>
    (atom_pos hd.2.2.1 hd.2.2.2.1 _ _).le)
  exact fun _ h => mem_filter.mpr ⟨hC (mem_filter.mp h).1,(mem_filter.mp h).2⟩

theorem exchange_total (hd : Domain n t p q) (hw : Wins t p q (A,B))
    (hs : Core S A) (hi : i ∈ active (A,B)) (hC : C ⊆ A)
    (hn : ∀ x ∈ C, i ∉ x ∧ ∀ j ∈ S, j ∈ x → insert i (x.erase j) ∉ A) :
    (S.card : ℝ)*(1-q)*mu p A + moment p C S ≤ moment p A S := by
  have h := fun j hj => exchange_one (i := i) hd hs hj hC
    (fun x hx => ⟨(hn _ hx).1,(hn _ hx).2 j hj⟩)
  have he := sum_le_sum (s := S) h
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← moment_sum,← moment_sum,present_mass] at he
  rw [mul_assoc]
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (posterior hd hw hi)
    (by positivity)) le_rfl) he
end CrossBiased
