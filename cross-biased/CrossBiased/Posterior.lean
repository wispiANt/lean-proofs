module

public import CrossBiased.Star

@[expose] public section

open Finset
namespace CrossBiased
variable {n t : ℕ} {p q : ℝ} {A B : Family n} {i : Fin n}

theorem Domain.symm (hd : Domain n t p q) : Domain n t q p := by
  obtain ⟨a,b,c,d,e,f⟩ := hd
  exact ⟨a,b,e,f,c,d⟩

def Ignores (A : Family n) (i : Fin n) := ∀ x, x ∈ A ↔ insert i x ∈ A

theorem partner_ignores (hd : Domain n t p q) (hw : Wins t p q (A,B))
    (ha : Ignores A i) : Ignores B i := by
  intro y
  refine ⟨fun hy => wins_increasing hd.symm (wins_symm hw) _ hy _ (subset_insert _ _),?_⟩
  intro hy
  apply maximal_left hd.symm (wins_symm hw)
  intro x hx
  have hx' : x.erase i ∈ A := by
    by_cases he : i ∈ x
    · rwa [ha,insert_erase he]
    · rwa [erase_eq_of_notMem he]
  have h := hw.1 _ hx' _ hy
  rw [inter_insert_of_notMem (notMem_erase _ _),inter_comm] at h
  exact h.trans (card_le_card (inter_subset_inter Subset.rfl (erase_subset _ _)))

def off (i : Fin n) (A : Family n) : Family n := univ.filter fun x => x.erase i ∈ A

theorem pair_sections (h : Cross t (A,B)) (i : Fin n) : Cross t (on i A,off i B) := by
  intro x hx y hy
  have hy' : y.erase i ∈ B := (mem_filter.mp hy).2
  have h' := h _ (mem_on.mp hx) _ hy'
  rw [insert_inter_of_notMem (notMem_erase _ _)] at h'
  exact h'.trans (card_le_card (inter_subset_inter Subset.rfl (erase_subset _ _)))

theorem section_mass (i : Fin n) (A : Family n) (p : ℝ) :
    mu p A = (1-p)*mu p (off i A) + p*mu p (on i A) := by
  let s := (univ : Point n).erase i
  have hi : i ∉ s := notMem_erase _ _
  have all (C : Family n) :
      mu p C = (1-p)*mass p s C + p*mass p s (on i C) := by
    rw [← mass_step hi,show insert i s = univ from insert_erase (mem_univ _),mass_univ]
  have e₁ : mass p s (off i A) = mass p s A := by
    apply sum_congr rfl
    intro x hx
    have hn : i ∉ x := fun h => hi (mem_powerset.mp hx h)
    simp [off,erase_eq_of_notMem hn]
  have e₂ : on i (off i A) = off i A := by ext; simp [off]
  have e₃ : on i (on i A) = on i A := by ext; simp
  rw [all A,all (off i A),all (on i A),e₂,e₃,e₁]
  ring

theorem section_strict (hd : Domain n t p q) (hw : Wins t p q (A,B))
    (hi : i ∈ active (A,B)) : mu p (off i A) < mu p (on i A) := by
  have inc := wins_increasing hd hw
  have sub : off i A ⊆ on i A := by
    intro x hx
    exact mem_on.mpr (inc _ (mem_filter.mp hx).2 _
      ((erase_subset _ _).trans (subset_insert _ _)))
  have hn : ¬ Ignores A i := by
    intro e
    obtain ⟨x,hx⟩ := (mem_filter.mp hi).2
    exact hx ⟨e _,partner_ignores hd hw e _⟩
  unfold Ignores at hn
  push Not at hn
  obtain ⟨x,hx⟩ := hn
  rcases hx with ⟨hx,h⟩|⟨hx,hy⟩
  · exact (h (inc _ hx _ (subset_insert _ _))).elim
  have hn' : x ∉ off i A := fun h => hx (inc _ (mem_filter.mp h).2 _ (erase_subset _ _))
  have hp := hd.2.2.1
  have hp' := hd.2.2.2.1
  unfold mu
  apply lt_of_lt_of_le _ (sum_le_sum_of_subset_of_nonneg
    (insert_subset (mem_on.mpr hy) sub) (fun _ _ _ => (atom_pos hp hp' _ _).le))
  rw [sum_insert hn']
  exact lt_add_of_pos_left _ (atom_pos hp hp' _ _)

theorem posterior_algebra {x y a b c d : ℝ} (hb : Bias p q) (ha : 0 ≤ a) (hab : a < b)
    (hy : 0 < y) (hx : x = (1-p)*a+p*b) (he : y = (1-q)*c+q*d)
    (h₁ : b*c ≤ x*y) (h₂ : a*d ≤ x*y) : (1-q)*x ≤ p*b := by
  have h₃ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hb.Q.le ha)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hb.hq.le (ha.trans hab.le))
  apply le_of_sub_nonneg
  apply nonneg_of_mul_nonneg_left _ (mul_pos hy (sub_pos.mpr hab))
  rw [hx,he] at h₃ h₄ ⊢
  linarith only [h₃,h₄]

/-- The posterior mass at an active label, stated without division. -/
theorem posterior (hd : Domain n t p q) (hw : Wins t p q (A,B))
    (hi : i ∈ active (A,B)) : (1-q)*mu p A ≤ p*mu p (on i A) := by
  have h₁ := hw.2.2 (show score p q (on i A,off i B) ∈ products n t p q from
    ⟨_,pair_sections hw.1 i,rfl⟩)
  have h₂ := hw.2.2 (show score p q (off i A,on i B) ∈ products n t p q from
    ⟨_,(pair_sections hw.1.symm i).symm,rfl⟩)
  have hab := section_strict hd hw hi
  have hpos := wins_pos hd hw
  obtain ⟨_,_,hp,hp',hq,hq'⟩ := hd
  have hy : 0 < mu q B := pos_of_mul_pos_right hpos (mu_nonneg hp hp' A)
  exact posterior_algebra ⟨hp,hq,hp',hq'⟩ (mu_nonneg hp hp' _) hab hy
    (section_mass i A p) (section_mass i B q) h₁ h₂

theorem posterior_both (hd : Domain n t p q) (hw : Wins t p q (A,B))
    (hi : i ∈ active (A,B)) :
    (1-q)*mu p A ≤ p*mu p (on i A) ∧ (1-p)*mu q B ≤ q*mu q (on i B) := by
  refine ⟨posterior hd hw hi,posterior hd.symm (wins_symm hw) ?_⟩
  obtain ⟨x,hx⟩ := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,x,fun h => hx h.symm⟩
end CrossBiased
