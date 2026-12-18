module

public import EF.Sections

@[expose] public section

open Finset
namespace EF
variable {r n t : ℕ}

def Upper (r n t : ℕ) : Prop :=
  ∀ F : Fin r → Family n, UnionBound (n-t) F → (∏ i, (F i).card) ≤ M r n t

theorem CoverGoal.upper (hr : 0 < r) (hc : CoverGoal r n t) : Upper r n t := by
  intro F h
  by_cases hbig : M r n t ≤ (∏ i, (F i).card)
  · let G := fun i => down (F i)
    have hge : M r n t ≤ ∏ i, (G i).card := hbig.trans
      (prod_le_prod fun i _ => card_le_card (down_contains _))
    have hn (i) : (G i).Nonempty := card_pos.mp (Nat.pos_of_ne_zero
      (prod_ne_zero_iff.mp ((M_pos _ _ _).trans_le hge).ne' i (mem_univ _)))
    obtain ⟨l,hl,C,hC,a,ha,hsub⟩ := hc G h.downward hn (fun _ => down_closed _) hge
    have sub (i) : dual (dual (F i)) ⊆ ball C (a i) := by
      rw [dual_dual]
      exact (down_contains _).trans (hsub i)
    simpa using (covered hr hl hC a ha sub).1
  exact (lt_of_not_ge hbig).le

def slice (G : Fin r → Family (n+1)) (j i : Fin r) :=
  if i = j then present (G i) else absent (G i)

variable {G : Fin r → Family (n+1)}

theorem slice_bound (ht : t ≤ n) (ih : Upper r n t) (hu : UnionBound (n+1-t) G)
    (hbig : M r (n+1) t ≤ ∏ i, (G i).card) (j : Fin r) :
    (∏ i, 2 * (slice G j i).card) ≤ ∏ i, (G i).card := by
  rw [show n+1-t = n-t+1 by omega] at hu
  have h := ih (slice G j) (hu.sections j)
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  exact (Nat.mul_le_mul_left _ h).trans ((M_lift r ht).trans hbig)

/-- If any last-coordinate frequency reaches one half, they all do. -/
theorem all_free (ht : t ≤ n) (ih : Upper r n t) (hu : UnionBound (n+1-t) G)
    (hd : ∀ i, Downward (G i)) (hbig : M r (n+1) t ≤ ∏ i, (G i).card)
    (j : Fin r) (hj : (absent (G j)).card ≤ (present (G j)).card) :
    ∀ i, present (G i) = absent (G i) := by
  have hle (i) (_ : i ∈ univ) : (G i).card ≤ 2 * (slice G j i).card := by
    rw [section_card,slice]
    split
    · subst i; omega
    have := card_le_card (hd i).nested
    omega
  have hp (i) (hi : i ∈ univ) : 0 < (G i).card := Nat.pos_of_ne_zero
    (prod_ne_zero_iff.mp ((M_pos _ _ _).trans_le hbig).ne' i hi)
  intro i
  apply eq_of_subset_of_card_le (hd i).nested
  by_cases he : i = j
  · subst i;exact hj
  by_contra! hlt
  apply (slice_bound ht ih hu hbig j).not_gt
  apply prod_lt_prod₀ hp hle
  refine ⟨i,mem_univ _,?_⟩
  rw [section_card,slice,if_neg he]
  omega

def HasCover (t : ℕ) (G : Fin r → Family n) : Prop :=
  ∃ l ≤ n-t, ∃ C : PointSet n, C.card = n-l ∧ ∃ a : Fin r → ℕ,
    (∑ i, a i) = n-t-l ∧ ∀ i, G i ⊆ ball C (a i)

theorem free_induction (hr : 0 < r) (ht : t ≤ n) (ih : CoverGoal r n t)
    (hu : UnionBound (n+1-t) G) (hn : ∀ i, (G i).Nonempty) (hd : ∀ i, Downward (G i))
    (hbig : M r (n+1) t ≤ ∏ i, (G i).card)
    (j : Fin r) (hj : (absent (G j)).card ≤ (present (G j)).card) :
    HasCover t G := by
  have he := all_free ht (ih.upper hr) hu hd hbig j hj
  have hs : UnionBound (n-t) (fun i => absent (G i)) := by
    rw [show n+1-t = n-t+1 by omega] at hu
    simpa [he] using hu.sections j
  have ne (i) : (absent (G i)).Nonempty := by
    have := card_pos.mpr (hn i)
    rw [section_card,he] at this
    exact card_pos.mp (by omega)
  have hg : M r n t ≤ ∏ i, (absent (G i)).card := by
    have h := (M_lift r ht).trans hbig
    have eq (i) : (G i).card = 2 * (absent (G i)).card := by rw [section_card,he]; omega
    simp_rw [eq] at h
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at h
    exact le_of_mul_le_mul_left h (Nat.pow_pos (by decide))
  obtain ⟨l,hl,C,hC,a,ha,hsub⟩ := ih _ hs ne (fun i => (hd i).absent) hg
  exact ⟨l+1,by omega,liftSet C,by rw [liftSet,card_map];omega,a,by omega,
    fun i => lift_cover C _ (he i) (hsub i)⟩
end EF
