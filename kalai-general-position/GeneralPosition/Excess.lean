module

public import GeneralPosition.Quotient

@[expose] public section

open Set Module
namespace Cascade.Failure
variable {d r k : ℕ} (f : Failure d r k)

theorem distinct {i j : Fin r} (h : i ≠ j) : f.A i ≠ f.A j := by
  obtain ⟨a,ha⟩ := convexHull_nonempty_iff.mp (show (convexHull ℝ (f.A i)).Nonempty from
    ⟨f.x,(f.pack.supp i).mem⟩)
  exact fun he => (disjoint_left.mp (f.pack.disj h)) ha (he ▸ ha)

theorem pair {i j : Fin r} (h : i ≠ j) :
    rowRank (f.A i) + rowRank (f.A j) ≤ transverse f.X f.x :=
  (f.pack.supp i).pair_rank (f.pack.supp j) f.gp (f.pack.sub i) (f.pack.sub j)
    (f.distinct h)

noncomputable def stack := LinearMap.pi (fun i => (f.W i).mkQ)

theorem stack_rank : finrank ℝ f.stack.range = transverse f.X f.x := by
  have h := f.stack.finrank_range_add_finrank_ker
  have hk : f.stack.ker = f.H := by
    simp only [stack,W,H,LinearMap.ker_pi,Submodule.ker_mkQ,f.pack.directions f.maximal]
  rw [hk, show finrank ℝ (Point d) = d by simp [Point]] at h
  exact Nat.eq_sub_of_add_eq h

theorem row_positive : ∃ i, 0 < rowRank (f.A i) := by
  by_contra! h
  have he := f.pack.rank_sum f.maximal
  have hp := f.positive_transverse
  have hz (i) := Nat.eq_zero_of_le_zero (h i)
  simp [hz] at he
  omega

theorem unused_nonempty : f.U.Nonempty := by
  apply (ncard_pos f.finite).mp
  rw [f.count]
  omega

/-- Even a single offer in a positive-rank block must be outside the
stack image. -/
theorem offer_outside (i : Fin r) (hi : 0 < rowRank (f.A i)) (u : Point d) (hu : u ∈ f.U) :
    (fun j => (f.W j).mkQ (if j = i then u - f.x else 0)) ∉ f.stack.range := by
  classical
  rintro ⟨z,hz⟩
  let J : Fin r → Set (Point d) := fun j => if j = i then {u} else ∅
  have hj (j) : J j ⊆ f.U := by
    unfold J
    split <;> simp [hu]
  have hd : Pairwise (Function.onFun Disjoint J) := by
    intro j l hjl
    change Disjoint (J j) (J l)
    by_cases h : j = i
    · subst j; simp [J, Ne.symm hjl]
    simp [J,h]
  let _ : ∀ j, Fintype ↥(J j) := fun j => (f.finite.subset (hj j)).fintype
  have he (j) : ∑ a : ↥(J j), (1:ℝ) • (a.val - f.x) =
      if j = i then u - f.x else 0 := by
    simp only [one_smul]
    by_cases h : j = i
    · have hn : ∀ a : ↥(J j), a.val = u := by intro a; simpa [J,h] using a.property
      simp only [hn,Finset.sum_const,Finset.card_univ, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq,J,h,ite_true,ncard_singleton,one_smul]
    · have hn : IsEmpty ↥(J j) := ⟨fun a => by simpa [J,h] using a.property⟩
      simp [h]
  have hmem : z ∈ f.H := by
    apply f.no_transverse J hj hd (fun _ _ => 1) (fun _ _ => zero_le_one)
    intro j
    rw [he]
    apply (Submodule.Quotient.mk_eq_zero (f.W j)).mp
    rw [← Submodule.mkQ_apply, map_sub, sub_eq_zero]
    exact congrFun hz j
  have h0 := (Submodule.Quotient.mk_eq_zero (f.W i)).mpr (f.H_le i hmem)
  have hi' := f.label_independent i {u} (singleton_subset_iff.mpr hu) (by simpa)
  apply hi'.ne_zero ⟨u,rfl⟩
  have hzi : (f.W i).mkQ z = (f.W i).mkQ (u-f.x) := by
    simpa [stack] using congrFun hz i
  exact hzi.symm.trans h0

theorem excess : transverse f.X f.x < ∑ i, rowRank (f.A i) := by
  obtain ⟨i,hi⟩ := f.row_positive
  obtain ⟨u,hu⟩ := f.unused_nonempty
  refine (f.pack.rank_sum f.maximal).lt_of_ne fun he => ?_
  have ht : f.stack.range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [f.stack_rank,he,finrank_pi_fintype]
    exact Finset.sum_congr rfl fun i _ => (f.pack.supp i).rank.symm
  exact f.offer_outside i hi u hu (by rw [ht]; exact Submodule.mem_top)

include f in
theorem at_least_three : 3 ≤ r := by
  have hr := f.hr
  by_contra! h
  have he : r = 2 := by omega
  subst r
  have hs := f.excess
  rw [Fin.sum_univ_two] at hs
  exact hs.not_ge (f.pair (show (0:Fin 2) ≠ 1 by decide))

theorem rank_lt (i : Fin r) : rowRank (f.A i) < transverse f.X f.x := by
  by_contra! hn
  have hz (j) (h : j ≠ i) : rowRank (f.A j) = 0 := by
    have hp := f.pair h
    omega
  have he := f.excess
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ => hz j)] at he
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr f.hr
  obtain ⟨j,hj⟩ := exists_ne i
  have h := f.pair hj
  omega

theorem transverse_ge_two : 2 ≤ transverse f.X f.x := by
  obtain ⟨i,hi⟩ := f.row_positive
  have h := f.rank_lt i
  omega

end Cascade.Failure
