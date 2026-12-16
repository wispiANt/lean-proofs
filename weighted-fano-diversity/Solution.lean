module

public import Weighted.Approximation
public import Weighted.TwoCover

@[expose] public section

open Finset
namespace Weighted
variable {n k : ℕ} {C : ℝ} {F H : Family n}

lemma Plane.rank_three_layers (p : Plane H) : lineLayer 3 H = H ∧ quads 3 H = ∅ := by
  constructor
  · ext T
    rw [lineLayer,mem_layer]
    constructor
    · rintro ⟨s,t⟩
      have e := eq_of_subset_of_card_le (inter_subset_left : T ∩ supp H ⊆ T)
        (by rw [s,p.size _ t])
      rwa [e] at t
    intro t
    exact ⟨p.size _ t,by rw [inter_eq_left.mpr (in_supp t)]; exact t⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro T t
  obtain ⟨s,q⟩ := mem_layer.mp t
  have := (p.qlayer _ q).2
  have := card_le_card (inter_subset_left : T ∩ supp H ⊆ T)
  omega

lemma rank_three_form : FanoForm C 3 F ↔ Plane F := by
  constructor
  · rintro ⟨H,G,p,⟨sub,_⟩,rfl⟩
    obtain ⟨l,q⟩ := p.rank_three_layers
    rw [q] at sub
    rw [l,subset_empty.mp sub,union_empty]
    exact p
  intro p
  obtain ⟨l,q⟩ := p.rank_three_layers
  exact ⟨F,∅,p,⟨empty_subset _,fun _ => q.symm,fun _ => rfl,
    fun _ => ⟨0,by simp [deg]⟩⟩,by rw [l,union_empty]⟩

lemma room_three (lo : 3/2 ≤ C) (hn : (10:ℝ)^18 * 3 ≤ (7-3*C)*n) : 7 ≤ n := by
  exact_mod_cast (show (7:ℝ) ≤ n by nlinarith [Nat.cast_nonneg (α := ℝ) n])

@[simp] lemma target_three : target n 3 C = 7-3*C := by simp [target,A,D]

/-- Upper bound and rigidity for arbitrary intersecting uniform families. -/
theorem weighted_equality (hk : 3 ≤ k) (lo : 3/2 ≤ C) (hi : C < 7/3)
    (hn : (10:ℝ)^18 * k ≤ (7-3*C)*n)
    (size : ∀ X ∈ F, #X = k) (meet : Cross F F) :
    score C F ≤ target n k C ∧ (score C F = target n k C ↔ Extremal C k F) := by
  rcases hk.eq_or_lt with rfl|big
  · norm_num at hn
    have n7 := room_three lo (n := n) (by norm_num; exact hn)
    simpa only [target_three,Extremal,rank_three_form,true_and] using rank_three n7 lo hi size meet
  have p : Scale n k C := ⟨big,lo,hi,hn⟩
  obtain ⟨H,app⟩ := approximation p size meet
  have fwd := reduction p app size meet
  have rev := fun m : FanoForm C k F => (construction p m).2.2
  refine ⟨le_of_not_gt (fun g => g.ne (rev (fwd g.le)).symm),fun e => Or.inl (fwd e.ge),?_⟩
  rintro (f|⟨e,_⟩)
  · exact rev f
  omega

/-- The greatest weighted diversity is
`(7 - 3C) choose(n-7,k-3) + max(0,28 - 16C) choose(n-7,k-4)`,
where the last binomial is zero for k = 3. -/
theorem weighted_maximum (hk : 3 ≤ k) (lo : 3/2 ≤ C) (hi : C < 7/3)
    (hn : (10:ℝ)^18 * k ≤ (7-3*C)*n) :
    IsGreatest {d : ℝ | ∃ F : Family n, (∀ X ∈ F, #X = k) ∧ Cross F F ∧ score C F = d}
      (target n k C) := by
  constructor
  · rcases hk.eq_or_lt with rfl|big
    · obtain ⟨H,p⟩ := exists_plane (room_three lo (n := n) (by norm_num at hn ⊢; exact hn))
      exact ⟨H,p.size,p.meet,(weighted_equality le_rfl lo hi hn p.size p.meet).2.mpr
        (Or.inl (rank_three_form.mpr p))⟩
    exact attain ⟨big,lo,hi,hn⟩
  rintro d ⟨F,size,meet,rfl⟩
  exact (weighted_equality hk lo hi hn size meet).1

end Weighted
