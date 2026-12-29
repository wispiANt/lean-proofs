module
public import Critical.Lift

@[expose] public section
noncomputable section
open EF Finset CrossMany
namespace Critical
variable {r k l t : ℕ} {p : Fin r → ℝ} {C : Table r k}

def ignoreTail (l : ℕ) (C : Table r k) : Table r (k+l) :=
  fun i X => C i (front l X)

theorem ignore_feasible (h : Feasible t C) (l : ℕ) : Feasible t (ignoreTail l C) := by
  intro X hx
  apply h (fun i => front l (X i))
  have e := glue_biUnion (fun i => front l (X i)) (fun i => back k (X i))
  simp only [glue_split] at e
  rw [e,glue_card] at hx
  have := card_finset_fin_le (univ.biUnion fun i => back k (X i))
  omega

theorem row_sum (p : ℝ) (D : PointSet k → Entry) :
    row p D = ∑ A, atomMass (1-p) A * probability p (D A) := by
  simp [row,atomMass]

theorem ignore_value (p : Fin r → ℝ) (l : ℕ) (C : Table r k) :
    value p (ignoreTail l C) = value p C := by
  apply prod_congr rfl
  intro i _
  rw [row_sum,row_sum,sum_split (k := k) (l := l)]
  simp only [ignoreTail,front_glue,← sum_mul]
  have e : ∑ B : PointSet l, atomMass (1-p i) B = 1 := mass_univ _ _
  simp [e]

theorem L_mono (hp : Parameters p) (t : ℕ) : Monotone (L p t) := by
  intro k m h
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  refine csSup_le ⟨_,_,blank_feasible hp t k,rfl⟩ ?_
  rintro _ ⟨C,g,rfl⟩
  exact (ignore_value p l C).symm.le.trans (value_le_L hp (ignore_feasible g l))

theorem row_zero (a : ℝ) (D : PointSet 0 → Entry) : row a D = probability a (D ∅) := by
  simp [row,show (default : PointSet 0) = ∅ from Subsingleton.elim _ _]

theorem L_zero (hp : Parameters p) (ht : 1 ≤ t) : L p t 0 = G p := by
  apply le_antisymm
  · refine csSup_le ⟨_,_,blank_feasible hp t 0,rfl⟩ ?_
    rintro _ ⟨C,h,rfl⟩
    simp only [value,row_zero]
    rcases h (fun _ => ∅) (by omega) with ⟨i,e⟩|⟨c,g,s⟩
    · rw [prod_eq_zero (mem_univ i) (by rw [e]; rfl)]
      exact (G_pos _).le
    simp only [g,probability]
    exact s.eq_or_lt.elim (fun a => gaussian_le_G a p) (fun a => (gaussian_lt hp a).le)
  refine csSup_le ⟨_,fun _ => 0,by simp,rfl⟩ ?_
  rintro _ ⟨c,h,rfl⟩
  have f : Feasible t (fun i (_ : PointSet 0) => Entry.real (c i)) :=
    fun _ _ => Or.inr ⟨c,fun _ => rfl,h.le⟩
  simpa only [value,row_zero,probability,gaussian] using value_le_L hp f

end Critical
