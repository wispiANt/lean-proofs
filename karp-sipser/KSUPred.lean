module
public import KSUPin
@[expose] public section
namespace Pin
open Finset KS KSRandom
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {E : Net V} {v i : V}

theorem free_base : v ∈ free E ↔ nu (erase E v) = nu (dropCol E v) :=
  mem_free.trans mem_d

theorem free_rev : v ∈ free (rev E) ↔ nu (erase E v) = nu (row E v) := by
  rw [free_base,show erase (rev E) v = rev (erase E v) by unfold erase; rw [comm E]; rfl,nu_rev]
  exact (congrArg _ (nu_rev (dropCol (rev E) v))).symm.to_iff

theorem free_cover (E : Net V) : free E ∪ free (rev E) = wide E := by
  apply Subset.antisymm
  · refine union_subset subset_union_left ?_
    rw [← wide_rev E]
    exact subset_union_left
  · apply union_subset subset_union_left
    exact fun i hi => mem_union_right _ (mem_free.mpr (up _ _ hi))

theorem free_inter (E : Net V) : free E ∩ Y E = both E := by
  ext v
  rw [both,mem_inter,mem_inter,free_base,mem_y,mem_d]
  have a := nu_dropCol (row E v) v
  rw [← comm] at a
  have b := nu_dropCol (rev E) v
  rw [nu_rev,← show nu (row E v) = nu (dropCol (rev E) v) from nu_rev _] at b
  exact ⟨fun ⟨h,k⟩ => ⟨by unfold erase at h; omega,k⟩,fun ⟨h,k⟩ =>
    ⟨free_base.mp (mem_free.mpr (up _ _ (mem_d.mpr h))),k⟩⟩

theorem free_count (E : Net V) :
    (free E).card + (Y E).card = (wide E).card + (both E).card := by
  rw [← free_inter,wide,card_union_add_card_inter]

theorem d_test : v ∈ D E ↔ ∀ i, E v i → i ∉ Y (row E v) := by
  change v ∈ D (rev (rev E)) ↔ _
  rw [rev_free,Hit,not_exists]
  simp [row,Y,mem_D,rev]
  rfl

theorem free_test : v ∈ free E ↔ ∀ i, E v i → i ≠ v → i ∉ Y (erase E v) := by
  rw [mem_free,d_test]
  simp [dropCol,erase]

theorem free_test' : v ∈ free (rev E) ↔ ∀ i, E i v → i ≠ v → i ∉ D (erase E v) := by
  rw [free_test,show erase (rev E) v = rev (erase E v) by unfold erase; rw [comm E]; rfl]
  rfl

theorem y_test : v ∈ Y E ↔ ∀ i, E i v → i ∉ D (dropCol E v) :=
  d_test (E := rev E)

omit [DecidableEq V] [Fintype V] in
theorem row_comm (E : Net V) (i j : V) : row (row E i) j = row (row E j) i := by
  funext x y; simp [row,rev,dropCol,and_right_comm]

theorem gain (E : Net V) (i v : V) (f : v ∈ D E) :
    i ∈ D E ↔ i ∈ D (row E v) ∨ v ∉ D (row E i) := by
  rw [mem_d] at f
  rw [mem_d,mem_d,mem_d,row_comm E v i,f]
  have h := nu_dropCol (rev E) i
  rw [nu_rev,← show nu (row E i) = nu (dropCol (rev E) i) from nu_rev _] at h
  have q := nu_dropCol (rev (row E i)) v
  rw [nu_rev,← show nu (row (row E i) v) = nu (dropCol (rev (row E i)) v) from nu_rev _] at q
  have m := nu_dropCol (rev (row E v)) i
  rw [nu_rev,← show nu (row (row E v) i) = nu (dropCol (rev (row E v)) i) from nu_rev _,row_comm E v i,f] at m
  omega

theorem gain_test (f : v ∈ free E) (ne : i ≠ v) :
    i ∈ D (dropCol E v) ↔ i ∈ D (erase E v) ∨
      ∃ j, E v j ∧ j ≠ v ∧ j ∈ Y (row (erase E v) i) := by
  rw [gain _ _ v (mem_free.mp f),d_test (v := v), row_comm (dropCol E v) i v]
  simp [erase,row,dropCol,rev,ne.symm]

theorem both_test (irr : ¬ E v v) :
    v ∈ both E ↔ v ∈ free E ∩ free (rev E) ∧
      ∀ i j, E i v → E v j → j ∉ Y (row (erase E v) i) := by
  rw [← free_inter,mem_inter,mem_inter]
  constructor
  · rintro ⟨f,h⟩
    refine ⟨⟨f,mem_free.mpr (up _ _ h)⟩,?_⟩
    intro i j e a m
    exact y_test.mp h _ e ((gain_test f (by rintro rfl; contradiction)).mpr
      (.inr ⟨j,a,by rintro rfl; contradiction,m⟩))
  · rintro ⟨⟨f,g⟩,h⟩
    refine ⟨f,y_test.mpr ?_⟩
    intro i e a
    have ne : i ≠ v := by rintro rfl; contradiction
    rcases (gain_test f ne).mp a with b|⟨j,b,_,m⟩
    · exact free_test'.mp g i e ne b
    exact h i j e b m

def conflicts (E : Net V) (i : V) :=
  (Y (row E i) \ Y E) ∪ (D E \ D (row E i))
theorem conflicts_le (E : Net V) (i : V) : ((conflicts E i).card:ℝ) ≤ shift E i := by
  have a : (conflicts E i).card ≤ loss (rev E) i := card_union_le _ _
  have b := shift_ge E i
  unfold cost at b
  push_cast at b
  linarith [Nat.cast_le (α := ℝ) |>.mpr a,Nat.cast_nonneg (α := ℝ) (loss E i)]

theorem diag_iff {x : V} : x ∈ Y (row E x) ↔ x ∈ free (rev E) := by
  rw [mem_free]; rfl

theorem wide_diag (i : V) : i ∈ wide E ↔ i ∈ D E ∨ i ∈ Y (row E i) := by
  rw [← wide_rev E,wide,mem_union,diag_iff,or_comm]
  rfl

theorem compatible {x y : V} (hx : x ∈ D E) (hy : y ∈ D (row E x)) :
    Compatible E x y := by
  obtain ⟨M,m,a,f⟩ := mem_D.mp hy
  refine ⟨M,⟨fun i h => (m.edge i h).1,m.left,m.right⟩,a.trans (mem_d.mp hx),?_⟩
  exact fun i h => ⟨(m.edge i h).2,f i h⟩

theorem touch_of_pair {x y : V} (ne : x ≠ y) (ex : E x v) (ey : E y v)
    (nx : x ≠ v) (ny : y ≠ v) (hx : x ∈ D (erase E v))
    (hy : y ∈ D (row (erase E v) x)) : v ∈ nbr E (D E) := by
  have a := compatible hx hy
  rw [erase,comm] at a
  have d := (survives_iff_compatible (E := row E v) (x := x) (v := v) ⟨ex,nx⟩).mpr
    ⟨y,ne.symm,⟨ey,ny⟩,a⟩
  exact mem_nbr.mpr ⟨x,down _ _ (mem_D.mpr d) nx,ex⟩
end
end Pin
