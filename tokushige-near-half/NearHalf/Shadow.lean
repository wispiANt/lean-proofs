module

public import NearHalf.Sampling

@[expose] public section

/-! Two experiments for the exact upgrade on a layer, including three rows. -/
open EF Finset
noncomputable section
namespace NearHalf
variable {n h l u v : ℕ}

def shadowAt (l : ℕ) (A : Family n) : Family n := (level n l).filter fun X => ∃ Y ∈ A, X ⊆ Y

@[simp] theorem mem_shadow {X : PointSet n} {A : Family n} :
    X ∈ shadowAt l A ↔ X.card = l ∧ ∃ Y ∈ A, X ⊆ Y := by
  simp [shadowAt]

/-- Fix the two independent samples first, and permute any extension of their union.
This gives an exactly uniform extension even conditional on the original samples. -/
theorem extend_pair (A : Family n) (hl : 2*l ≤ h) (hn : h ≤ n)
    {X Y : PointSet n} (hx : X.card = l) (hy : Y.card = l) :
    mean (level n h) (ind A) ≤ mean univ (fun σ =>
      ind (shadowAt l A) (renameSet σ X) * ind (shadowAt l A) (renameSet σ Y)) := by
  have hu : (X ∪ Y).card ≤ h := (card_union_le X Y).trans (by omega)
  obtain ⟨Z,hz,_,he⟩ := exists_subsuperset_card_eq (subset_univ _) hu
    (show h ≤ (univ : PointSet n).card by simpa using hn)
  have eq := uniform_marginal Z (ind A)
  rw [he] at eq
  rw [← eq]
  apply mean_mono
  intro σ _
  by_cases hit : renameSet σ Z ∈ A
  · have hit' (T : PointSet n) (ht : T.card = l) (sub : T ⊆ X ∪ Y) :
        renameSet σ T ∈ shadowAt l A :=
      mem_shadow.mpr ⟨(card_rename _ _).trans ht,_,hit,map_subset_map.mpr (sub.trans hz)⟩
    simp [ind,hit,hit' X hx subset_union_left,hit' Y hy subset_union_right]
  · simp only [ind,if_neg hit]; split_ifs <;> norm_num

theorem independent_shadow (A : Family n) (hl : 2*l ≤ h) (hn : h ≤ n) :
    mean (level n h) (ind A) ≤ mean (level n l) (ind (shadowAt l A)) ^ 2 := by
  let s := level n l
  let g := ind (shadowAt l A)
  let f := fun (X Y : PointSet n) (σ : Equiv.Perm (Fin n)) =>
    g (renameSet σ X) * g (renameSet σ Y)
  have hs : s.Nonempty := level_ne (by omega)
  calc
    _ = mean s (fun _ => mean s (fun _ => mean (level n h) (ind A))) := by
      rw [mean_const hs,mean_const hs]
    _ ≤ mean s (fun X => mean s (fun Y => mean univ (f X Y))) :=
      mean_mono fun _ hx => mean_mono fun _ hy =>
        extend_pair A hl hn (mem_level.mp hx) (mem_level.mp hy)
    _ = mean s (fun X => mean univ (fun σ => mean s (fun Y => f X Y σ))) :=
      mean_congr fun X _ => mean_comm _ _ (f X)
    _ = mean univ (fun σ => mean s (fun X => mean s (fun Y => f X Y σ))) :=
      mean_comm _ _ (fun X σ => mean s (fun Y => f X Y σ))
    _ = _ := by
      unfold f s
      simp_rw [mean_prod,reindex]
      rw [mean_const univ_nonempty,sq]

theorem fixed_overlap (hu : u ≤ n) (hl : l ≤ u) (hv : l ≤ v) (h : u+v ≤ n+l) :
    ∃ X Y : PointSet n, X.card = u ∧ Y.card = v ∧ (X ∩ Y).card = l := by
  obtain ⟨X,hx⟩ := level_ne hu
  rw [mem_level] at hx
  obtain ⟨Z,hz,he⟩ := exists_subset_card_eq (show l ≤ X.card by omega)
  obtain ⟨W,hw,hw'⟩ := exists_subset_card_eq
    (show v-l ≤ (Xᶜ).card by rw [card_compl,Fintype.card_fin]; omega)
  have dis : Disjoint Z W := disjoint_left.mpr fun _ ha hb => mem_compl.mp (hw hb) (hz ha)
  refine ⟨X,Z ∪ W,hx,by rw [card_union_of_disjoint dis]; omega,?_⟩
  have e : X ∩ (Z ∪ W) = Z := by
    ext i
    simp only [mem_inter,mem_union]
    exact ⟨fun ⟨hi,h'⟩ => h'.resolve_right (fun w => mem_compl.mp (hw w) hi),
      fun z => ⟨hz z,Or.inl z⟩⟩
  rw [e,he]

/-- A common permutation keeps the overlap fixed. No independence is used here. -/
theorem overlap_bound (A B C : Family n)
    (hu : u ≤ n) (hl : l ≤ u) (hv : l ≤ v) (h : u+v ≤ n+l)
    (avoid : ∀ X Y : PointSet n, X.card = u → Y.card = v →
      X ∩ Y ∈ shadowAt l A → X ∈ B ∨ Y ∈ C) :
    mean (level n l) (ind (shadowAt l A)) ≤ mean (level n u) (ind B) + mean (level n v) (ind C) := by
  obtain ⟨X,Y,hx,hy,hxy⟩ := fixed_overlap hu hl hv h
  have ex := uniform_marginal X (ind B)
  have ey := uniform_marginal Y (ind C)
  have ez := uniform_marginal (X ∩ Y) (ind (shadowAt l A))
  rw [hx] at ex
  rw [hy] at ey
  rw [hxy] at ez
  rw [← ez,← ex,← ey,← mean_add]
  apply mean_mono
  intro σ _
  have e : renameSet σ (X ∩ Y) = renameSet σ X ∩ renameSet σ Y := map_inter _ _
  rw [e]
  have hit := avoid (renameSet σ X) (renameSet σ Y) (by simpa using hx) (by simpa using hy)
  unfold ind
  split_ifs <;> first | norm_num1; done | tauto

theorem repair_gap {b e c : ℝ} (hc : 0 < c) (he : 0 ≤ e)
    (loss : c*e ≤ b) (shadow : b ≤ (2*e)^2) (small : b < c^2/4) : b = 0 := by
  have h : e < c/4 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h hc.le]
  have : e = 0 := by
    by_contra hne
    nlinarith [mul_lt_mul_of_pos_left h (lt_of_le_of_ne he (Ne.symm hne))]
  subst e
  linarith
end NearHalf
