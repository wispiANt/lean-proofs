module

public import NearHalf.Chain
public import NearHalf.Containment

@[expose] public section

/-! Parametrizing each core trace by a smaller labelled cube. -/
open EF Finset
noncomputable section
namespace NearHalf
variable {n N k a : ℕ} {C U : PointSet n} {F : Family n}
    {e : Fin N ↪ Fin n} {p : ℝ}

def Frame (C : PointSet n) (e : Fin N ↪ Fin n) := univ.map e = Cᶜ

theorem frame_exists (C : PointSet n) : ∃ e : Fin (n-C.card) ↪ Fin n, Frame C e := by
  let f := (Finset.equivFinOfCardEq (show (Cᶜ).card = n-C.card by rw [card_compl,Fintype.card_fin])).symm
  refine ⟨f.toEmbedding.trans (Function.Embedding.subtype _),?_⟩
  unfold Frame
  ext x
  rw [mem_map]
  constructor
  · rintro ⟨y,_,rfl⟩; exact (f y).property
  intro h
  obtain ⟨y,hy⟩ := f.surjective ⟨x,h⟩
  exact ⟨y,mem_univ _,congrArg Subtype.val hy⟩

def joinTail (e : Fin N ↪ Fin n) (U : PointSet n) (Y : PointSet N) := U ∪ Y.map e
def fiber (e : Fin N ↪ Fin n) (F : Family n) (U : PointSet n) : Family N :=
  univ.filter fun Y => joinTail e U Y ∈ F

@[simp] theorem mem_fiber {Y : PointSet N} : Y ∈ fiber e F U ↔ joinTail e U Y ∈ F := by
  simp [fiber]

theorem frame_out (fr : Frame C e) (Y : PointSet N) : Y.map e ⊆ Cᶜ :=
  fr ▸ map_subset_map.mpr (subset_univ Y)

theorem frame_trace (fr : Frame C e) (hu : U ⊆ C) (Y : PointSet N) :
    joinTail e U Y ∩ C = U := by
  ext x
  have h : x ∈ Y.map e → x ∉ C := fun hx => mem_compl.mp (frame_out fr Y hx)
  have g : x ∈ U → x ∈ C := fun hx => hu hx
  simp only [joinTail,mem_union,mem_inter]; tauto

theorem frame_size (fr : Frame C e) (hu : U ⊆ C) (Y : PointSet N) :
    (joinTail e U Y).card = U.card + Y.card := by
  have d : Disjoint U (Y.map e) := disjoint_left.mpr fun _ hx hy =>
    mem_compl.mp (frame_out fr Y hy) (hu hx)
  rw [joinTail,card_union_of_disjoint d,card_map]

theorem frame_model (fr : Frame C e) (hu : U ⊆ C) (Y : PointSet N) :
    joinTail e U Y ∈ omissions C a ↔ (C \ U).card ≤ a := by
  have h : C \ joinTail e U Y = C \ U := by
    conv_rhs => rw [← frame_trace fr hu Y]
    ext; simp
  simp [omissions,h]

theorem join_inj (fr : Frame C e) (hu : U ⊆ C) : Function.Injective (joinTail e U) := by
  have eq (Y : PointSet N) : joinTail e U Y \ C = Y.map e := by
    ext x
    have h : x ∈ Y.map e → x ∉ C := fun hx => mem_compl.mp (frame_out fr Y hx)
    have g : x ∈ U → x ∈ C := fun hx => hu hx
    simp only [joinTail,mem_union,mem_sdiff]; tauto
  intro X Y h
  apply map_injective e
  rw [← eq,← eq,h]

theorem frame_cover (fr : Frame C e) (X : PointSet n) :
    ∃ Y : PointSet N, joinTail e (X ∩ C) Y = X := by
  have h : X \ C ⊆ univ.map e := by
    rw [show univ.map e = Cᶜ from fr]
    exact fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2
  obtain ⟨Y,_,hy⟩ := subset_map_iff.mp h
  refine ⟨Y,?_⟩
  unfold joinTail
  rw [← hy]
  ext; simp

theorem fiber_uniform (fr : Frame C e) (hu : U ⊆ C) (h : Uniform k F) :
    Uniform (k-U.card) (fiber e F U) := by
  intro Y hy
  have eq := h _ (mem_fiber.mp hy)
  rw [frame_size fr hu] at eq
  omega

theorem fiber_up (e : Fin N ↪ Fin n) (U : PointSet n) (h : Up F) :
    Up (fiber e F U) := by
  intro X Y hx hs
  exact mem_fiber.mpr (h (mem_fiber.mp hx) (union_subset_union Subset.rfl (map_subset_map.mpr hs)))

theorem avg_map (e : Fin N ↪ Fin n) (p : ℝ) (f : PointSet n → ℝ) :
    avg p (univ.map e) f = avg p univ (fun X => f (X.map e)) := by
  have eq : (univ.map e).powerset = (univ : PointSet N).powerset.image (map e) := by
    ext X
    simp only [mem_powerset,subset_map_iff,mem_image]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  unfold avg
  rw [eq,sum_image (map_injective e).injOn]
  simp only [card_map]

theorem forbidden_mass (fr : Frame C e) (hu : U ⊆ C) (bad : a < (C \ U).card)
    (hl : 9/20 ≤ p) (hh : p ≤ 11/20) (F : Family n) :
    (9/20:ℝ)^C.card * μ p (fiber e F U) ≤ distMass p F (omissions C a) := by
  let f := fun X => |ind F X - ind (omissions C a) X|
  have cost := force hl hh C Cᶜ U disjoint_compl_right hu f (fun _ => abs_nonneg _)
  rw [show C ∪ Cᶜ = univ by ext; simp,← show univ.map e = Cᶜ from fr,avg_map] at cost
  have eq : (fun Y => f (U ∪ Y.map e)) = ind (fiber e F U) := by
    funext Y
    change |ind F (joinTail e U Y) - ind (omissions C a) (joinTail e U Y)| = _
    simp only [ind,frame_model fr hu,if_neg bad.not_ge,sub_zero,mem_fiber]
    split <;> norm_num
  rw [eq,← mass] at cost
  exact cost


/-- Each prescribed trace has probability at least 4^(-h) in this window.
Delete its coordinates one at a time. -/
theorem trace_weight {h j : ℕ} (hj : j ≤ h) (left : n+4*h ≤ 4*k)
    (right : 4*k+4*h ≤ 3*n) (fit : h ≤ n) :
    n.choose k ≤ 4^h * (n-h).choose (k-j) := by
  induction h generalizing n k j with
  | zero => simp [show j = 0 by omega]
  | succ h ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pow_succ',mul_assoc,Nat.succ_sub_succ_eq_sub]
      have pos : 0 < n+1 := by omega
      cases j with
      | zero =>
        apply le_trans _ (Nat.mul_le_mul_left 4 (ih (j := 0) (n := n) (k := k)
          (by omega) (by omega) (by omega) (by omega)))
        apply Nat.le_of_mul_le_mul_right _ (show 0 < n+1-k by omega)
        rw [← Nat.choose_mul_succ_eq,mul_assoc,mul_left_comm 4]
        exact Nat.mul_le_mul_left _ (by omega)
      | succ j =>
        cases k with
        | zero => omega
        | succ k =>
          rw [Nat.succ_sub_succ_eq_sub]
          apply le_trans _ (Nat.mul_le_mul_left 4 (ih (j := j) (n := n) (k := k)
            (by omega) (by omega) (by omega) (by omega)))
          apply Nat.le_of_mul_le_mul_right _ (show 0 < k+1 by omega)
          rw [← Nat.add_one_mul_choose_eq,mul_assoc,mul_left_comm 4,mul_comm (n+1)]
          exact Nat.mul_le_mul_left _ (by omega)

theorem fiber_injection (fr : Frame C e) (hu : U ⊆ C) (F : Family n) :
    (fiber e F U).card ≤ F.card := by
  rw [← card_image_of_injective _ (join_inj fr hu)]
  apply card_le_card
  intro X hx
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
  exact mem_fiber.mp hy

theorem density_sub {A B : Family n} (hs : A ⊆ B) (k : ℕ) : density A k ≤ density B k :=
  mean_mono fun _ _ => ind_mono fun h => hs h

end NearHalf
