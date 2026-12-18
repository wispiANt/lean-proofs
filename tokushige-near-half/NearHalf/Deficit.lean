module

public import NearHalf.Trace
public import NearHalf.Shadow

@[expose] public section

/-! From global maximality to a deficit bound on every allowed trace. -/
open EF Finset
noncomputable section
namespace NearHalf
variable {n N k a : ℕ} {C U J : PointSet n} {F : Family n}
    {e : Fin N ↪ Fin n}

def missing (e : Fin N ↪ Fin n) (F : Family n) (U : PointSet n) (k : ℕ) :=
  level N (k-U.card) \ fiber e F U

theorem missing_uniform (e : Fin N ↪ Fin n) (F : Family n) (U : PointSet n) (k : ℕ) :
    Uniform (k-U.card) (missing e F U k) :=
  fun _ h => mem_level.mp (mem_sdiff.mp h).1

theorem missing_card (fr : Frame C e) (hk : C.card ≤ k) (hu : Allowed C a U)
    (F : Family n) : (missing e F U k).card ≤ (layer C a k \ F).card := by
  rw [← card_image_of_injective _ (join_inj fr hu.1)]
  apply card_le_card
  intro X hx
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨h,no⟩ := mem_sdiff.mp hy
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨(frame_model fr hu.1 Y).mpr hu.2,?_⟩,
    fun m => no (mem_fiber.mpr m)⟩
  rw [frame_size fr hu.1,mem_level.mp h,Nat.add_sub_of_le ((card_le_card hu.1).trans hk)]

theorem level_embed (fr : Frame C e) (hu : U ⊆ C) (hk : C.card ≤ k) :
    N.choose (k-U.card) ≤ n.choose k := by
  rw [← card_level,← card_level,← card_image_of_injective _ (join_inj fr hu)]
  apply card_le_card
  intro X hx
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
  rw [mem_level,frame_size fr hu,mem_level.mp hy,Nat.add_sub_of_le ((card_le_card hu).trans hk)]

theorem outside_peak (fr : Frame C e) (hf : Uniform k F) (no : ¬ F ⊆ layer C a k) :
    ∃ J ⊆ C, a < (C \ J).card ∧ (fiber e F J).Nonempty ∧
      (F \ layer C a k).card ≤ 2^C.card * (fiber e F J).card := by
  let D := F \ layer C a k
  let s := C.powerset.filter fun U => a < (C \ U).card
  have trace {X} (hx : X ∈ D) : X ∩ C ∈ s := by
    obtain ⟨h,no⟩ := mem_sdiff.mp hx
    have eq : C \ (X ∩ C) = C \ X := by ext; simp
    refine mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,?_⟩
    rw [eq]
    exact lt_of_not_ge fun m => no (mem_layer.mpr ⟨m,hf X h⟩)
  obtain ⟨X,hx,hno⟩ := not_subset.mp no
  have xd : X ∈ D := mem_sdiff.mpr ⟨hx,hno⟩
  obtain ⟨J,hj,peak⟩ := exists_max_image s (fun U => (fiber e F U).card)
    ⟨_,trace xd⟩
  have bound : D.card ≤ 2^C.card * (fiber e F J).card := by
    have maps : (D : Set (PointSet n)).MapsTo (fun X => X ∩ C) s := fun _ h => trace h
    rw [card_eq_sum_card_fiberwise maps]
    have le : s.card ≤ 2^C.card := by
      rw [← card_powerset]; exact card_le_card (filter_subset _ _)
    apply le_trans _ (Nat.mul_le_mul_right _ le)
    rw [← smul_eq_mul,← sum_const]
    refine sum_le_sum fun U hu => le_trans ?_ (peak U hu)
    have sub := mem_powerset.mp (mem_filter.mp hu).1
    rw [← card_image_of_injective _ (join_inj fr sub)]
    apply card_le_card
    intro Z hz
    obtain ⟨hd,he⟩ := mem_filter.mp hz
    obtain ⟨Y,hy⟩ := frame_cover fr Z
    rw [he] at hy
    exact mem_image.mpr ⟨Y,mem_fiber.mpr (hy.symm ▸ (mem_sdiff.mp hd).1),hy⟩
  refine ⟨J,mem_powerset.mp (mem_filter.mp hj).1,(mem_filter.mp hj).2,?_,bound⟩
  by_contra ne
  have z := not_nonempty_iff_eq_empty.mp ne
  have h := card_pos.mpr (show D.Nonempty from ⟨X,xd⟩)
  rw [z,card_empty,mul_zero] at bound
  omega

theorem deficit (fr : Frame C e) (hn : N = n-C.card) (hf : Uniform k F)
    (hk : C.card ≤ k) (kn : k ≤ N)
    (left : n+4*C.card ≤ 4*k) (right : 4*k+4*C.card ≤ 3*n)
    (maximal : (layer C a k).card ≤ F.card)
    (hj : J ⊆ C) (peak : (F \ layer C a k).card ≤ 2^C.card * (fiber e F J).card)
    (hu : Allowed C a U) :
    density (missing e F U k) (k-U.card) ≤
      8^C.card * density (fiber e F J) (k-J.card) := by
  have hc := card_finset_fin_le C
  have h₁ := missing_card fr hk hu F
  have h₂ : (layer C a k \ F).card ≤ (F \ layer C a k).card :=
    card_sdiff_le_card_sdiff_iff.mpr maximal
  have num := h₁.trans (h₂.trans peak)
  have den : N.choose (k-J.card) ≤ 4^C.card * N.choose (k-U.card) := by
    apply (level_embed fr hj hk).trans
    rw [hn]
    exact trace_weight (card_le_card hu.1) left right hc
  rw [density_uniform (missing_uniform e F U k),density_uniform (fiber_uniform fr hj hf),
    ← mul_div_assoc,div_le_div_iff₀]
  · have h := Nat.mul_le_mul num den
    have eq : 2^C.card * (fiber e F J).card * (4^C.card * N.choose (k-U.card)) =
        8^C.card * (fiber e F J).card * N.choose (k-U.card) := by
      rw [show (8:ℕ) = 2*4 by decide,mul_pow]; ring
    rw [eq] at h
    exact_mod_cast h
  · exact_mod_cast Nat.choose_pos (show k-U.card ≤ N by omega)
  · exact_mod_cast Nat.choose_pos (show k-J.card ≤ N by omega)
end NearHalf
