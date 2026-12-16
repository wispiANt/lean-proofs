module

public import FT.Gaussian

@[expose] public section

/-! A line quotient gives two disjoint sources of shadow members.
The same counting lemma works for lifting into a larger ambient space. -/
noncomputable section
open Module Finset FT
open scoped Classical
namespace Width
variable {K V W : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  {d : ℕ}
local notation "q" => (Fintype.card K : ℝ)

structure LineMap (K V W : Type) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] where
  f : V →ₗ[K] W
  onto : Function.Surjective f
  line : finrank K (LinearMap.ker f) = 1

namespace LineMap
variable (p : LineMap K V W)

omit [Fintype K] [FiniteDimensional K W] in
lemma rank (A : Submodule K W) : finrank K (A.comap p.f) = finrank K A + 1 := by
  let C := A.comap p.f
  have h := (p.f.comp C.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    ← C.finrank_map_subtype_eq, Submodule.map_comap_subtype,
    inf_eq_right.mpr (show LinearMap.ker p.f ≤ C from Submodule.comap_mono bot_le),
    p.line] at h
  unfold C at h
  rw [Submodule.map_comap_eq_of_surjective p.onto] at h
  exact h.symm

def up (d : ℕ) : Gr K W d ↪ Gr K V (d+1) where
  toFun A := ⟨A.val.comap p.f, by rw [p.rank,A.property]⟩
  inj' := fun _ _ h => Subtype.ext (Submodule.comap_injective_of_surjective p.onto
    (congrArg Subtype.val h))

def link (F : Finset (Gr K V (d+1))) : Finset (Gr K W d) :=
  univ.filter fun A => p.up d A ∈ F

lemma link_card (F : Finset (Gr K V (d+1))) :
    (p.link F).card = (F.filter fun A => LinearMap.ker p.f ≤ A.val).card := by
  rw [← card_map (p.up d)]
  congr 1
  ext A
  constructor
  · intro h
    obtain ⟨B,hB,rfl⟩ := mem_map.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp hB).2, Submodule.comap_mono bot_le⟩
  · intro h
    obtain ⟨ha,hk⟩ := mem_filter.mp h
    have he := Submodule.comap_map_eq_self hk
    have hh := p.rank (A.val.map p.f)
    rw [he,A.property] at hh
    let B : Gr K W d := ⟨_,Nat.succ.inj hh.symm⟩
    have eb : p.up d B = A := Subtype.ext he
    exact mem_map.mpr ⟨B,mem_filter.mpr ⟨mem_univ _,eb.symm ▸ ha⟩,eb⟩

def graphs (A : Gr K W d) : Finset (Gr K V d) :=
  (inside d (A.val.comap p.f)).filter fun D => ¬LinearMap.ker p.f ≤ D.val

omit [FiniteDimensional K W] in
lemma graph_card (A : Gr K W d) : ((p.graphs A).card : ℝ) = q^d := by
  let C := A.val.comap p.f
  have hr : d+1 = finrank K C := by unfold C; rw [p.rank,A.property]
  have h := hyperplanes_card C (LinearMap.ker p.f) (Submodule.comap_mono bot_le) hr
  rw [← hr,p.line,Nat.add_sub_cancel] at h
  have e : ((inside d C).card : ℝ) = qnum q (d+1) := by
    rw [inside_card, hyperplane_total _ _ hr, ← hr]
  have t := card_filter_add_card_filter_not (s := inside d C)
    (fun D => LinearMap.ker p.f ≤ D.val)
  have he : (inside d C).filter (fun D => LinearMap.ker p.f ≤ D.val) =
      univ.filter (fun D : Gr K V d => LinearMap.ker p.f ≤ D.val ∧ D.val ≤ C) := by
    ext; simp [inside,and_comm]
  rw [he] at t
  have ht := congrArg (Nat.cast : ℕ → ℝ) t
  rw [Nat.cast_add,h,e] at ht
  have hq : 1 < q := by linarith [card_ge_two K]
  rw [qnum_add hq,qnum_one hq] at ht
  exact add_left_cancel (ht.trans (by rw [mul_one]))

omit [FiniteDimensional K W] in
lemma graph_image {A : Gr K W d} {D : Gr K V d} (h : D ∈ p.graphs A) :
    D.val.map p.f = A.val := by
  obtain ⟨hd,hk⟩ := mem_filter.mp h
  have hl : D.val ≤ A.val.comap p.f := (mem_filter.mp hd).2
  have hu : D.val ⊔ LinearMap.ker p.f ≤ A.val.comap p.f :=
    sup_le hl (Submodule.comap_mono bot_le)
  have he := Submodule.finrank_lt_finrank_of_lt (show D.val < D.val ⊔ LinearMap.ker p.f
    from lt_of_le_of_ne le_sup_left (fun e => hk (sup_le_iff.mp e.ge).2))
  rw [D.property] at he
  apply Submodule.comap_injective_of_surjective p.onto
  rw [Submodule.comap_map_eq]
  exact Submodule.eq_of_le_of_finrank_le hu (by rw [p.rank,A.property]; exact he)

lemma lower (F : Finset (Gr K W (d+1))) (S : Finset (Gr K V (d+1)))
    (h : ∀ A ∈ F, ∀ D ∈ p.graphs A, D ∈ S) :
    q^(d+1)*F.card + (p.link S).card ≤ (S.card : ℝ) := by
  have hp : (↑F : Set (Gr K W (d+1))).PairwiseDisjoint p.graphs := by
    intro A _ B _ hab
    rw [Function.onFun,Finset.disjoint_left]
    intro D ha hb
    exact hab (Subtype.ext ((p.graph_image ha).symm.trans (p.graph_image hb)))
  have hl : F.biUnion p.graphs ⊆ S.filter fun D => ¬LinearMap.ker p.f ≤ D.val := by
    intro D hd
    obtain ⟨A,ha,he⟩ := mem_biUnion.mp hd
    exact mem_filter.mpr ⟨h A ha D he,(mem_filter.mp he).2⟩
  have ht := Nat.add_le_add_left (card_le_card hl)
    (S.filter fun D => LinearMap.ker p.f ≤ D.val).card
  rw [card_filter_add_card_filter_not,card_biUnion hp,← p.link_card] at ht
  have he := Nat.cast_le (α := ℝ) |>.mpr ht
  simp only [Nat.cast_add,Nat.cast_sum,p.graph_card,sum_const,nsmul_eq_mul] at he
  linarith

end LineMap
end Width
