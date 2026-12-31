module
public import AsymmetricCovering.SupportExp

/-! Maximum matching size changes by at most one for a single relabeling. -/
@[expose] public section
namespace AsymmetricCovering.Liu
open Finset
open scoped Classical
noncomputable section
variable {I H : Type} [Fintype I] [AddCommGroup H]
    (R : ℕ) (y : H) (a : I → H)

def matching (M : Finset (Finset I)) : Prop :=
  (∀ s ∈ M, s.card = R ∧ ∑ i ∈ s, a i = y) ∧
  ∀ s ∈ M, ∀ t ∈ M, s ≠ t → Disjoint s t

theorem best_exists : ∃ M : Finset (Finset I), matching R y a M ∧
    ∀ N, matching R y a N → N.card ≤ M.card := by
  let V := univ.filter (matching R y a)
  have he : ∅ ∈ V := by simp [V,matching]
  obtain ⟨M,hM,h⟩ := V.exists_max_image card ⟨_,he⟩
  exact ⟨M,(mem_filter.mp hM).2,fun N hN => h N (mem_filter.mpr ⟨mem_univ _,hN⟩)⟩

def best := (best_exists R y a).choose
def size := (best R y a).card

theorem best_spec : matching R y a (best R y a) :=
  (best_exists R y a).choose_spec.1

theorem size_ge (N : Finset (Finset I)) (h : matching R y a N) :
    N.card ≤ size R y a :=
  (best_exists R y a).choose_spec.2 N h

variable [DecidableEq I]

theorem size_changes : changes (fun z : I → H => (size R y z : ℝ)) := by
  intro i x z h
  let M := best R y x
  have hm : matching R y x M := best_spec R y x
  let T := M.filter (fun s => i ∈ s)
  have ht : T.card ≤ 1 := by
    apply card_le_one.mpr
    intro s hs t ht
    obtain ⟨hs1,hs2⟩ := mem_filter.mp hs
    obtain ⟨ht1,ht2⟩ := mem_filter.mp ht
    by_contra hn
    exact disjoint_left.mp (hm.2 s hs1 t ht1 hn) hs2 ht2
  let N := M.filter (fun s => i ∉ s)
  have hn : matching R y z N := by
    refine ⟨?_,fun s hs t ht => hm.2 s (mem_filter.mp hs).1 t (mem_filter.mp ht).1⟩
    intro s hs
    obtain ⟨hs1,hs2⟩ := mem_filter.mp hs
    obtain ⟨hc,hsum⟩ := hm.1 s hs1
    exact ⟨hc,(sum_congr rfl (fun j hj => (h j (fun e => hs2 (e ▸ hj))).symm)).trans hsum⟩
  have he : T.card + N.card = size R y x := card_filter_add_card_filter_not (s := M) _
  have hle := size_ge R y z N hn
  dsimp only
  exact_mod_cast (by omega : size R y x ≤ size R y z + 1)

variable [Fintype H] {J : Type} [Fintype J]

theorem supports_of_mean {q : ℕ} (hj : Fintype.card J = q+1) (u b : ℝ)
    (hu : 0 < u) (hu' : u ≤ 1) (hm : ∀ y : H,
      (q : ℝ) + b ≤ avg (fun z : I → H => (size R y z : ℝ)))
    (hs : Fintype.card H * Real.exp (Fintype.card I * u^2 - u * b) < 1) :
    ∃ (a : I → H) (S : H → J → Finset I),
      (∀ y j, ∑ i : S y j, a i = y) ∧
      (∀ y j k i, i ∈ S y j → i ∈ S y k → j = k) ∧
      (∀ y j, (S y j).card = R) := by
  obtain ⟨x,hx⟩ := simultaneous (fun y (z : I → H) => (size R y z : ℝ))
    (fun y => size_changes R y) q u b hu hu' hm hs
  have h (z : H) : Nonempty (J ↪ best R z x) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe,hj]
    exact Nat.succ_le_of_lt (by exact_mod_cast hx z : q < size R z x)
  let e := fun z => Classical.choice (h z)
  refine ⟨x,fun z j => e z j,?_,?_,?_⟩
  · intro z j
    exact (sum_attach (e z j).val x).trans (((best_spec R z x).1 _ (e z j).property).2)
  · intro z j k i hi hi'
    by_contra hn
    have hn' : (e z j).val ≠ (e z k).val :=
      fun he => hn ((e z).injective (Subtype.ext he))
    exact disjoint_left.mp ((best_spec R z x).2 _ (e z j).property _ (e z k).property hn') hi hi'
  · intro z j
    exact ((best_spec R z x).1 _ (e z j).property).1

end
end AsymmetricCovering.Liu
