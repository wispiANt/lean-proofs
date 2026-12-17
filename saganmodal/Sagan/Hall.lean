module
public import Sagan.Rows
public import Sagan.Chains

public section
namespace Sagan
open Finset

private theorem finiteLevel (c : List ℕ) (n : ℕ) : Finite (level c n) := by
  let f : level c n → ↥(rows c n) := fun x =>
    ⟨x.val, (memRows _ _ _).mpr ⟨x.property.1, by rw [x.property.2]⟩⟩
  exact Finite.of_injective f (fun a b h => Subtype.ext (congrArg (fun t : ↥(rows c n) => t.val) h))

private def signal {c : List ℕ} {n : ℕ} (u : Finset (level c n)) : Test :=
  fun x => if x ∈ u.image Subtype.val then 1 else 0

private theorem signalSum {c : List ℕ} {n : ℕ} (u : Finset (level c n)) :
    K c n (signal u) = u.card := by
  rw [ksum]
  have sub : u.image Subtype.val ⊆ rows c n := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact (memRows _ _ _).mpr ⟨y.property.1, by rw [y.property.2]⟩
  unfold signal
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub]
  simp [card_image_of_injective _ Subtype.val_injective]

private theorem dualSum (c : List ℕ) (n : ℤ) (f : Test) :
    K c n (fun x => 1 - f x) = b c n - K c n f := by
  simp only [b, one, ksum, sum_sub_distrib]

private theorem matchRank (c : List ℕ) (i j : ℕ)
    (r : List ℕ → List ℕ → Prop)
    (h : ∀ f g : Test, UnitTest f → UnitTest g →
      (∀ x y, r x y → f x ≤ g y) → K c i f ≤ K c j g) :
    ∃ f : level c i → level c j, Function.Injective f ∧ ∀ x, r x.val (f x).val := by
  classical
  let _ := finiteLevel c i
  let _ := finiteLevel c j
  let _ := Fintype.ofFinite (level c j)
  let s := fun x : level c i => univ.filter (fun y : level c j => r x.val y.val)
  suffices cond : ∀ u : Finset (level c i), u.card ≤ (u.biUnion s).card by
    obtain ⟨f, hf, hs⟩ := hallPilot s cond
    exact ⟨f, hf, fun x => (mem_filter.mp (hs x)).2⟩
  intro u
  let v := u.biUnion s
  let g : Test := fun y => if y ∈ rows c j then signal v y else 1
  have eg : K c j g = K c j (signal v) := by
    rw [ksum, ksum]
    exact sum_congr rfl fun y hy => ite_eq_left hy
  have test : ∀ x y, r x y → signal u x ≤ g y := by
    intro x y hr
    unfold signal g
    split
    · rename_i hx
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      split
      · rename_i hy
        obtain ⟨hm, he⟩ := (memRows _ _ _).mp hy
        let z : level c j := ⟨y, hm, by omega⟩
        have hz : z ∈ v := mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨mem_univ _, hr⟩⟩
        exact le_of_eq (ite_eq_left (show y ∈ v.image Subtype.val from mem_image_of_mem _ hz)).symm
      · exact le_rfl
    · unfold signal
      split_ifs <;> simp
  have e := h (signal u) g (by intro x; unfold signal; split <;> simp)
    (by intro x; unfold g signal; split_ifs <;> simp) test
  rw [eg, signalSum, signalSum] at e
  exact_mod_cast e

theorem «matches» (c : List ℕ) (n : ℕ)
    (flow : ∀ f g : Test, UnitTest f → UnitTest g →
      (∀ x y : List ℕ, Below x y → y.sum = x.sum + 1 → f x ≤ g y) →
      K c n f - K c ((n : ℤ)+1) g ≤ max 0 (b c n - b c ((n : ℤ)+1))) :
    (b c n ≤ b c ((n : ℤ)+1) → Up c n) ∧ (b c ((n : ℤ)+1) ≤ b c n → Down c n) := by
  let r := fun x y : List ℕ => Below x y ∧ y.sum = x.sum + 1
  constructor
  · intro h
    have mono : ∀ f g : Test, UnitTest f → UnitTest g →
        (∀ x y, r x y → f x ≤ g y) → K c n f ≤ K c (↑(n+1 : ℕ)) g := by
      intro f g hf hg he
      have e := flow f g hf hg (fun x y hx hy => he x y ⟨hx,hy⟩)
      rw [max_eq_left (sub_nonpos.mpr h)] at e
      rw [Nat.cast_add, Nat.cast_one]
      exact sub_nonpos.mp e
    obtain ⟨f, hf, hr⟩ := matchRank c n (n+1) r mono
    exact ⟨f, hf, fun x => cover _ _ _ x.property.1 (f x).property.1 (hr x).1 (hr x).2⟩
  · intro h
    have mono : ∀ f g : Test, UnitTest f → UnitTest g →
        (∀ x y, r y x → f x ≤ g y) → K c (↑(n+1 : ℕ)) f ≤ K c n g := by
      intro f g hf hg he
      have dual (p : Test) (hp : UnitTest p) : UnitTest (fun x => 1 - p x) :=
        fun x => ⟨sub_nonneg.mpr (hp x).2, sub_le_self _ (hp x).1⟩
      have e := flow _ _ (dual g hg) (dual f hf)
        (fun x y hx hy => sub_le_sub_left (he y x ⟨hx,hy⟩) _)
      rw [max_eq_right (sub_nonneg.mpr h), dualSum, dualSum] at e
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    obtain ⟨f, hf, hr⟩ := matchRank c (n+1) n (fun x y => r y x) mono
    exact ⟨f, hf, fun x => cover _ _ _ (f x).property.1 x.property.1 (hr x).1 (hr x).2⟩

end Sagan
