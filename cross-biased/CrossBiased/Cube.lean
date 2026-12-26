module

public import CrossBiased.Reduction

@[expose] public section
/- Adapted from lee-siggers-tokushige/LST/Cube.lean. -/
open Finset
namespace CrossBiased
noncomputable section
variable {n : ℕ} {s : Point n} {i : Fin n} {A B : Family n} {p : ℝ}

/-- Measure within a specified set of active labels. -/
def mass (p : ℝ) (s : Point n) (A : Family n) : ℝ :=
  ∑ a ∈ s.powerset, if a ∈ A then p^a.card * (1-p)^(s.card-a.card) else 0

def on (i : Fin n) (A : Family n) : Family n :=
  univ.filter fun a => insert i a ∈ A

@[simp] theorem mem_on {a : Point n} : a ∈ on i A ↔ insert i a ∈ A := by simp [on]

@[simp] theorem mass_univ (p : ℝ) (A : Family n) : mass p univ A = mu p A := by
  simp [mass, mu, atom]

def avg (p : ℝ) (s : Point n) (f : Point n → ℝ) : ℝ :=
  ∑ a ∈ s.powerset, p^a.card * (1-p)^(s.card-a.card) * f a

theorem avg_step (hi : i ∉ s) (p : ℝ) (f : Point n → ℝ) :
    avg p (insert i s) f = (1-p) * avg p s f + p * avg p s (fun a => f (insert i a)) := by
  have absent : ∀ a ∈ s.powerset, i ∉ a :=
    fun _ ha h => hi (mem_powerset.mp ha h)
  have hd : Disjoint s.powerset (s.powerset.image (insert i)) := by
    refine disjoint_left.mpr ?_
    intro a ha hb
    obtain ⟨b, _, rfl⟩ := mem_image.mp hb
    exact absent _ ha (mem_insert_self _ _)
  have inj : Set.InjOn (insert i) (s.powerset : Set (Point n)) := by
    intro a ha b hb h
    simpa [absent a ha, absent b hb] using congrArg (fun x : Point n => x.erase i) h
  unfold avg
  rw [powerset_insert, sum_union hd, sum_image inj, mul_sum, mul_sum, card_insert_of_notMem hi]
  congr 1
  · refine sum_congr rfl fun a ha => ?_
    have h := card_le_card (mem_powerset.mp ha)
    rw [show s.card + 1 - a.card = s.card - a.card + 1 by omega, pow_succ]
    ring
  · refine sum_congr rfl fun a ha => ?_
    rw [card_insert_of_notMem (absent _ ha), Nat.add_sub_add_right, pow_succ]
    ring

theorem mass_step (hi : i ∉ s) (p : ℝ) (A : Family n) :
    mass p (insert i s) A = (1-p) * mass p s A + p * mass p s (on i A) := by
  have repr (d : Point n) (C : Family n) :
      mass p d C = avg p d (fun a => if a ∈ C then 1 else 0) := by
    unfold mass avg
    refine sum_congr rfl fun a _ => ?_
    by_cases h : a ∈ C <;> simp [h]
  rw [repr, repr, repr, avg_step hi]
  simp only [mem_on]

theorem mass_zero_iff (hp : 0 < p) (hq : p < 1) :
    mass p s A = 0 ↔ ∀ a ⊆ s, a ∉ A := by
  have hq' : 0 < 1-p := by linarith
  unfold mass
  rw [sum_eq_zero_iff_of_nonneg (by intro a _; split <;> positivity)]
  constructor
  · intro h a ha ha'
    have he := h a (mem_powerset.mpr ha)
    rw [if_pos ha'] at he
    exact (by positivity : 0 < p ^ a.card * (1-p)^(s.card-a.card)).ne' he
  · intro h a ha
    exact if_neg (h a (mem_powerset.mp ha))

theorem mass_full (p : ℝ) (s : Point n) : mass p s univ = 1 := by
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | @insert i s hi ih =>
    rw [mass_step hi, show on i (univ : Family n) = univ by ext; simp, ih]
    ring

theorem mass_bounds (hp : 0 < p) (hq : p < 1) (s : Point n) (A : Family n) :
    0 ≤ mass p s A ∧ mass p s A ≤ 1 := by
  have hq' : 0 < 1-p := by linarith
  constructor
  · exact sum_nonneg fun a _ => by split <;> positivity
  · rw [← mass_full p s]
    refine sum_le_sum fun a _ => ?_
    simp only [mem_univ, if_true]
    split
    · exact le_rfl
    · positivity

theorem mass_one_iff (hp : 0 < p) (hq : p < 1) :
    mass p s A = 1 ↔ ∀ a ⊆ s, a ∈ A := by
  have e : mass p s A + mass p s Aᶜ = 1 := by
    rw [← mass_full p s]
    unfold mass
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : a ∈ A <;> simp [h]
  rw [show mass p s A = 1 ↔ mass p s Aᶜ = 0 by constructor <;> intro <;> linarith,
    mass_zero_iff hp hq]
  simp

def Meets (s : Point n) (A B : Family n) : Prop :=
  ∀ a ⊆ s, a ∈ A → ∀ b ⊆ s, b ∈ B → (a ∩ b).Nonempty

theorem Meets.symm (h : Meets s A B) : Meets s B A := by
  intro b hb hb' a ha ha'
  rw [inter_comm]
  exact h a ha ha' b hb hb'

theorem Meets.off (h : Meets (insert i s) A B) : Meets s A B :=
  fun a ha ha' b hb hb' => h a (ha.trans (subset_insert _ _)) ha' b
    (hb.trans (subset_insert _ _)) hb'

theorem Meets.mixed (hi : i ∉ s) (h : Meets (insert i s) A B) : Meets s A (on i B) := by
  intro a ha ha' b hb hb'
  obtain ⟨j,hj⟩ := h a (ha.trans (subset_insert _ _)) ha' (insert i b)
    (insert_subset_insert i hb) (mem_on.mp hb')
  obtain ⟨hja,hjb⟩ := mem_inter.mp hj
  exact ⟨j, mem_inter.mpr ⟨hja, (mem_insert.mp hjb).resolve_left
    (fun e => hi (e ▸ ha hja))⟩⟩
end
end CrossBiased
