module

public import LST.Tilt
public import LST.Reduction

@[expose] public section

namespace LST
open Finset
noncomputable section
variable {n t : ℕ} {A B : Family n} {s I a b : Point n} {p C : ℝ}

def slice (I : Point n) (A : Family n) (b : Point n) : Family n :=
  I.powerset.filter fun a => a ∪ b ∈ A

@[simp] theorem mem_slice : a ∈ slice I A b ↔ a ⊆ I ∧ a ∪ b ∈ A := by simp [slice]

theorem slice_on (I : Point n) (A : Family n) (a : Point n) (i : Fin n) :
    slice I A (insert i a) = slice I (on i A) a := by ext; simp [union_insert]

theorem avg_congr {f g : Point n → ℝ} (h : ∀ a ⊆ s, f a = g a) :
    avg p s f = avg p s g := by
  unfold avg
  exact sum_congr rfl fun a ha => by rw [h a (mem_powerset.mp ha)]

theorem avg_complement (p : ℝ) (s : Point n) (f : Point n → ℝ) :
    avg (1-p) s (fun a => f (s \ a)) = avg p s f := by
  unfold avg
  refine sum_bij' (fun a _ => s \ a) (fun a _ => s \ a)
    (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)) ?_
  intro a ha
  have hs := mem_powerset.mp ha
  rw [card_sdiff_of_subset hs,Nat.sub_sub_self (card_le_card hs),sub_sub_cancel,mul_comm ((1-p)^a.card)]

theorem avg_slices (p : ℝ) (A : Family n) (hd : Disjoint s I) :
    avg p s (fun a => mass p I (slice I A a)) = mass p (s ∪ I) A := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    simp only [avg,powerset_empty,sum_singleton,card_empty,Nat.sub_self,pow_zero,one_mul,empty_union]
    unfold mass
    refine sum_congr rfl fun a ha => ?_
    simp [mem_powerset.mp ha]
  | @insert i s hi ih =>
    obtain ⟨hiI,hs⟩ := disjoint_insert_left.mp hd
    rw [avg_step hi,insert_union,mass_step (by simp [hi,hiI]),ih _ hs]
    simp only [slice_on]
    rw [ih _ hs]

theorem total_slices (p : ℝ) (I : Point n) (A : Family n) :
    avg p Iᶜ (fun a => mass p I (slice I A a)) = μ p A := by
  rw [avg_slices (s := Iᶜ) (I := I) p A (by simp [disjoint_left]),union_comm,union_compl,mass_univ]

theorem slice_cross (h : Cross t A B) (ha : a ⊆ Iᶜ) :
    Cross t (slice I A a) (slice I B (Iᶜ \ a)) := by
  intro x hx y hy
  obtain ⟨hx,hA⟩ := mem_slice.mp hx
  obtain ⟨hy,hB⟩ := mem_slice.mp hy
  refine (h _ hA _ hB).trans (card_le_card ?_)
  intro i hi
  obtain ⟨hi,hj⟩ := mem_inter.mp hi
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · exact mem_inter.mpr ⟨hi,hj⟩
  · exact (mem_compl.mp (mem_sdiff.mp hj).1 (hx hi)).elim
  · exact (mem_compl.mp (ha hi) (hy hj)).elim
  · exact ((mem_sdiff.mp hj).2 hi).elim

theorem slice_anti (hp : 0 < p) (hq : p < 1) (hc : 0 < C) (hb : Increasing B) (I : Point n) :
    Edges Iᶜ 1 1 (fun a => C⁻¹ * mass p I (slice I B (Iᶜ \ a))) := by
  intro a _ i _ _
  simp only [one_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hc).le
  have : 0 < 1-p := by linarith
  unfold mass
  refine sum_le_sum fun x _ => ?_
  by_cases he : x ∈ slice I B (Iᶜ \ insert i a)
  · have h := mem_slice.mp he
    have e : x ∈ slice I B (Iᶜ \ a) := mem_slice.mpr ⟨h.1,hb _ h.2 _
      (union_subset_union (Subset.refl _) (sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _)))⟩
    rw [ite_eq_left he,ite_eq_left e]
  rw [ite_eq_right he]
  split <;> positivity

/-- The local data used in the tail argument. -/
def LocalData (p C : ℝ) (I : Point n) (A B : Family n) : Prop :=
  ∃ (ρ : ℝ) (U : Point n → ℝ), (∀ a ⊆ Iᶜ, 0 < U a) ∧
    Edges Iᶜ (p^2) ((1-p)^2) U ∧
    Cost Iᶜ ρ U (fun a => C⁻¹ * mass p I (slice I A a))
      (fun a => C⁻¹ * mass p I (slice I B (Iᶜ \ a)))

theorem from_local (hp : 0 < p) (hq : p < 1) (hc : 0 < C)
    (ha : A.Nonempty) (hb : Increasing B) (hab : μ p A ≤ μ p B)
    (hd : LocalData p C I A B) :
    μ p A * μ p B ≤ C^2 ∧
    (μ p A * μ p B = C^2 →
      mass p I (slice I A ∅) = C ∧ mass p I (slice I B ∅) = C ∧
      μ p A = C ∧ μ p B = C) := by
  obtain ⟨ρ,U,hu,he,hcost⟩ := hd
  have h1 : 0 < C⁻¹ * μ p A := mul_pos (inv_pos.mpr hc) (measure_pos hp hq ha)
  have h2 := mul_le_mul_of_nonneg_left hab (inv_pos.mpr hc).le
  have body := tail_product hp hq hu he (slice_anti hp hq hc hb I) hcost
  rw [avg_scale,avg_scale,avg_complement p Iᶜ (fun a => mass p I (slice I B a)),
    total_slices,total_slices] at body
  obtain ⟨bd,sharp⟩ := body h1 h2
  constructor
  · field_simp at bd
    exact bd
  intro h
  have e := sharp (by field_simp; exact h)
  have eA (a) (he : a ⊆ Iᶜ) : mass p I (slice I A a) = C := by
    have := (e a he).1
    field_simp at this
    exact this
  have eB (a) (he : a ⊆ Iᶜ) : mass p I (slice I B a) = C := by
    have := (e (Iᶜ \ a) sdiff_subset).2
    rw [Finset.sdiff_sdiff_eq_self he] at this
    field_simp at this
    exact this
  refine ⟨eA _ (empty_subset _),eB _ (empty_subset _),?_,?_⟩
  · rw [← total_slices p I A]
    exact (avg_congr eA).trans (avg_const _ _ _)
  · rw [← total_slices p I B]
    exact (avg_congr eB).trans (avg_const _ _ _)
end
end LST
