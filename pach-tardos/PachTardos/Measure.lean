module

public import PachTardos.Two

@[expose] public section
noncomputable section
namespace PT
open Finset
variable {n : ℕ} {p q : Prob n} {A B : Family n} {i : Fin n}

def atom (p : Prob n) (I X : Finset (Fin n)) : ℝ :=
  ∏ j ∈ I, if j ∈ X then p j else 1-p j

lemma atom_pos (hp : ∀ j, 0 < p j ∧ p j < 1) (I X : Finset (Fin n)) :
    0 < atom p I X := by
  apply prod_pos
  intro j _
  split
  · exact (hp j).1
  exact sub_pos.mpr (hp j).2

lemma interior (hp : capped p) : ∀ j, 0 < p j ∧ p j < 1 :=
  fun j => ⟨(hp.2 j).1,lt_of_le_of_lt (hp.2 j).2 (by norm_num)⟩

lemma atom_total (p : Prob n) (I : Finset (Fin n)) : ∑ X ∈ I.powerset, atom p I X = 1 := by
  have h := prod_add p (fun j => 1-p j) I
  simp only [add_sub_cancel,prod_const_one] at h
  rw [h]
  refine sum_congr rfl fun X hx => ?_
  have hs := mem_powerset.mp hx
  rw [atom,prod_ite]
  congr 1
  · rw [show I.filter (fun j => j ∈ X) = X by ext j; simp; exact fun e => hs e]
  · rw [show I.filter (fun j => j ∉ X) = I \ X by ext; simp]

lemma uniform (v : ℝ) (A : Family n) : mass (fun _ => v) A = LST.μ v A := by
  refine sum_congr rfl fun X _ => ?_
  rw [prod_ite]
  have he : univ.filter (fun j => j ∉ X) = Xᶜ := by ext; simp
  simp [he,card_compl]

def term (A : Family n) (i : Fin n) (v : ℝ) (X : Finset (Fin n)) : ℝ :=
  (if X ∈ A then 1-v else 0) + (if insert i X ∈ A then v else 0)

lemma marginal (p : Prob n) (i : Fin n) (A : Family n) :
    mass p A = ∑ X ∈ (univ.erase i).powerset, atom p (univ.erase i) X * term A i (p i) X := by
  have h : mass p A = ∑ X ∈ (insert i (univ.erase i)).powerset,
      if X ∈ A then atom p univ X else 0 := by
    rw [← sum_filter,insert_erase (mem_univ i)]
    simp [mass,atom]
  rw [h,sum_powerset_insert (notMem_erase _ _),← sum_add_distrib]
  refine sum_congr rfl fun X hx => ?_
  have hi : i ∉ X := fun e => notMem_erase _ _ (mem_powerset.mp hx e)
  have he (Y : Finset (Fin n)) : atom p univ Y =
      atom p (univ.erase i) Y * (if i ∈ Y then p i else 1-p i) :=
    (prod_erase_mul _ _ (mem_univ _)).symm
  have he' : atom p (univ.erase i) (insert i X) = atom p (univ.erase i) X := by
    refine prod_congr rfl fun j hj => ?_
    simp [(mem_erase.mp hj).1]
  rw [he,he,he',term,mul_add]
  simp [hi,mul_ite]

@[simp] lemma mem_star_cut {X : Finset (Fin n)} : X ∈ cut {i} 0 ↔ i ∈ X := by
  simp [cut,sdiff_eq_empty_iff_subset]

lemma star_mass (p : Prob n) (i : Fin n) : mass p (cut {i} 0) = p i := by
  rw [marginal p i]
  calc
    _ = ∑ X ∈ (univ.erase i).powerset, atom p (univ.erase i) X * p i := by
      refine sum_congr rfl fun X hx => ?_
      have hi : i ∉ X := fun e => notMem_erase _ _ (mem_powerset.mp hx e)
      simp [term,hi]
    _ = _ := by rw [← sum_mul,atom_total,one_mul]

lemma one_change (hp : ∀ j, 0 < p j ∧ p j < 1)
    (he : ∀ j, j ≠ i → p j = q j) (hi : p i ≤ q i) (ha : LST.Increasing A) :
    mass p A ≤ mass q A ∧
      (mass p A = mass q A → p i < q i → ∀ X ∈ A, X.erase i ∈ A) := by
  rw [marginal p i,marginal q i]
  have heq : atom q (univ.erase i) = atom p (univ.erase i) := by
    funext X
    refine prod_congr rfl fun j hj => ?_
    rw [he j (mem_erase.mp hj).1]
  rw [heq]
  have hh (X) (_ : X ∈ (univ.erase i).powerset) :
      atom p (univ.erase i) X * term A i (p i) X ≤ atom p (univ.erase i) X * term A i (q i) X := by
    apply mul_le_mul_of_nonneg_left _ (atom_pos hp _ _).le
    by_cases h : X ∈ A
    · simp [term,h,ha _ h _ (subset_insert i X)]
    simp only [term,if_neg h,zero_add]
    split <;> simp [hi]
  refine ⟨sum_le_sum hh,?_⟩
  intro h hlt X hx
  by_cases e : i ∈ X
  · have hm := (sum_eq_sum_iff_of_le hh).mp h (X.erase i)
      (mem_powerset.mpr (erase_subset_erase i (subset_univ X)))
    have ht := mul_left_cancel₀ (atom_pos hp _ _).ne' hm
    by_contra hn
    simp [term,hn,insert_erase e,hx] at ht
    exact hlt.ne ht
  rwa [erase_eq_of_notMem e]

lemma monotone_mass (hp : ∀ j, 0 < p j ∧ p j < 1) (hq : ∀ j, q j < 1)
    (hle : ∀ j, p j ≤ q j) (ha : LST.Increasing A) : mass p A ≤ mass q A := by
  suffices ∀ S : Finset (Fin n), mass p A ≤ mass (fun j => if j ∈ S then q j else p j) A by
    simpa using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    refine ih.trans (one_change (i := j) ?_ ?_ ?_ ha).1
    · intro k
      split
      · exact ⟨(hp k).1.trans_le (hle k),hq k⟩
      exact hp k
    · intro k hk; simp [hk]
    · simp [hj,hle]

lemma insensitive (hp : capped p) (hq : ∀ j, q j < 1)
    (hle : ∀ j, p j ≤ q j) (ha : LST.Increasing A) (he : mass p A = mass q A)
    (hi : p i < q i) : ∀ X ∈ A, X.erase i ∈ A := by
  let v : Prob n := fun j => if j = i then q j else p j
  have h := one_change (q := v) (i := i) (interior hp)
    (fun j hj => by simp [v,hj]) (by simp [v,hle]) ha
  have hv : ∀ j, 0 < v j ∧ v j < 1 := by
    intro j
    unfold v
    split
    · exact ⟨(hp.2 j).1.trans_le (hle j),hq j⟩
    exact interior hp j
  exact h.2 (le_antisymm h.1 ((monotone_mass hv hq (by intro j; unfold v; split <;> simp [hle]) ha).trans he.ge))
    (by simpa [v] using hi)
end PT
