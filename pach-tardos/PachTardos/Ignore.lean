module

public import PachTardos.Single
public import PachTardos.Stars

@[expose] public section
noncomputable section
namespace PT
open Finset Rank
variable {n t m k r s : ℕ} {p : Prob n} {A B : Family n}
  {I J : Finset (Fin n)} {a b : Fin n}

def Depends (I : Finset (Fin n)) (A : Family n) :=
  ∀ X, X ∈ A ↔ X ∩ I ∈ A

lemma depends_cylinder (I : Finset (Fin n)) (D : Family n) : Depends I (cylinder I D) := by
  intro X
  simp [cylinder,inter_assoc]

lemma depends_cut (I : Finset (Fin n)) (r : ℕ) : Depends I (cut I r) := by
  intro X
  have h : I \ (X ∩ I) = I \ X := by ext; simp
  simp [cut,h]

lemma Depends.change {q : Prob n} (h : Depends I A) (hi : a ∉ I)
    (he : ∀ j, j ≠ a → p j = q j) : mass p A = mass q A := by
  rw [marginal p a,marginal q a]
  refine sum_congr rfl fun X _ => ?_
  have hx : insert a X ∩ I = X ∩ I := by
    ext j
    by_cases e : j = a
    · simp [e,hi]
    simp [e]
  have hv : insert a X ∈ A ↔ X ∈ A := (h _).trans (by rw [hx];exact (h X).symm)
  have ha : atom p (univ.erase a) X = atom q (univ.erase a) X := by
    refine prod_congr rfl fun j hj => ?_
    rw [he j (mem_erase.mp hj).1]
  by_cases hX : X ∈ A <;> simp [ha,term,hv,hX]

lemma Depends.mass_eq {q : Prob n} (h : Depends I A) (he : ∀ j ∈ I, p j = q j) :
    mass p A = mass q A := by
  suffices ∀ S : Finset (Fin n), mass p A = mass (fun j => if j ∈ S then q j else p j) A by
    simpa using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    refine ih.trans ?_
    by_cases e : j ∈ I
    · congr 1
      funext k
      by_cases hk : k = j
      · simp [hk,he j e]
      simp [hk]
    exact h.change e fun k hk => by simp [hk]

@[simp] lemma mem_fair : a ∈ fair p ↔ p a = 1/2 := by classical simp [fair]

lemma top_exists (hp : capped p) (hn : 1 ≤ n) : ∃ i, top p i :=
  ⟨⟨0,hn⟩,fun _ => hp.1 (Fin.le_def.mpr (Nat.zero_le _))⟩

lemma fair_top (hp : capped p) (hi : top p a) : fair p ≠ ∅ ↔ p a = 1/2 := by
  constructor
  · intro hf
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hf
    exact le_antisymm (hp.2 a).2 ((mem_fair.mp hj).ge.trans (hi j))
  exact fun h => nonempty_iff_ne_empty.mp ⟨a,mem_fair.mpr h⟩

lemma fair_depends (hp : capped p) (ha : LST.Increasing A)
    (he : mass p A = LST.μ (1/2) A) : Depends (fair p) A := by
  rw [← uniform] at he
  have hd (j) (hj : j ∉ fair p) := insensitive hp (fun _ => by norm_num : ∀ _ : Fin n, (1/2:ℝ) < 1)
    (fun k => (hp.2 k).2) ha he (i := j) (lt_of_le_of_ne (hp.2 j).2 (mt mem_fair.mpr hj))
  intro X
  refine ⟨fun hx => ?_,fun h => ha _ h X inter_subset_left⟩
  suffices ∀ S : Finset (Fin n), S ⊆ X \ fair p → X \ S ∈ A by
    have hh : X \ (X \ fair p) = X ∩ fair p := by ext; simp
    rw [← hh]
    exact this _ Subset.rfl
  intro S
  induction S using Finset.induction_on with
  | empty => simp [hx]
  | @insert j S _ ih =>
    intro hs
    have hh := hd j (mem_sdiff.mp (hs (mem_insert_self _ _))).2 _
      (ih ((subset_insert _ _).trans hs))
    rwa [show X \ insert j S = (X \ S).erase j by ext; simp;tauto]
end PT
