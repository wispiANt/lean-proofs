module

public import CrossBiased.Inverse
public import CrossBiased.Finite

@[expose] public section

open Finset
namespace CrossBiased
variable {n t : ℕ} {p q : ℝ} {A B : Family n}

theorem atom_pos (hp : 0 < p) (hp' : p < 1/2) (n k : ℕ) : 0 < atom n p k := by
  have : 0 < 1-p := by linarith
  unfold atom
  positivity

theorem mu_nonneg (hp : 0 < p) (hp' : p < 1/2) (A : Family n) : 0 ≤ mu p A :=
  sum_nonneg fun _ _ => (atom_pos hp hp' _ _).le

theorem wins_pos {R : Rows n} (hd : Domain n t p q) (hw : Wins t p q R) :
    0 < score p q R := by
  obtain ⟨_,ht,hp,hp',hq,hq'⟩ := hd
  let U : Rows n := ({univ},{univ})
  have hc : Cross t U := by simp [Cross,U,ht]
  apply lt_of_lt_of_le _ (hw.2.2 ⟨U,hc,rfl⟩)
  simp only [score, U, mu, sum_singleton]
  exact mul_pos (atom_pos hp hp' _ _) (atom_pos hq hq' _ _)

theorem wins_symm (hw : Wins t p q (A,B)) : Wins t q p (B,A) := by
  refine ⟨hw.1.symm,⟨_,hw.1.symm,rfl⟩,?_⟩
  rintro _ ⟨⟨X,Y⟩,h,rfl⟩
  simpa only [score,mul_comm] using
    (hw.2.2 (show score p q (Y,X) ∈ products n t p q from ⟨_,h.symm,rfl⟩))

theorem maximal_left (hd : Domain n t p q) (hw : Wins t p q (A,B))
    (x : Point n) (hx : ∀ y ∈ B, t ≤ (x ∩ y).card) : x ∈ A := by
  by_contra hn
  have hpos := wins_pos hd hw
  obtain ⟨_,_,hp,hp',hq,hq'⟩ := hd
  have hb : 0 < mu q B := by
    by_contra! hh
    have he := le_antisymm hh (mu_nonneg hq hq' B)
    simp [score,he] at hpos
  have hc : Cross t (insert x A,B) := by
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact hx
    · exact hw.1 a ha
  have h := hw.2.2 (show score p q (insert x A,B) ∈ products n t p q from ⟨_,hc,rfl⟩)
  change mu p (insert x A) * mu q B ≤ mu p A * mu q B at h
  apply (not_lt_of_ge h)
  apply mul_lt_mul_of_pos_right _ hb
  rw [mu,mu,sum_insert hn]
  exact lt_add_of_pos_left _ (atom_pos hp hp' _ _)

theorem wins_increasing (hd : Domain n t p q) (hw : Wins t p q (A,B)) : Increasing A := by
  intro x hx y hxy
  apply maximal_left hd hw
  intro z hz
  exact (hw.1 x hx z hz).trans (card_le_card (inter_subset_inter hxy Subset.rfl))

theorem shifted_reduction {T : Rows n} (hd : Domain n t p q) :
    Wins t p q T ↔ ∃ R : Rows n, Shifted R.1 ∧ Shifted R.2 ∧ Wins t p q R ∧
      Relation.ReflTransGen (Inverse t) R T := by
  constructor
  · intro hw
    have hs : Domain n t q p := by
      obtain ⟨a,b,c,d,e,f⟩ := hd
      exact ⟨a,b,e,f,c,d⟩
    exact reach_shifted hd.1 (wins_increasing hd hw) (wins_increasing hs (wins_symm hw)) hw
  · rintro ⟨_,_,_,hw,h⟩
    exact inverse_chain hw h
end CrossBiased
