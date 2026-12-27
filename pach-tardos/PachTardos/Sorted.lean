module

public import PachTardos.Opposite

@[expose] public section
noncomputable section
namespace PT.W
open Finset
variable {n t m : ℕ} {b : Sizes n} {x y z : Word b} {A B : Row b}
  {i : Fin n} {a : Fin (b i)} {I : Finset (Fin n)}

def MaxPair (t : ℕ) (A B : Row b) :=
  agree t A B ∧ ∀ C D : Row b, agree t C D → C.card * D.card ≤ A.card * B.card

def IsBall (A : Row b) := ∃ I z a, A = ball I z a

def Result (b : Sizes n) (t : ℕ) :=
  (∃ A B : Row b, MaxPair t A B ∧ IsBall A ∧ IsBall B) ∧
  ((∀ i, 3 ≤ b i) → ∀ A B : Row b, MaxPair t A B → IsBall A ∧ IsBall B)

lemma max_value (hc : agree t A B)
    (h : ∀ X Y : Row b, agree t X Y → value X Y ≤ value A B) : MaxPair t A B := by
  refine ⟨hc,fun X Y hx => ?_⟩
  have hh := h X Y hx
  unfold value at hh
  exact_mod_cast hh

lemma MaxPair.le (h : MaxPair t A B) {X Y : Row b} (hc : agree t X Y) :
    value X Y ≤ value A B := by
  unfold value
  exact_mod_cast h.2 X Y hc

lemma no_bits (h : ∀ j, 3 ≤ b j) : binary b = ∅ := by
  ext j
  have := h j
  simp [binary]; omega

lemma top_binary (hb : valid b) (hf : binary b ≠ ∅) (hi : top (prob b) i) :
    prob b i = 1/2 := by
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hf
  refine le_antisymm ((prob_capped hb).2 i).2 ?_
  have he : prob b j = 1/2 := by simp [prob,(mem_filter.mp hj).2]
  exact he.ge.trans (hi j)

lemma one_bound (hb : valid b) (hi : top (prob b) i) (h : agree 1 A B) :
    value A B ≤ Q b ^ 2 * prob b i ^ 2 := by
  by_cases hf : binary b = ∅
  · exact (stars hb hf hi h).1
  rw [top_binary hb hf hi,show Q b ^ 2 * (1/2:ℝ)^2 = Q b ^ 2 / 4 by ring]
  exact (half hb.2 h).1

theorem sorted (hb : valid b) (ht : 1 ≤ t) (hn : t ≤ n) : Result b t := by
  let z := center hb.2
  rcases ht.eq_or_lt with e | ht
  · subst t
    let j : Fin n := ⟨0,hn⟩
    have hi : top (prob b) j := fun k => (prob_capped hb).1 (Fin.le_def.mpr (Nat.zero_le _))
    obtain ⟨hc,hv⟩ := star_attain hb j z
    refine ⟨⟨_,_,max_value hc (fun _ _ h => (one_bound hb hi h).trans hv.ge),
      ⟨_,_,_,rfl⟩,⟨_,_,_,rfl⟩⟩,?_⟩
    intro hf X Y h
    obtain ⟨hl,he⟩ := stars hb (no_bits hf) hi h.1
    obtain ⟨k,w,_,hx,hy⟩ := he (le_antisymm hl (hv.ge.trans (h.le hc)))
    exact ⟨⟨_,_,_,hx⟩,⟨_,_,_,hy.trans hx⟩⟩
  obtain ⟨k,hk⟩ := (twoFamilies_proof b t hb ht hn).1
  obtain ⟨hc,hv⟩ := ball_pair hb hk.1 hk.2.1 (first_best (prob_capped hb).1 hk.2.1) z
  refine ⟨⟨_,_,max_value hc (fun _ _ h => (bound hb ht hk h).trans hv.ge),
    ⟨_,_,_,rfl⟩,⟨_,_,_,rfl⟩⟩,?_⟩
  intro hf X Y h
  have he := le_antisymm (bound hb ht hk h.1) (hv.ge.trans (h.le hc))
  obtain ⟨l,K,w,_,_,hh⟩ := nonbinary hb (no_bits hf) ht hk h.1 he
  rcases hh with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> exact ⟨⟨_,_,_,hx⟩,⟨_,_,_,hy⟩⟩
end PT.W
