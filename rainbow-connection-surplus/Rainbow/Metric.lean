module

public import Rainbow.Packing

@[expose] public section
open Finset
namespace Rainbow
noncomputable section

abbrev X (V : Type*) := V × Bool
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def neg (u : X V) : X V := (u.1,!u.2)
omit [Fintype V] [DecidableEq V] in
@[simp] lemma neg_neg (u : X V) : neg (neg u) = u := by simp [neg]

def row (u : X V) (x : V) : Bool := xor (decide (G.Adj u.1 x)) u.2

omit [Fintype V] [DecidableEq V] in
@[simp] lemma neg_row (u : X V) (x : V) : row G (neg u) x = !row G u x := by
  simp [row,neg]
  exact decide_eq_decide.mpr Iff.rfl

def diff (u v : X V) := univ.filter fun x => row G u x ≠ row G v x
def d (u v : X V) := (diff G u v).card

omit [DecidableEq V] in
@[simp] lemma d_self (u : X V) : d G u u = 0 := by simp [d,diff]
omit [DecidableEq V] in
lemma d_comm (u v : X V) : d G u v = d G v u := by simp [d,diff,ne_comm]
omit [DecidableEq V] in
@[simp] lemma d_neg (u v : X V) : d G (neg u) (neg v) = d G u v := by simp [d,diff]

lemma tri (u v w : X V) : d G u w ≤ d G u v + d G v w := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro x hx
  simp only [diff,mem_filter,mem_univ,true_and,mem_union] at *
  exact or_iff_not_imp_left.mpr fun he => fun h => hx ((not_not.mp he).trans h)

lemma close (ho : Ore G 1024) {i x y} (hy : y ∈ near G i x) :
    d G (x,false) (y,true) ≤ 2 * K i ^ 2 := by
  obtain ⟨_,hne,hn,hk⟩ := mem_filter.mp hy
  let A := G.neighborFinset x
  let B := G.neighborFinset y
  have sub : diff G (x,false) (y,true) ⊆ (A ∩ B) ∪ (A ∪ B)ᶜ := by
    intro z hz
    simp [diff,row] at hz
    simp [A,B]
    by_cases hx : G.Adj x z <;> by_cases hy : G.Adj y z <;> simp_all
  have a := (card_le_card sub).trans (card_union_le _ _)
  rw [card_compl] at a
  have b := card_union_add_card_inter A B
  have c : Fintype.card V + 1024 ≤ A.card + B.card := ho _ _ hne hn
  change (A ∩ B).card ≤ _ at hk
  unfold d
  omega

lemma packed (ho : Ore G 1024) (i D : ℕ) :
    ∃ C : Finset V, C.card * D ≤ Fintype.card V ∧ ∀ x, D < (near G i x).card →
      ∃ c ∈ C, d G (x,false) (c,false) ≤ 4 * K i ^ 2 := by
  obtain ⟨C,hc,hh⟩ := pack (near G i) D
  refine ⟨C,hc,fun x hx => ?_⟩
  obtain ⟨c,hc',z,hz,hz'⟩ := hh x hx
  refine ⟨c,hc',?_⟩
  have h := tri G (x,false) (z,true) (c,false)
  rw [d_comm G (z,true)] at h
  have a := close G ho hz
  have b := close G ho hz'
  omega
