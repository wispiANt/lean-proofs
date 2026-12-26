module

public import KSLeaf
public import KSTerminal

@[expose] public section

namespace KS
open Finset
variable {L R : Type} {E H : L → R → Prop} {k : ℕ}

def rev (E : L → R → Prop) (v : R) (u : L) := E u v

theorem Peels.reverse (p : Peels E H k) : Peels (rev E) (rev H) k := by
  induction p with
  | refl => exact .refl _
  | @step E H u v k h _ ih =>
    have e : rev (cut E u v) = cut (rev E) v u := by
      funext i j
      simp only [rev, cut, and_comm (a := j ≠ u) (b := i ≠ v)]
    rw [e] at ih
    exact .step (u := v) (v := u) ⟨h.1,h.2.symm⟩ ih

theorem Terminal.reverse (h : Terminal H) : Terminal (rev H) :=
  fun v u hv => h u v ⟨hv.1,hv.2.symm⟩

noncomputable section
variable [Fintype L] [Fintype R]

open scoped Classical in
def live (E : L → R → Prop) := univ.filter fun u => ∃ v, E u v

@[simp] theorem mem_live {u : L} : u ∈ live E ↔ ∃ v, E u v := by classical simp [live]

theorem Peels.room (p : Peels E H k) : (live H).card + k ≤ (live E).card := by
  classical
  induction p with
  | refl => simp
  | @step E H u v k h _ ih =>
    have a : insert u (live (cut E u v)) ⊆ live E := by
      intro i hi
      rcases mem_insert.mp hi with rfl | he
      · exact mem_live.mpr ⟨v,h.1⟩
      obtain ⟨j,hj⟩ := mem_live.mp he
      exact mem_live.mpr ⟨j,hj.1⟩
    have b : u ∉ live (cut E u v) := by
      intro hu
      obtain ⟨j,hj⟩ := mem_live.mp hu
      exact hj.2.1 rfl
    have := card_le_card a
    rw [card_insert_of_notMem b] at this
    omega

def isolates (H : L → R → Prop) (k : ℕ) := Fintype.card L - ((live H).card + k)

theorem Peels.account (p : Peels E H k) :
    isolates H k + ((live H).card + k) = Fintype.card L :=
  Nat.sub_add_cancel (p.room.trans (card_le_univ _))

variable [DecidableEq L] [DecidableEq R]

theorem Peels.matching (p : Peels E H k) : nu E = nu H + k := by
  induction p with
  | refl => simp
  | step h _ ih => rw [nu_cut h, ih, Nat.add_assoc]

theorem Peels.lift (p : Peels E H k) {u : L} (liveU : u ∈ live H)
    (hx : Exposed H u) : Exposed E u := by
  obtain ⟨v,hv⟩ := mem_live.mp liveU
  induction p with
  | refl => exact hx
  | step h p ih => exact lift_cut h (terminal_sub p u v hv).2.1 (ih liveU hx hv)

theorem nu_rev_le (E : L → R → Prop) : nu E ≤ nu (rev E) := by
  obtain ⟨M,hm,eq⟩ := maximum E
  have ht : Matching (rev E) (M.image Prod.swap) := by
    constructor
    · intro e he
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      exact hm.edge a ha
    · intro e he f hf eq
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hf
      exact congrArg Prod.swap (hm.right _ ha _ hb eq)
    · intro e he f hf eq
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hf
      exact congrArg Prod.swap (hm.left _ ha _ hb eq)
  have e := ht.le_nu
  rw [card_image_of_injective _ Prod.swap_injective, eq] at e
  exact e

@[simp] theorem nu_rev (E : L → R → Prop) : nu (rev E) = nu E :=
  Nat.le_antisymm (nu_rev_le (rev E)) (nu_rev_le E)

omit [DecidableEq R] in
theorem live_bound (E : L → R → Prop) : nu E ≤ (live E).card := by
  obtain ⟨M,hm,eq⟩ := maximum E
  have sub : M.image Prod.fst ⊆ live E := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact mem_live.mpr ⟨_,hm.edge _ he⟩
  have b := card_le_card sub
  rw [card_image_of_injOn (fun e he f hf => hm.left e he f hf),eq] at b
  exact b

theorem peeling_bound (p : Peels E H k) (bal : Fintype.card L = Fintype.card R) :
    nu E + max (isolates H k) (isolates (rev H) k) ≤ Fintype.card L := by
  have a := p.account
  have b := p.reverse.account
  have t := live_bound (rev H)
  rw [nu_rev] at t
  have s := live_bound H
  rw [p.matching]
  omega

theorem peeling_exact (p : Peels E H k) (bal : Fintype.card L = Fintype.card R)
    (sat : nu H = (live H).card ∨ nu H = (live (rev H)).card) :
    nu E = Fintype.card L - max (isolates H k) (isolates (rev H) k) := by
  have a := p.account
  have b := p.reverse.account
  have t := peeling_bound p bal
  rw [p.matching] at t ⊢
  omega
end
end KS
