module

public import ChanPak.Interfaces
public import PaperLib.Order.Extension.LinearExtensionShuffle

@[expose] public section


/-! Incidence posets. Keeping *all* vertices in each recursive subproblem makes deletion
literal. An isolated vertex splits off as a one-point disjoint component, whose shuffle
factor cancels exactly against its contribution to the last-element recurrence. -/
noncomputable section
open scoped Classical
open Order
namespace ChanPak.Counting

private theorem isolate {A : Type} [PartialOrder A] [Fintype A] (a : A)
    (lo : ∀ b, b ≤ a → b = a) (hi : ∀ b, a ≤ b → b = a) :
    linearExtensionCount A = Fintype.card A * linearExtensionCount {b : A // b ≠ a} := by
  let e : Unit ⊕ {b : A // b ≠ a} ≃o A := {
    toFun := Sum.elim (fun _ => a) Subtype.val
    invFun := fun b => if h : b = a then .inl () else .inr ⟨b,h⟩
    left_inv := by rintro (x|y); · simp
                   · simp [y.property]
    right_inv := by intro b; by_cases h : b = a <;> simp [h]
    map_rel_iff' := by
      rintro (x|x) (y|y)
      · simp
      · exact iff_of_false (fun h => y.property (hi _ h)) (by simp)
      · exact iff_of_false (fun h => x.property (lo _ h)) (by simp)
      · simp }
  have he := Fintype.card_congr e.toEquiv
  rw [Fintype.card_sum, Fintype.card_unit] at he
  rw [← e.linearExtensionCount_eq, linearExtensionCount_sum,
    linearExtensionCount_of_subsingleton, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_unit, he, Nat.choose_one_right, mul_one]

variable {E V : Type}

inductive Node (R : E → V → Prop) (S : Finset E) where
  | edge (e : S)
  | vertex (v : V)

variable (R : E → V → Prop) (S : Finset E)
open Node

def nodes : (↥S ⊕ V) ≃ Node R S where
  toFun := Sum.elim edge vertex
  invFun
    | edge e => .inl e
    | vertex v => .inr v
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by rintro (_|_) <;> rfl

instance [Fintype V] : Fintype (Node R S) := Fintype.ofEquiv _ (nodes R S)

def rel : Node R S → Node R S → Prop
  | edge a, edge b => a = b
  | vertex a, vertex b => a = b
  | vertex v, edge a => R a.val v
  | edge _, vertex _ => False

instance : PartialOrder (Node R S) where
  le := rel R S
  le_refl := by rintro (_|_) <;> simp [rel]
  le_trans := by rintro (_|_) (_|_) (_|_) <;> simp [rel] <;> grind
  le_antisymm := by rintro (_|_) (_|_) <;> simp [rel] <;> grind

theorem card_node [Fintype V] :
    Fintype.card (Node R S) = S.card + Fintype.card V := by
  rw [← Fintype.card_congr (nodes R S), Fintype.card_sum, Fintype.card_coe]

def deleteEdge [DecidableEq E] (a : S) :
    Node R (S.erase a.val) ≃o {x : Node R S // x ≠ edge a} where
  toFun
    | edge b => ⟨edge ⟨b.val, (Finset.mem_erase.mp b.property).2⟩,
      fun h => (Finset.mem_erase.mp b.property).1 (congrArg Subtype.val (edge.inj h))⟩
    | vertex v => ⟨vertex v, by simp⟩
  invFun
    | ⟨edge b, h⟩ => edge ⟨b.val, Finset.mem_erase.mpr
      ⟨fun he => h (congrArg edge (Subtype.ext he)), b.property⟩⟩
    | ⟨vertex v, _⟩ => vertex v
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by rintro ⟨(_|_), _⟩ <;> rfl
  map_rel_iff' := by
    rintro (a|a) (b|b)
    · change (⟨a.val, _⟩ : S) = ⟨b.val, _⟩ ↔ a = b
      rw [Subtype.ext_iff, Subtype.ext_iff]
    all_goals rfl

variable [Fintype V]

def covered : Finset V := Finset.univ.filter (fun v => ∃ e ∈ S, R e v)

private theorem split_last (hS : S.Nonempty) :
    linearExtensionCount (Node R S) =
      (∑ a : S, linearExtensionCount {x : Node R S // x ≠ edge a}) +
      ∑ v ∈ (covered R S)ᶜ, linearExtensionCount {x : Node R S // x ≠ vertex v} := by
  obtain ⟨e, he⟩ := hS
  let : Nonempty (Node R S) := ⟨edge ⟨e, he⟩⟩
  have hm : {u : Node R S | IsMax u}.toFinite.toFinset =
      Finset.univ.filter (fun u : Node R S => IsMax u) := by ext; simp
  rw [linearExtensionCount_eq_sum_isMax, hm, Finset.sum_filter,
    ← Equiv.sum_comp (nodes R S), Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro a _
    change (if IsMax (edge a : Node R S) then _ else _) = _
    rw [ite_eq_left]
    · rfl
    rintro (b|v) h
    · exact Eq.symm (show a = b from h)
    · exact False.elim h
  · rw [show (covered R S)ᶜ = Finset.univ.filter (fun v => ¬ ∃ e ∈ S, R e v) by
      ext; simp [covered], Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    have hv : IsMax (vertex v : Node R S) ↔ ¬ ∃ e ∈ S, R e v := by
      constructor
      · rintro h ⟨a,ha,hv⟩
        exact h (b := edge ⟨a,ha⟩) hv
      · intro h
        rintro (a|w) hw
        · exact False.elim (h ⟨a.val,a.property,hw⟩)
        · exact Eq.symm (show v = w from hw)
    simp only [nodes, Equiv.coe_fn_mk, Sum.elim_inr, hv]

theorem count_step [DecidableEq E] (hS : S.Nonempty) :
    (S.card + (covered R S).card) * linearExtensionCount (Node R S) =
      (S.card + Fintype.card V) * ∑ e ∈ S, linearExtensionCount (Node R (S.erase e)) := by
  let N := S.card + Fintype.card V
  let L := linearExtensionCount (Node R S)
  have h1 : N * L = N * ∑ e ∈ S, linearExtensionCount (Node R (S.erase e)) +
      ((covered R S)ᶜ).card * L := by
    unfold L
    conv => lhs; rhs; rw [split_last R S hS]
    rw [mul_add]
    congr 1
    · congr 1
      rw [Finset.sum_subtype S (p := fun e => e ∈ S) (fun _ => Iff.rfl)]
      exact Finset.sum_congr rfl fun e _ => (deleteEdge R S e).linearExtensionCount_eq.symm
    · rw [Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro v hv
      have h : ¬ ∃ e ∈ S, R e v := by simpa [covered] using hv
      rw [isolate (vertex v : Node R S) ?_ ?_, card_node]
      · rintro (a|b) hb
        · exact False.elim hb
        · exact congrArg vertex (show b = v from hb)
      · rintro (a|b) hb
        · exact False.elim (h ⟨a.val,a.property,hb⟩)
        · exact congrArg vertex (show v = b from hb).symm
  have h2 : N = (S.card + (covered R S).card) + ((covered R S)ᶜ).card := by
    rw [add_assoc, Finset.card_add_card_compl]
  conv at h1 => lhs; lhs; rw [h2]
  rw [add_mul] at h1
  exact Nat.add_right_cancel h1

/-- Replace every lower vertex by t independent copies, with the same incident edges. -/
def copies (t : ℕ) (e : E) (v : V × Fin t) : Prop := R e v.1

def W (t : ℕ) : ℚ :=
  (linearExtensionCount (Node (copies R t) S) : ℚ) /
    (S.card + Fintype.card V * t).factorial

theorem covered_copies (t : ℕ) :
    (covered (copies R t) S).card = (covered R S).card * t := by
  have h : covered (copies R t) S = (covered R S) ×ˢ (Finset.univ : Finset (Fin t)) := by
    ext v; simp only [covered, copies, Finset.mem_filter, Finset.mem_univ, Finset.mem_product, true_and, and_true]
    exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  simp [h]

theorem W_empty (t : ℕ) : W R ∅ t = 1 := by
  have h : linearExtensionCount (Node (copies R t) ∅) =
      (Nat.card (Node (copies R t) ∅)).factorial := by
    apply (linearExtensionCount_eq_factorial_iff _).mpr
    rintro (a|x) (b|y) h
    · exact congrArg edge (show a = b from h)
    · exact False.elim h
    · exact False.elim (Finset.notMem_empty _ b.property)
    · exact congrArg vertex (show x = y from h)
  unfold W
  rw [h, Nat.card_eq_fintype_card, card_node, Fintype.card_prod, Fintype.card_fin]
  exact div_self (by positivity)

theorem W_step [DecidableEq E] (hS : S.Nonempty) (t : ℕ) :
    ((S.card : ℚ) + (covered R S).card * t) * W R S t =
      ∑ e ∈ S, W R (S.erase e) t := by
  have h := count_step (copies R t) S hS
  rw [covered_copies, Fintype.card_prod, Fintype.card_fin] at h
  let n := S.card + Fintype.card V * t
  have hs := Finset.card_pos.mpr hS
  have hn : 0 < n := by unfold n; omega
  have hf : n.factorial = n * (n-1).factorial := by
    conv => lhs; rw [← Nat.sub_add_cancel hn, Nat.factorial_succ, Nat.sub_add_cancel hn]
  have he : ∑ e ∈ S, W R (S.erase e) t =
      (↑(∑ e ∈ S, linearExtensionCount (Node (copies R t) (S.erase e))) : ℚ) /
        (n-1).factorial := by
    rw [Nat.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e he
    unfold W n
    rw [Finset.card_erase_of_mem he, show S.card - 1 + Fintype.card V * t =
      S.card + Fintype.card V * t - 1 by omega]
  rw [he, W, ← mul_div_assoc]
  change _ / (n.factorial : ℚ) = _
  rw [hf, Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_mul, h, Nat.cast_mul]
  exact mul_div_mul_left _ _ (by exact_mod_cast hn.ne')

end ChanPak.Counting
