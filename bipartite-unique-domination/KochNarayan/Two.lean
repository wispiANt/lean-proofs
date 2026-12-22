module

public import KochNarayan.Maximum

@[expose] public section

/-! Independent sufficiency check for the exceptional two-center patterns. -/
namespace KN.Two
open Finset
open scoped Classical
noncomputable section
variable {P Q : Type} [Fintype P] [Fintype Q]

abbrev V (P Q : Type) := Option P ⊕ Option Q
def D : Finset (V P Q) := {.inl none,.inr none}

variable (e : Prop) (R : P → Q → Prop)

/-- R records the *missing* edges. The two none vertices are the centers. -/
def cross : Option P → Option Q → Prop
  | none,none => e
  | some x,some y => ¬ R x y
  | _,_ => True

def adj : V P Q → V P Q → Prop
  | .inl x,.inr y => cross e R x y
  | .inr y,.inl x => cross e R x y
  | _,_ => False

structure Valid : Prop where
  left : e → ∀ x, ∃ y, R x y
  right : ∀ y, ∃ x, R x y
  pair : ∀ x y, (∀ z, R z y → z = x) → ∃ w, R x w ∧ w ≠ y

lemma small (p : 2 ≤ Fintype.card P) (q : 2 ≤ Fintype.card Q)
    (h : Valid e R) (S : Finset (V P Q)) (d : Perfect.Dom (adj e R) S)
    (s : S.card ≤ (D : Finset (V P Q)).card) : S = D := by
  have b : S.card ≤ 2 := by simpa [D] using s
  have l : ∃ x, Sum.inl x ∈ S := by
    by_contra! n
    have sub : (univ : Finset (Option Q)).image Sum.inr ⊆ S := by
      intro z hz
      obtain ⟨y,_,rfl⟩ := mem_image.mp hz
      obtain ⟨u,hu,g⟩ := d (.inr y)
      cases u with
      | inl x => exact (n x hu).elim
      | inr t => exact (g.resolve_right (by simp [adj])).symm ▸ hu
    have t := card_le_card sub
    rw [card_image_of_injective _ Sum.inr_injective,card_univ,Fintype.card_option] at t
    omega
  have r : ∃ y, Sum.inr y ∈ S := by
    by_contra! n
    have sub : (univ : Finset (Option P)).image Sum.inl ⊆ S := by
      intro z hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      obtain ⟨u,hu,g⟩ := d (.inl x)
      cases u with
      | inr y => exact (n y hu).elim
      | inl t => exact (g.resolve_right (by simp [adj])).symm ▸ hu
    have t := card_le_card sub
    rw [card_image_of_injective _ Sum.inl_injective,card_univ,Fintype.card_option] at t
    omega
  obtain ⟨x,hx⟩ := l
  obtain ⟨y,hy⟩ := r
  have eq : S = {.inl x,.inr y} := by
    symm
    apply eq_of_subset_of_card_le
    · intro z hz; simp at hz; grind
    simpa using b
  rw [eq] at d ⊢
  have a : ∀ z, z = x ∨ cross e R z y := by
    intro z
    simpa [adj] using d (.inl z)
  have c : ∀ w, w = y ∨ cross e R x w := by
    intro w
    simpa [adj,or_comm] using d (.inr w)
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some y =>
      obtain ⟨u,hu⟩ := h.right y
      simpa [cross,hu] using a (some u)
  | some x =>
    cases y with
    | none =>
      have g : e := by simpa [cross] using a none
      obtain ⟨v,hv⟩ := h.left g x
      simpa [cross,hv] using c (some v)
    | some y =>
      obtain ⟨v,hv,n⟩ := h.pair x y (fun z hz => by simpa [cross,hz] using a (some z))
      simpa [cross,hv,n] using c (some v)

def graph (p : 2 ≤ Fintype.card P) (q : 2 ≤ Fintype.card Q)
    (h : Valid e R) : Net (V P Q) where
  G := adj e R
  col := Sum.elim (fun _ => false) (fun _ => true)
  D := D
  sym := by rintro (x|x) (y|y) <;> simp [adj]
  bip := by rintro (x|x) (y|y) <;> simp [adj]
  live := by
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card P by omega)
    obtain ⟨y⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Q by omega)
    rintro ((_ | u) | (_ | v))
    · exact ⟨.inr (some y),trivial⟩
    · exact ⟨.inr none,trivial⟩
    · exact ⟨.inl (some x),trivial⟩
    exact ⟨.inl none,trivial⟩
  dom := by
    rintro ((_ | u) | (_ | v)) <;> simp [D,adj,cross]
  uniq := small e R p q h

lemma edges (p : 2 ≤ Fintype.card P) (q : 2 ≤ Fintype.card Q) (h : Valid e R) :
    (graph e R p q h).edges + (∑ x, ∑ y, bit (R x y)) =
    Fintype.card P + (Fintype.card Q : ℤ) + Fintype.card P*(Fintype.card Q : ℤ) + bit e := by
  have t : (∑ x, ∑ y, bit (¬R x y)) + (∑ x, ∑ y, bit (R x y)) =
      Fintype.card P*(Fintype.card Q : ℤ) := by
    have a : ∀ p : Prop, bit (¬p) + bit p = 1 := by
      intro z; by_cases e : z <;> simp [bit,e]
    simp_rw [← sum_add_distrib,a,mass,card_univ,mul_one]
  unfold Net.edges
  simp only [graph,Fintype.sum_sum_type,Fintype.sum_option,Sum.elim_inl,Sum.elim_inr,adj,cross,
    true_and,Bool.false_eq_true,Bool.true_eq_false,false_and,yes trivial,no not_false,
    sum_const_zero,add_zero,mass,card_univ,mul_one,sum_add_distrib]
  linarith

omit [Fintype P] [Fintype Q] in
lemma mapValid (f : Q → P) (fibers : ∀ y, ∃ w, f w = f y ∧ w ≠ y) :
    Valid False (fun x y => x = f y) where
  left := False.elim
  right y := ⟨f y,rfl⟩
  pair x y h := by
    obtain ⟨w,hw,n⟩ := fibers y
    exact ⟨w,((hw.trans (h _ rfl))).symm,n⟩

theorem mapEdges (p : 2 ≤ Fintype.card P) (q : 2 ≤ Fintype.card Q) (f : Q → P)
    (fibers : ∀ y, ∃ w, f w = f y ∧ w ≠ y) :
    (graph _ _ p q (mapValid f fibers)).edges =
      Fintype.card P + (Fintype.card Q : ℤ) + Fintype.card P*(Fintype.card Q : ℤ) - Fintype.card Q := by
  have t := edges _ _ p q (mapValid f fibers)
  rw [sum_comm] at t
  simp [bit] at t
  linarith

def starMiss (x y : Fin 3) := ¬ (x = 0 ↔ y = 0)

lemma starValid : Valid True starMiss := by
  constructor <;> unfold starMiss <;> decide

theorem starEdges :
    (graph True starMiss (by decide) (by decide) starValid).edges = 12 := by
  have e := edges True starMiss (by decide) (by decide) starValid
  have t : (∑ x, ∑ y, bit (starMiss x y)) = 4 := by
    have all : (univ : Finset (Fin 3)) = {0,1,2} := by decide
    have s : ∀ f : Fin 3 → ℤ, (∑ i, f i) = f 0 + (f 1 + f 2) := by
      intro f; rw [all,sum_insert (by decide),sum_insert (by decide),sum_singleton]
    simp_rw [s]
    norm_num [starMiss,bit,show (2:Fin 3) ≠ 0 by decide]
  rw [t] at e
  norm_num [bit] at e
  omega

end
end KN.Two
