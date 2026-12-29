module

public import Myers.Supports
public import Myers.FourPoint

@[expose] public section

namespace Myers.Sampling
open Finset
variable {n k : ℕ} (π : Equiv.Perm (Fin n))

theorem colour_sym (x y : Fin n) : colour π x y = colour π y x := by
  have := π.injective
  unfold colour
  grind

def sameColour (r : Fin n → Fin n → Bool) (b : Bool) (v : Fin k → Fin n) :=
  ∀ i j, i < j → r (v i) (v j) = b

instance (r : Fin n → Fin n → Bool) (b : Bool) (v : Fin k → Fin n) :
    Decidable (sameColour r b v) := by unfold sameColour; infer_instance

theorem same_iff (v : Fin k → Fin n) (b : Bool) :
    sameColour (colour π) b v ↔
      chain (if b then Red π else Blue π) (univ.image v) ∧
      (b = true ∨ #(univ.image v) = k) := by
  have eq : #(univ.image v) = k ↔ Function.Injective v := by
    simpa [Set.injOn_univ] using (card_image_iff (s := univ) (f := v))
  rw [eq]
  have hcol (x y : Fin n) (h : x < y) :
      colour π x y = b ↔ (if b then Red π else Blue π) x y := by
    have := π.injective.ne h.ne
    cases b <;> simp [colour, Red, Blue, h]; grind
  constructor
  · intro H
    have h (i j : Fin k) (hij : i ≠ j) : colour π (v i) (v j) = b := by
      rcases lt_or_gt_of_ne hij with hi|hi
      · exact H i j hi
      · rw [colour_sym]; exact H j i hi
    constructor
    · intro x hx y hy hxy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy
      exact (hcol _ _ hxy).mp (h i j (by grind))
    · by_cases hb : b = true
      · exact Or.inl hb
      right
      intro i j he
      by_contra hne
      have hh := h i j hne
      simp [he, colour] at hh
      grind
  · rintro ⟨hc, he⟩ i j hij
    have hm (l) := mem_image_of_mem v (mem_univ l)
    rcases lt_trichotomy (v i) (v j) with hl|hl|hl
    · exact (hcol _ _ hl).mpr (hc _ (hm i) _ (hm j) hl)
    · have hb := he.resolve_right (fun hf => hij.ne (hf hl))
      simp [hb, hl, colour]
    · rw [colour_sym]; exact (hcol _ _ hl).mpr (hc _ (hm j) _ (hm i) hl)

def mass (r : Fin n → Fin n → Bool) (k : ℕ) (b : Bool) : ℤ :=
  ∑ v : Fin k → Fin n, if sameColour r b v then 1 else 0

theorem red_mass (hk : 0 < k) :
    mass (colour π) k true = ∑ i ∈ range k, (tot (Red π) i univ : ℤ) * onto k (i+1) := by
  simpa [mass, weight, same_iff] using
    support_sum (Red π) (fun _ _ h => h.1) (fun _ => 1) hk

theorem blue_mass (hk : 0 < k) :
    mass (colour π) k false = (tot (Blue π) (k-1) univ : ℤ) * onto k k := by
  have h := support_sum (Blue π) (fun _ _ h => h.1) (fun m => if m = k then 1 else 0) hk
  rw [sum_eq_single_of_mem (k-1) (mem_range.mpr (by omega)) (by
    intro i _ hi
    simp [show i + 1 ≠ k by omega])] at h
  simpa [mass, weight, same_iff, ite_and, Nat.sub_add_cancel hk] using h

variable (r : Fin n → Fin n → Bool)

theorem pairSum_eq  :
    pairSum r  = mass r 2 true := by
  unfold pairSum mass
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun x => ![x.1,x.2],
    fun v => (v 0,v 1), fun x => rfl, fun v => ?_⟩ _ _ ?_
  · funext i; fin_cases i <;> rfl
  · rintro ⟨a,b⟩
    change edge (r a b) = if sameColour r true ![a,b] then 1 else 0
    simp [sameColour, Fin.forall_fin_succ, edge]

theorem tripleSum_eq (t : Bool) :
    tripleSum r t = mass r 3 t := by
  unfold tripleSum mass
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun x => ![x.1,x.2.1,x.2.2],
    fun v => (v 0,v 1,v 2), fun x => rfl, fun v => ?_⟩ _ _ ?_
  · funext i; fin_cases i <;> rfl
  · rintro ⟨a,b,c⟩
    change tri t (r a b) (r a c) (r b c) = if sameColour r t ![a,b,c] then 1 else 0
    simp [sameColour, Fin.forall_fin_succ, tri, and_assoc]

theorem quadSum_eq (t : Bool) :
    quadSum r t = mass r 4 t := by
  unfold quadSum mass
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun x => ![x.1,x.2.1,x.2.2.1,x.2.2.2],
    fun v => (v 0,v 1,v 2,v 3), fun x => rfl, fun v => ?_⟩ _ _ ?_
  · funext i; fin_cases i <;> rfl
  · rintro ⟨a,b,c,d⟩
    change quad t (r a b) (r a c) (r a d) (r b c) (r b d) (r c d) = if sameColour r t ![a,b,c,d] then 1 else 0
    simp [sameColour, Fin.forall_fin_succ, quad, and_assoc]


theorem loops :
    quadSum (colour π) true + quadSum (colour π) false + 11 * pairSum (colour π) =
    24 * (monoCount π 4 : ℤ) + 6 * tripleSum (colour π) true + 6 * n := by
  obtain ⟨h21,h22,h31,h32,h33,h41,h42,h43,h44⟩ := onto_table
  have h0 : tot (Red π) 0 univ = n := by simp [tot, ch]
  rw [← mono_eq π 3 (by decide), mono, pairSum_eq, tripleSum_eq, quadSum_eq, quadSum_eq,
    red_mass π (by decide), blue_mass π (by decide), red_mass π (by decide), red_mass π (by decide)]
  simp [sum_range_succ, h21,h22,h31,h32,h33,h41,h42,h43,h44,h0]
  ring
end Myers.Sampling
