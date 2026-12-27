module

public import PachTardos.Two

@[expose] public section
noncomputable section
namespace PT.W
open Finset
variable {n t m : ℕ} {b : Sizes n} {x y z : Word b} {A B : Row b}
  {i : Fin n} {a : Fin (b i)} {I : Finset (Fin n)}

def same (x z : Word b) := univ.filter fun i => x i = z i
@[simp] lemma mem_same : i ∈ same x z ↔ x i = z i := by simp [same]

def lift (z : Word b) (D : Family n) : Row b := univ.filter fun x => same x z ∈ D
@[simp] lemma mem_lift {D : Family n} : x ∈ lift z D ↔ same x z ∈ D := by simp [lift]

lemma card_lift (hb : ∀ i, 2 ≤ b i) (z : Word b) (D : Family n) :
    ((lift z D).card : ℝ) = Q b * mass (prob b) D := by
  have hm : Set.MapsTo (fun x => same x z) ↑(lift z D) ↑D := fun _ hx => mem_lift.mp hx
  rw [card_eq_sum_card_fiberwise hm,mass,mul_sum]
  push_cast
  refine sum_congr rfl fun E he => ?_
  let T := fun i => if i ∈ E then {z i} else univ.erase (z i)
  have hf : {x ∈ lift z D | same x z = E} = Fintype.piFinset T := by
    ext x
    simp only [mem_filter,mem_lift,Fintype.mem_piFinset]
    constructor
    · rintro ⟨_,h⟩ i
      have h' : x i = z i ↔ i ∈ E := by rw [← h,mem_same]
      by_cases hi : i ∈ E <;> simp [T,hi,h']
    · intro h
      have heq : same x z = E := by
        ext i
        specialize h i
        by_cases hi : i ∈ E <;> simp [T,hi] at h ⊢ <;> exact h
      exact ⟨heq.symm ▸ he,heq⟩
  rw [hf,Fintype.card_piFinset,Nat.cast_prod,Q,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hi := hb i
  have hn : (b i : ℝ) ≠ 0 := by exact_mod_cast (show b i ≠ 0 by omega)
  by_cases h : i ∈ E
  · simp [T,h,prob,hn]
  · simp [T,h,prob,card_erase_of_mem,Nat.cast_sub (show 1 ≤ b i by omega)]
    field_simp

lemma lift_agree {C D : Family n} (h : cross t C D) (z : Word b) :
    agree t (lift z C) (lift z D) := by
  intro x hx y hy
  refine (h _ (mem_lift.mp hx) _ (mem_lift.mp hy)).trans (card_le_card ?_)
  intro j hj
  simp only [mem_inter,mem_same] at hj
  exact mem_same.mpr (hj.1.trans hj.2.symm)

lemma ball_eq (I : Finset (Fin n)) (z : Word b) (r : ℕ) :
    ball I z r = lift z (cut I r) := by
  ext x
  have h : I \ same x z = I.filter fun i => x i ≠ z i := by ext; simp
  simp [ball,cut,dist,h]

lemma q_pos (hb : ∀ i, 2 ≤ b i) : 0 < Q b :=
  prod_pos fun i _ => by exact_mod_cast (show 0 < b i from lt_of_lt_of_le (by decide) (hb i))

def center (hb : ∀ i, 2 ≤ b i) : Word b := fun i => ⟨0,lt_of_lt_of_le (by decide) (hb i)⟩

lemma ball_pair (hb : valid b) (ht : t ≤ m) (hm : m ≤ n) (hI : best (prob b) I m)
    (z : Word b) :
    agree t (ball I z (lo t m)) (ball I z (hi t m)) ∧
    ((ball I z (lo t m)).card : ℝ) * (ball I z (hi t m)).card = Q b ^ 2 * P (prob b) t m := by
  obtain ⟨hc,he⟩ := model_value (prob_capped hb).1 ht hm hI (.inl ⟨rfl,rfl⟩)
  rw [ball_eq,ball_eq,card_lift hb.2,card_lift hb.2,← he]
  exact ⟨lift_agree hc z,by ring⟩
end PT.W
