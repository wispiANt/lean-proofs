module

public import Myers.Base
public import Myers.Supports

@[expose] public section

open Finset
namespace Myers
open Sampling
variable {n : ℕ}

def fam (r : Fin n → Fin n → Prop) [DecidableRel r] (j : ℕ) :=
  (powersetCard (j+1) univ).filter (chain r)

theorem tot_on (r : Fin n → Fin n → Prop) [DecidableRel r] [IsTrans (Fin n) r]
    (hlt : ∀ x y, r x y → x < y) (j : ℕ) (W : Finset (Fin n)) :
    tot r j W = #{s ∈ fam r j | s ⊆ W} := by
  have hf : {s ∈ fam r j | s ⊆ W} = (powersetCard (j+1) W).filter (chain r) := by
    ext s; simp [fam, and_comm, and_assoc]
  rw [hf]
  let f := W.orderEmbOfFin rfl
  let t := fun x y => r (f x) (f y)
  let : DecidableRel t := fun x y => inferInstanceAs (Decidable (r (f x) (f y)))
  let : IsTrans _ t := ⟨fun _ _ _ h g => _root_.trans (r := r) h g⟩
  have ht : ∀ x y, t x y → x < y := fun x y h => f.lt_iff_lt.mp (hlt _ _ h)
  have he : univ.map f.toEmbedding = W := W.map_orderEmbOfFin_univ rfl
  conv_lhs => rw [← he, tot_map r t _ (fun _ _ => Iff.rfl), tot_card t ht]
  conv_rhs => rw [← he, powersetCard_map, filter_map, card_map]
  congr 1
  ext s
  simp [chain, t, f.lt_iff_lt]

theorem delete_sum (r : Fin n → Fin n → Prop) [DecidableRel r] [IsTrans (Fin n) r]
    (hlt : ∀ x y, r x y → x < y) (j : ℕ) :
    ∑ v, tot r j (univ.erase v) = (n-(j+1))*tot r j univ := by
  simp only [tot_on r hlt, subset_univ, filter_true]
  simp only [card_filter]
  rw [sum_comm]
  have h (s : Finset (Fin n)) (hs : s ∈ fam r j) :
      (∑ v, if s ⊆ univ.erase v then 1 else 0 : ℕ) = n-(j+1) := by
    have hc := (mem_powersetCard.mp (mem_filter.mp hs).1).2
    rw [← card_filter]
    have he : univ.filter (fun v => s ⊆ univ.erase v) = sᶜ := by
      ext v; simp [subset_iff]
    rw [he, card_compl, Fintype.card_fin, hc]
  rw [sum_congr rfl h, sum_const, smul_eq_mul, mul_comm]
end Myers
