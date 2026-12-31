module

public import AlonThree.Padding
public import AlonThree.Finish
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Padding a balanced coloring to a prescribed order

Give the new vertices colors cyclically, then relabel the disjoint sum by
the target finite type. The old optimum strictly exceeds every padded
color class, so it remains optimal and the erasure estimate transfers.
-/

namespace AlonThree
open Finset

private def cycleColor {m : ℕ} (i : Fin m) : Fin 3 :=
  ⟨i.val % 3,Nat.mod_lt _ (by decide)⟩

private theorem cycle_bound (m : ℕ) (a : Fin 3) :
    (univ.filter fun i : Fin m => cycleColor i = a).card ≤ (m+2)/3 := by
  let f (i : Fin m) : Fin ((m+2)/3) := ⟨i.val / 3,by omega⟩
  have h : Set.InjOn f (↑(univ.filter fun i : Fin m => cycleColor i = a)) := by
    intro i hi j hj eq
    have h₁ : i.val % 3 = j.val % 3 :=
      congrArg Fin.val (((mem_filter.mp hi).2).trans (mem_filter.mp hj).2.symm)
    have h₂ : i.val / 3 = j.val / 3 := congrArg Fin.val eq
    exact Fin.ext (by omega)
  simpa using card_le_card_of_injOn (t := univ) f (fun _ _ => mem_univ _) h

variable {V : Type} [Fintype V] (col : V → Fin 3)
  (balanced : ∀ a b, (univ.filter fun v => col v = a).card =
    (univ.filter fun v => col v = b).card)

include balanced in
theorem balanced_card (a : Fin 3) :
    Fintype.card V = 3 * (univ.filter fun v => col v = a).card := by
  rw [← card_univ, card_eq_sum_card_fiberwise
    (show ((univ : Finset V) : Set V).MapsTo col (univ : Finset (Fin 3)) from fun _ _ => mem_univ _)]
  conv_lhs => arg 2; ext b; rw [balanced b a]
  simp

include balanced in
/-- The embedding preserves every old color and keeps each final color
class at most the ceiling of one third of the target order. -/
theorem balanced_embedding {n : ℕ} (size : Fintype.card V ≤ n) :
    ∃ (e : V ↪ Fin n) (c : Fin n → Fin 3), (∀ v, c (e v) = col v) ∧
      ∀ a, (univ.filter fun i => c i = a).card ≤ (n+2)/3 := by
  let m := n - Fintype.card V
  let f : V ⊕ Fin m ≃ Fin n :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sum,Fintype.card_fin]; omega)
  let c := fun i => Sum.elim col cycleColor (f.symm i)
  refine ⟨⟨fun v => f (.inl v),fun _ _ h => Sum.inl.inj (f.injective h)⟩,c,?_,?_⟩
  · intro v
    change c (f (.inl v)) = _
    simp [c]
  intro a
  let T := (univ.filter fun v => col v = a).disjSum
    (univ.filter fun i : Fin m => cycleColor i = a)
  have eq : (univ.filter fun i => c i = a) = T.map f.toEmbedding := by
    ext i
    obtain ⟨z,rfl⟩ := f.surjective i
    change f z ∈ _ ↔ f.toEmbedding z ∈ T.map f.toEmbedding
    rw [mem_map']
    cases z <;> simp [T,c]
  rw [eq,card_map]
  unfold T
  rw [card_disjSum]
  have h₁ := balanced_card col balanced a
  have h₂ := cycle_bound m a
  omega

variable [DecidableEq V] {p a c : ℝ}

include balanced in
theorem pad_to_order (G : SimpleGraph V)
    (proper : ∀ ⦃x y⦄, G.Adj x y → col x ≠ col y)
    {n : ℕ} (size : Fintype.card V ≤ n) (upper : n ≤ 2 * Fintype.card V)
    (gap : (n+2)/3 < G.indepNum) (density : c * n < (G.indepNum : ℝ))
    (hp : 0 < p) (hp' : p ≤ 1) (ha : 0 ≤ a) (b : ErasureBound G p a) :
    ∃ G' : SimpleGraph (Fin n), G'.Colorable 3 ∧ c * n < (G'.indepNum : ℝ) ∧
      Nonempty (ErasureBound G' p (a / 2)) := by
  obtain ⟨J,hJ⟩ := G.exists_isNIndepSet_indepNum
  have : Nonempty V := Fintype.card_pos_iff.mp
    (lt_of_lt_of_le (by rw [hJ.card_eq]; omega : 0 < J.card) (card_le_univ _))
  obtain ⟨e,f,agree,bd⟩ := balanced_embedding col balanced size
  have hproper : ∀ ⦃x y⦄, G.Adj x y → f (e x) ≠ f (e y) := by
    intro x y h
    rw [agree,agree]
    exact proper h
  have small := fun i => (bd i).trans_lt gap
  refine ⟨pad G e f,pad_colorable G e f,?_,pad_erasure G e f hproper small hp hp' ha
    (by simpa using upper) b⟩
  rwa [pad_indepNum G e f hproper small]

/-- Approximate orders are enough. The two rates must be independent of
the target order and are fixed before its cutoff. -/
theorem construction_of_balanced (c p a : ℝ) (hp : 0 < p) (hp' : p < 1) (ha : 0 < a)
    (N : ℕ) (h : ∀ n : ℕ, N ≤ n →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (col : V → Fin 3),
        (∀ ⦃x y⦄, G.Adj x y → col x ≠ col y) ∧
        (∀ i j, (univ.filter fun v => col v = i).card = (univ.filter fun v => col v = j).card) ∧
        Fintype.card V ≤ n ∧ n ≤ 2 * Fintype.card V ∧ (n+2)/3 < G.indepNum ∧
        c * n < (G.indepNum : ℝ) ∧ Nonempty (ErasureBound G p a)) : Construction c := by
  refine ⟨p,a/2,hp,hp',by positivity,N,?_⟩
  intro n hn
  obtain ⟨V,fi,de,G,f,proper,bal,lo,hi,gap,dens,⟨b⟩⟩ := h n hn
  exact pad_to_order f bal G proper lo hi gap dens hp hp'.le ha.le b


open Filter

/-- If a density margin is given relative to the unpadded order, it
suffices for the order deficit to be at most a fixed small fraction of
the target. This absorbs rounding in the final color classes. -/
theorem construction_of_margin (c d ε p a : ℝ) (hd : 0 < d) (hε : ε ≤ 1/2)
    (margin : max c (1/3) < d * (1-ε))
    (hp : 0 < p) (hp' : p < 1) (ha : 0 < a)
    (h : ∀ᶠ n : ℕ in atTop,
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (col : V → Fin 3),
        (∀ ⦃x y⦄, G.Adj x y → col x ≠ col y) ∧
        (∀ i j, (univ.filter fun v => col v = i).card = (univ.filter fun v => col v = j).card) ∧
        Fintype.card V ≤ n ∧ (1-ε) * n ≤ (Fintype.card V : ℝ) ∧
        d * Fintype.card V < (G.indepNum : ℝ) ∧ Nonempty (ErasureBound G p a)) :
    Construction c := by
  obtain ⟨hc,ht⟩ := max_lt_iff.mp margin
  obtain ⟨m,hm⟩ := exists_nat_gt (1 / (d * (1-ε) - 1/3))
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine construction_of_balanced c p a hp hp' ha (max m N) ?_
  intro n hn
  obtain ⟨V,fi,de,G,f,proper,bal,lo,size,density,b⟩ := hN n (le_of_max_le_right hn)
  have large : 1 < (n : ℝ) * (d * (1-ε) - 1/3) :=
    (div_lt_iff₀ (sub_pos.mpr ht)).mp
      (hm.trans_le (by exact_mod_cast (le_of_max_le_left hn)))
  have hα : d * (1-ε) * n < (G.indepNum : ℝ) := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left size hd.le).trans_lt density
  refine ⟨V,fi,de,G,f,proper,bal,lo,?_,?_,
    (mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg n)).trans_lt hα,b⟩
  · have ht' : (n : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by
      linarith [mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg n)]
    exact_mod_cast ht'
  · have hnat : n + 2 < 3 * G.indepNum := by
      have hreal : (n : ℝ) + 2 < 3 * (G.indepNum : ℝ) := by linarith
      exact_mod_cast hreal
    omega

end AlonThree
