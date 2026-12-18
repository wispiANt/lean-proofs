module
public import EK.Pattern
public import EK.SliceLimit
@[expose] public section

open Finset
namespace EK.SliceProof

/-- Pay for one family of covers, reserving one fifth of the overall budget. -/
private theorem pay {α I : Type} [DecidableEq α] {L r p q N : ℕ}
    (hp : 20*L*r^61 ≤ 2^(r/200)) (hq : r/200 + p ≤ q)
    (s : Finset I) (f : I → Finset α)
    (hc : s.card ≤ 2^p * r^61) (h : ∀ i, 2^q * (f i).card ≤ 2*N) :
    5*L * (s.biUnion f).card ≤ N := by
  have hu := union_budget s f (2^q) (2*N) (fun i _ => h i)
  have hm : 10 * L * s.card ≤ 2^q := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_right L (by decide : 10 ≤ 20)) hc).trans ?_
    rw [Nat.mul_left_comm, Nat.mul_comm (2^p)]
    exact (Nat.mul_le_mul_right _ hp).trans (by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) hq)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) (n := q))
  calc
    _ = 5*L * (2^q * (s.biUnion f).card) := by ac_rfl
    _ ≤ 5*L * (s.card * (2*N)) := Nat.mul_le_mul_left _ hu
    _ = (10*L*s.card)*N := by rw [show 10 = (5:ℕ)*2 by decide]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ hm

private theorem pair_size {r p : ℕ} (hr : 0 < r) (s : Finset (Finset (Fin r)))
    (h : s.card ≤ 2^p) :
    (s ×ˢ (univ : Finset (Fin r × Fin r))).card ≤ 2^p * r^61 := by
  rw [card_product,card_univ,Fintype.card_prod,Fintype.card_fin,← pow_two]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_right hr (by decide))

/-- Sum the five kinds of exceptional samples. The first and third use
restricted pattern counts. The second has only a sixty-element index set
in addition to its pattern and one distinguished coordinate. -/
theorem assemble {r L N : ℕ} {α : Type} [DecidableEq α] (A : Finset α)
    (hr : 1000000000000000 ≤ r) (hp : 20*L*r^61 ≤ 2^(r/200))
    (a : (Finset (Fin r) × Fin r × Fin r) → Finset α)
    (b : (Finset (Fin r) × Fin r × Finset (Fin r)) → Finset α)
    (c : (Finset (Fin r) × Fin r × Fin r) → Finset α)
    (d : (Finset (Fin r) × Fin r × Fin r × Fin r) → Finset α)
    (e : (Finset (Fin r) × Fin r × Fin r × Finset (Fin r)) → Finset α)
    (ha : ∀ x, 2^(r/30)*(a x).card ≤ 2*N)
    (hb : ∀ x, 2^(60*(r/30))*(b x).card ≤ 2*N)
    (hc : ∀ x, 2^(999*r/1000)*(c x).card ≤ 2*N)
    (hd : ∀ x, 2^(101*r/100)*(d x).card ≤ 2*N)
    (he : ∀ x, 2^(25*r/10)*(e x).card ≤ 2*N)
    (h : ∀ y ∈ A,
      (∃ (U : Finset (Fin r)) (j i : Fin r), 10000*U.card ≤ r ∧ y ∈ a (U,j,i)) ∨
      (∃ (U : Finset (Fin r)) (j : Fin r) (K : Finset (Fin r)), K.card = 60 ∧ y ∈ b (U,j,K)) ∨
      (∃ (U : Finset (Fin r)) (j i : Fin r), 5*U.card ≤ 2*r ∧ y ∈ c (U,j,i)) ∨
      (∃ x, y ∈ d x) ∨ (∃ x, y ∈ e x)) : L*A.card ≤ N := by
  let I := (univ.filter fun U : Finset (Fin r) => 10000 * U.card ≤ r) ×ˢ
    (univ : Finset (Fin r × Fin r))
  let J := (univ : Finset (Finset (Fin r))) ×ˢ
    ((univ : Finset (Fin r)) ×ˢ powersetCard 60 (univ : Finset (Fin r)))
  let K := (univ.filter fun U : Finset (Fin r) => 5 * U.card ≤ 2*r) ×ˢ
    (univ : Finset (Fin r × Fin r))
  have hpos : 0 < r := by omega
  have hI := pay hp (p := r/50) (q := r/30) (by omega) I a
    (pair_size hpos _ (pattern_small r (by omega))) ha
  have hJ : 5*L * (J.biUnion b).card ≤ N := by
    apply pay hp (p := r) (q := 60*(r/30)) (by omega) J b _ hb
    unfold J
    rw [card_product,card_product,card_powersetCard,card_univ,card_univ,Fintype.card_finset,
      Fintype.card_fin,pow_succ r 60,Nat.mul_comm (r^60)]
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    rw [Nat.choose_eq_descFactorial_div_factorial]
    exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow _ _)
  have hK := pay hp (p := 98*r/100) (q := 999*r/1000) (by omega) K c
    (pair_size hpos _ (pattern_mid r (by omega))) hc
  have hD : 5*L * (univ.biUnion d).card ≤ N := by
    apply pay hp (p := r) (q := 101*r/100) (by omega) univ d _ hd
    simp only [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_finset]
    rw [← pow_two,Nat.mul_comm r,← pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (by decide))
  have hE : 5*L * (univ.biUnion e).card ≤ N := by
    apply pay hp (p := r+r) (q := 25*r/10) (by omega) univ e _ he
    simp only [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_finset]
    rw [pow_add]
    calc
      _ = (2^r * 2^r) * (r*r) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (by
        rw [← pow_two]; exact Nat.pow_le_pow_right hpos (by decide))
  have hsub : A ⊆ (I.biUnion a ∪ J.biUnion b) ∪
      (K.biUnion c ∪ (univ.biUnion d ∪ univ.biUnion e)) := by
    intro y hy
    rcases h y hy with ⟨U,j,i,hU,hm⟩|⟨U,j,T,hT,hm⟩|⟨U,j,i,hU,hm⟩|⟨x,hx⟩|⟨x,hx⟩
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨(U,j,i),
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hU⟩,mem_univ _⟩,hm⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨(U,j,T),
        mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,
          mem_powersetCard.mpr ⟨subset_univ _,hT⟩⟩⟩,hm⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_biUnion.mpr ⟨(U,j,i),
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hU⟩,mem_univ _⟩,hm⟩))
    · exact mem_union_right _ (mem_union_right _
        (mem_union_left _ (mem_biUnion.mpr ⟨x,mem_univ _,hx⟩)))
    · exact mem_union_right _ (mem_union_right _
        (mem_union_right _ (mem_biUnion.mpr ⟨x,mem_univ _,hx⟩)))
  have ht := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))))
  have hmul := Nat.mul_le_mul_left (5*L) ht
  simp only [Nat.mul_add] at hmul
  simp only [Nat.mul_assoc 5 L] at hmul hI hJ hK hD hE
  omega

end EK.SliceProof
