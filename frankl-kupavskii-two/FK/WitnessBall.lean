module

public import FK.WitnessOverlap

@[expose] public section

open Finset UniformEMC
namespace FK.Witness

variable {n k : ℕ} {a b : Fin n} {F : Fam n}

/-- Two radius-three balls are smaller than the surplus forced by two witnesses. -/
private theorem growth (hk : 20 ≤ k) :
    16*k^8 < (k-1)*(2*k-1).choose (k-1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [Nat.choose]
  | succ k hk ih =>
    have g : (k+1)^8 ≤ 2*k^8 := by
      have z := Nat.pow_le_pow_left (show 20*(k+1) ≤ 21*k by omega) 8
      rw [mul_pow,mul_pow] at z
      omega
    have p : 2*(2*k-1).choose (k-1) ≤ (2*(k+1)-1).choose (k+1-1) := by
      rw [show 2*(k+1)-1=2*k+1 by omega, Nat.add_sub_cancel,
        show (2*k+1).choose k = (2*k+1).choose (k-1+1) by rw [Nat.sub_add_cancel (by omega)],
        Nat.choose_succ_succ']
      have q := Nat.choose_le_choose (k-1) (show 2*k-1 ≤ 2*k by omega)
      have w := Nat.choose_le_choose (k-1+1) (show 2*k-1 ≤ 2*k by omega)
      have e : (2*k-1).choose (k-1+1) = (2*k-1).choose (k-1) := by
        rw [show k-1+1=2*k-1-(k-1) by omega]
        exact Nat.choose_symm (by omega)
      omega
    calc
      _ ≤ 16*(2*k^8) := by gcongr
      _ < (k-1)*(2*(2*k-1).choose (k-1)) := by linarith
      _ ≤ _ := Nat.mul_le_mul (by omega) p

private theorem size_ball (hk : 20 ≤ k) (hn : n = 3*k+1) :
    (2*k-1)^2*(2*(k.choose 3*n.choose 3)) < (k-1)*(2*k-1).choose (k-1) := by
  have q (i : ℕ) : 6*i.choose 3 ≤ i^3 := by
    have e := Nat.descFactorial_le_pow i 3
    rw [Nat.descFactorial_eq_factorial_mul_choose] at e
    exact e
  have p : k.choose 3 * n.choose 3 ≤ 2*k^6 := by
    have z := Nat.mul_le_mul (q k) ((q n).trans (Nat.pow_le_pow_left
      (show n ≤ 4*k by omega) 3))
    linarith [Nat.zero_le (k^6)]
  refine lt_of_le_of_lt ?_ (growth hk)
  calc
    _ ≤ (2*k)^2*(2*(2*k^6)) := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
      (Nat.mul_le_mul_left 2 p)
    _ = _ := by ring

/-- Encode a nearby set by three deletions and three insertions, padding if needed. -/
private theorem ball (hk : 20 ≤ k) (hu : ∀ Y ∈ F, Y.card = k)
    {X : Finset (Fin n)} (hx : X ∈ F) :
    (F.filter (fun Y => (Y \ X).card < 4)).card ≤ k.choose 3*n.choose 3 := by
  let P := (X.powersetCard 3) ×ˢ ((univ : Finset (Fin n)).powersetCard 3)
  have cp : P.card = k.choose 3*n.choose 3 := by
    simp [P,card_powersetCard,hu X hx]
  rw [← cp]
  refine le_trans (b := (P.image fun q => (X \ q.1) ∪ q.2).card) (card_le_card ?_) card_image_le
  intro Y hy
  obtain ⟨yf,c⟩ := mem_filter.mp hy
  have cx := hu X hx
  have cy := hu Y yf
  have dx : (X \ Y).card ≤ 3 := by
    have e := card_sdiff_add_card_inter X Y
    have f := card_sdiff_add_card_inter Y X
    rw [inter_comm] at f
    omega
  obtain ⟨A,s,t,ca⟩ := exists_subsuperset_card_eq sdiff_subset dx (by omega)
  have sub : X \ A ⊆ Y := by grind
  have cb : (Y \ (X \ A)).card = 3 := by
    rw [card_sdiff_of_subset sub,card_sdiff_of_subset t]
    omega
  exact mem_image.mpr ⟨(A,Y \ (X \ A)),mem_product.mpr
    ⟨mem_powersetCard.mpr ⟨t,ca⟩,mem_powersetCard.mpr ⟨subset_univ _,cb⟩⟩,
    union_sdiff_of_subset sub⟩

private theorem overlap_ratio (hk : 20 ≤ k) :
    10*(2*k-1-4).choose (k-1) ≤ (2*k-1).choose (k-1) := by
  have step (i : ℕ) (hi : i < 4) :
      20*(2*k-1-(i+1)).choose (k-1) ≤ 11*(2*k-1-i).choose (k-1) := by
    let m := 2*k-1-i
    have e : (2*k-1-(i+1)).choose (k-1)*m = m.choose (k-1)*(m-(k-1)) := by
      simpa only [show 2*k-1-(i+1)+1=m by unfold m; omega] using
        Nat.choose_mul_succ_eq (2*k-1-(i+1)) (k-1)
    have q : 20*(m-(k-1)) ≤ 11*m := by unfold m; omega
    change _ ≤ 11*m.choose (k-1)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < m by unfold m; omega)
    rw [mul_assoc,e]
    linarith only [Nat.mul_le_mul_left (m.choose (k-1)) q]
  have := step 0 (by decide)
  have := step 1 (by decide)
  have := step 2 (by decide)
  have := step 3 (by decide)
  norm_num at *
  omega

theorem Data.large (h : Data F k a b) (hk : 20 ≤ k) :
    7*(2*k-1).choose (k-1) < 5*(dPart F a b).card := by
  let D := dPart F a b
  let near (X : Finset (Fin n)) := D.filter fun Y => (Y \ X).card < 4
  have big : 2*(k.choose 3*n.choose 3) < D.card :=
    Nat.lt_of_mul_lt_mul_left ((size_ball hk h.hn).trans_le h.init)
  have small (X) (hx : X ∈ D) : (near X).card ≤ k.choose 3*n.choose 3 :=
    ball hk (fun Y hy => h.hu Y (mem_dPart.mp hy).1) hx
  have far (X Y) (hx : X ∈ D) (hy : Y ∈ D) :
      ∃ Z ∈ D, 4 ≤ (Z \ X).card ∧ 4 ≤ (Z \ Y).card := by
    have lt : (near X ∪ near Y).card < D.card := by
      have := card_union_le (near X) (near Y)
      have := small X hx
      have := small Y hy
      omega
    obtain ⟨Z,hz,ne⟩ := not_subset.mp (show ¬ D ⊆ near X ∪ near Y from
      fun s => lt.not_ge (card_le_card s))
    simp [near,hz] at ne
    exact ⟨Z,hz,ne⟩
  obtain ⟨X,hx⟩ := h.hd
  obtain ⟨Y,hy,d,_⟩ := far X X hx hx
  obtain ⟨Z,hz,e,f⟩ := far X Y hx hy
  have := h.three hx hy hz d e f
  have := overlap_ratio hk
  omega

end FK.Witness

namespace FK

variable {n k : ℕ} {a b : Fin n} {F : Finset (Finset (Fin n))}

theorem witness_large (hk : 20 ≤ k) (hn : n = 3*k+1) (hab : a ≠ b)
    (hu : ∀ X ∈ F, X.card = k) (ht : EMC.NoThree F) (hd : (dPart F a b).Nonempty)
    (hf : hmSize n k < F.card) :
    7*(2*k-1).choose (k-1) < 5*(dPart F a b).card :=
  Witness.Data.large ⟨by omega,hn,hab,hu,ht,hd,hf⟩ hk

end FK
