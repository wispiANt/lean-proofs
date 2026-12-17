module

public import KneserGrundy.Cut
public import KneserGrundy.Pairing
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Algebra.Field.ZMod

public section
namespace KneserGrundy.Rank
open Finset
variable {p a n r k : ℕ} [Fact p.Prime]

theorem period (m b : ℕ) (hk : k < p^a) :
    ((b + p^a*m).choose k : ZMod p) = (b.choose k : ZMod p) := by
  rw [ZMod.natCast_eq_natCast_iff]
  induction a generalizing b k with
  | zero =>
    have : k = 0 := by simpa using hk
    simp [this]
    rfl
  | succ a ih =>
    rw [pow_succ', mul_assoc]
    refine Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans
      (Nat.ModEq.trans ?_ Choose.choose_modEq_choose_mod_mul_choose_div_nat.symm)
    have hp := (Fact.out : p.Prime).pos
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hp]
    exact (ih _ (by rw [Nat.div_lt_iff_lt_mul hp]; simpa [pow_succ] using hk)).mul_left _

theorem lower_nonzero {d : ℕ} (hd : 0 < d) (hm : p^a ∣ d) (hk : k < p^a) :
    ((d-1).choose k : ZMod p) ≠ 0 := by
  obtain ⟨m,hm⟩ := hm
  induction k with
  | zero => simp
  | succ k ih =>
    have h := period (p := p) m 0 hk
    rw [zero_add, ← hm, Nat.choose_eq_zero_of_lt (by omega : 0 < k+1),
      show d = (d-1)+1 by omega, Nat.choose_succ_succ, Nat.cast_add, Nat.cast_zero] at h
    intro hz
    rw [hz, add_zero] at h
    exact ih (by omega) h

variable (x : Fin n)
abbrev cols (x : Fin n) (r : ℕ) := powersetCard (r-1) (univ.erase x)

def row (p r : ℕ) (A : Finset (Fin n)) (s : cols x r) : ZMod p :=
  if x ∈ A then if A.erase x = s.val then 1 else 0
  else if Disjoint s.val A then 1 else 0

theorem star_row {A B : Finset (Fin n)} (hA : A.card = r) (hx : x ∈ A) :
    row x p r A ⬝ᵥ row x p r B =
      if A = B ∨ Disjoint A B then 1 else 0 := by
  let t : cols x r := ⟨A.erase x, mem_powersetCard.mpr
    ⟨erase_subset_erase _ (subset_univ _), by rw [card_erase_of_mem hx,hA]⟩⟩
  unfold dotProduct
  rw [sum_eq_single t]
  · have he : row x p r A t = 1 := by simp [row,hx,t]
    rw [he,one_mul]
    by_cases hy : x ∈ B
    · have hn : ¬Disjoint A B := fun h => disjoint_left.mp h hx hy
      have hiff : B.erase x = A.erase x ↔ A = B := by
        constructor
        · intro h
          simpa [insert_erase hx,insert_erase hy] using congrArg (insert x) h.symm
        · rintro rfl; rfl
      simp [row,hy,t,hn,hiff]
    · have hn : A ≠ B := fun h => hy (h ▸ hx)
      have hiff : Disjoint (A.erase x) B ↔ Disjoint A B := by
        simpa [insert_erase hx,hy] using (disjoint_insert_left (a := x) (s := A.erase x) (t := B)).symm
      simp [row,hy,t,hn,hiff]
  · intro s _ hs
    have he : A.erase x ≠ s.val := fun h => hs (Subtype.ext h.symm)
    simp [row,hx,he]
  · simp

theorem outside_row {A B : Finset (Fin n)} (ha : x ∉ A) (hb : x ∉ B) :
    row x p r A ⬝ᵥ row x p r B =
      ((n-1-(A ∪ B).card).choose (r-1) : ZMod p) := by
  let T := cols x r
  let f (s : Finset (Fin n)) : ZMod p := if Disjoint s (A ∪ B) then 1 else 0
  have he : row x p r A ⬝ᵥ row x p r B = ∑ s ∈ T, f s := by
    rw [← sum_attach]
    apply sum_congr (show (univ : Finset T) = T.attach from rfl)
    intro s _
    simp [row,ha,hb,f,ite_and]
    split_ifs <;> rfl
  rw [he]
  unfold f
  rw [sum_boole]
  have ht : T.filter (fun s => Disjoint s (A ∪ B)) =
      powersetCard (r-1) (univ.erase x \ (A ∪ B)) := by
    ext s
    simp only [T,cols,mem_filter,mem_powersetCard,subset_sdiff]
    tauto
  rw [ht,card_powersetCard,card_sdiff_of_subset (subset_erase.mpr
    ⟨subset_univ _, by simp [ha,hb]⟩),card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

theorem support (hr : 2 ≤ r) (hn : 2*r < n) (hp : r ≤ p^a) (hd : p^a ∣ n-2*r)
    {A B : Finset (Fin n)} (ha : A.card = r) (hb : B.card = r) :
    row x p r A ⬝ᵥ row x p r B ≠ 0 ↔ A = B ∨ Disjoint A B := by
  by_cases h : x ∈ A
  · rw [star_row x ha h]
    simp; tauto
  by_cases h' : x ∈ B
  · rw [dotProduct_comm, star_row x hb h']
    simp [eq_comm,disjoint_comm]; tauto
  rw [outside_row x h h']
  have hc := card_union_add_card_inter A B
  rw [ha,hb] at hc
  have hk : r-1 < p^a := by omega
  by_cases he : A = B
  · subst B
    simp only [union_idempotent,ha,true_or,iff_true]
    obtain ⟨m, hm⟩ := hd
    rw [show n-1-r = r-1+p^a*m by omega, period m _ hk, Nat.choose_self, Nat.cast_one]
    exact one_ne_zero
  by_cases hdis : Disjoint A B
  · have hz := disjoint_iff_inter_eq_empty.mp hdis
    rw [hz,card_empty] at hc
    rw [show n-1-(A ∪ B).card = n-2*r-1 by omega]
    exact iff_of_true (lower_nonzero (by omega) hd hk) (Or.inr hdis)
  have hpos : 0 < (A ∩ B).card := card_pos.mpr
    (nonempty_iff_ne_empty.mpr (mt disjoint_iff_inter_eq_empty.mpr hdis))
  have hlt : (A ∩ B).card < r := by
    by_contra! ht
    exact he ((eq_of_subset_of_card_le inter_subset_left (ha.le.trans ht)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (hb.le.trans ht)))
  obtain ⟨m, hm⟩ := hd
  rw [show n-1-(A ∪ B).card = (A ∩ B).card-1+p^a*m by omega, period m _ hk,
    Nat.choose_eq_zero_of_lt (by omega)]
  simp [he,hdis]

theorem upper (P : Pairs n r k) (hr : 2 ≤ r) (hn : 2*r < n)
    (hp : r ≤ p^a) (hd : p^a ∣ n-2*r) : k ≤ (n-1).choose (r-1) := by
  let y : Fin n := ⟨0, by omega⟩
  let f := fun i => row y p r (P.A i)
  let g := fun i => dotProductBilin (ZMod p) (ZMod p) (row y p r (P.B i))
  have hsup (i j) : g j (f i) ≠ 0 ↔ P.A i = P.B j ∨ Disjoint (P.A i) (P.B j) := by
    change row y p r (P.B j) ⬝ᵥ row y p r (P.A i) ≠ 0 ↔ _
    rw [dotProduct_comm]
    exact support y hr hn hp hd (P.sizeA i) (P.sizeB j)
  have h := Pairing.triangular (K := ZMod p) (W := ↥(cols y r) → ZMod p) f g (fun i => (hsup i i).mpr (P.hit i))
    (fun i j hij => by
      by_contra hh
      exact ((hsup i j).mp hh).elim (P.cross i j hij).1 (P.cross i j hij).2)
  have he : Fintype.card (cols y r) = (n-1).choose (r-1) := by
    rw [Fintype.card_coe, cols, card_powersetCard, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  simpa only [Fintype.card_fin, Module.finrank_pi, he] using h.fintype_card_le_finrank

end KneserGrundy.Rank
