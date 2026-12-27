module
public import OneEighth.Levels

@[expose] public section


/-! Linear rows for the level masses of a down-closed family: distance counts of its boundary
sets, and the rows obtained by splitting on one coordinate. -/
namespace FangHuang
open Finset Polynomial
variable {n : ℕ}

theorem kr_gen (J : Finset (Fin n)) (z : Vertex n) :
    ∑ I ∈ J.powerset, C (chi I z) * ((1 - X : ℝ[X]) ^ I.card * (1 + X) ^ (J.card - I.card)) =
      C (2 ^ J.card) * X ^ (J.filter fun i => z i = true).card := by
  have h := prod_add (fun i => C (if z i then (-1:ℝ) else 1) * (1 - X)) (fun _ => (1 + X : ℝ[X])) J
  have e : ∏ i ∈ J, (C (if z i then (-1:ℝ) else 1) * (1 - X) + (1 + X : ℝ[X])) =
      C (2 ^ J.card) * X ^ (J.filter fun i => z i = true).card := by
    have (i : Fin n) : C (if z i then (-1:ℝ) else 1) * (1 - X) + (1 + X : ℝ[X]) =
        C 2 * (if z i = true then X else 1) := by
      have h2 : (C 2 : ℝ[X]) = 2 := rfl
      cases z i <;> simp [h2] <;> ring
    simp_rw [this]
    rw [prod_mul_distrib, prod_const, prod_ite, prod_const, prod_const_one, mul_one, C_pow]
  rw [← e, h]
  refine sum_congr rfl fun I hI => ?_
  rw [prod_mul_distrib, prod_const, prod_const, card_sdiff_of_subset (mem_powerset.mp hI),
    ← map_prod, chi]
  ring

/-- Spheres in the free coordinates `J` have a nonnegative transform. -/
theorem kr_pos (J : Finset (Fin n)) (z : Vertex n) (d : ℕ) :
    0 ≤ ∑ I ∈ J.powerset, (kr I.card (J.card - I.card) d : ℝ) * chi I z := by
  have h := congrArg (fun p => p.coeff d) (kr_gen J z)
  simp only [finsetSum_coeff, coeff_C_mul, ← kr_real, coeff_X_pow] at h
  simp_rw [mul_comm _ (chi _ z)]
  rw [h]
  split <;> positivity

theorem pair_pos (J : Finset (Fin n)) (A B : Finset (Vertex n)) (d : ℕ) :
    0 ≤ ∑ I ∈ J.powerset, (kr I.card (J.card - I.card) d : ℝ) *
      ((∑ x ∈ A, chi I x) * ∑ y ∈ B, chi I y) := by
  simp_rw [sum_mul_sum, mul_sum]
  rw [sum_comm]
  refine sum_nonneg fun x _ => ?_
  rw [sum_comm]
  refine sum_nonneg fun y _ => ?_
  simp_rw [chi_mul]
  exact kr_pos J _ d

/-- Points of `A` whose flip in direction `l` leaves `A`. -/
def bdry (l : Fin n) (A : Finset (Vertex n)) : Finset (Vertex n) := A.filter fun x => toggle l x ∉ A

theorem sum_insert_bdry (l : Fin n) (A : Finset (Vertex n))
    (h : ∀ x ∈ A, x l = true → toggle l x ∈ A) (I : Finset (Fin n)) (hl : l ∉ I) :
    ∑ x ∈ A, chi (insert l I) x = ∑ x ∈ bdry l A, chi I x := by
  have fac (y : Vertex n) : chi (insert l I) y = chi {l} y * chi I y := by
    unfold chi; rw [prod_insert hl, prod_singleton]
  have : ∑ x ∈ A, chi (insert l I) x = ∑ x ∈ bdry l A, chi (insert l I) x := by
    rw [← sum_filter_add_sum_filter_not A (fun x => toggle l x ∉ A)]
    simp only [not_not]
    rw [bdry, add_eq_left]
    apply sum_involution (fun x _ => toggle l x)
    · intro x _
      rw [fac, fac, chi_toggle hl]
      cases hx : x l <;> simp [chi, toggle, hx]
    · intro x _ _ hh
      have := congrFun hh l
      rw [toggle_self] at this
      cases hx : x l <;> simp [hx] at this
    · intro x hx
      obtain ⟨h1, h2⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨h2, by rwa [toggle_twice]⟩
    · intro x _; exact toggle_twice l x
  rw [this]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨h1, h2⟩ := mem_filter.mp hx
  have hx0 : x l = false := by
    cases hh : x l
    · rfl
    · exact absurd (h x h1 hh) h2
  rw [fac]; simp [chi, hx0]

theorem sum_card_mul (J : Finset (Fin n)) (g : Finset (Fin n) → ℝ) :
    ∑ I ∈ J.powerset, (I.card : ℝ) * g I =
      ∑ l ∈ J, ∑ I ∈ (J.erase l).powerset, g (insert l I) := by
  have h (l) (hl : l ∈ J) : ∑ I ∈ (J.erase l).powerset, g (insert l I) =
      ∑ I ∈ J.powerset, if l ∈ I then g I else 0 := by
    conv_rhs => rw [← insert_erase hl]
    have z : ∑ I ∈ (J.erase l).powerset, (if l ∈ I then g I else 0) = 0 :=
      sum_eq_zero fun I hI => if_neg fun hh => notMem_erase l J (mem_powerset.mp hI hh)
    rw [sum_powerset_insert (notMem_erase l J), z, zero_add]
    exact sum_congr rfl fun I _ => by simp
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun I hI => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  congr 3
  ext l
  simp only [mem_filter]
  exact ⟨fun hl => ⟨mem_powerset.mp hI hl, hl⟩, fun hl => hl.2⟩

/-- Boundary counts, summed over the free directions. -/
theorem bdry_pos (J : Finset (Fin n)) (A B : Finset (Vertex n))
    (hA : ∀ l ∈ J, ∀ x ∈ A, x l = true → toggle l x ∈ A)
    (hB : ∀ l ∈ J, ∀ x ∈ B, x l = true → toggle l x ∈ B) (m : ℕ) :
    0 ≤ ∑ I ∈ J.powerset, (I.card : ℝ) * ((kr (I.card - 1) (J.card - I.card) m : ℝ) *
      ((∑ x ∈ A, chi I x) * ∑ y ∈ B, chi I y)) := by
  rw [sum_card_mul J fun I => (kr (I.card - 1) (J.card - I.card) m : ℝ) *
      ((∑ x ∈ A, chi I x) * ∑ y ∈ B, chi I y)]
  refine sum_nonneg fun l hl => ?_
  refine (pair_pos (J.erase l) (bdry l A) (bdry l B) m).trans_eq (sum_congr rfl fun I hI => ?_)
  have hI' : l ∉ I := fun hh => notMem_erase l J (mem_powerset.mp hI hh)
  rw [sum_insert_bdry l A (hA l hl) I hI', sum_insert_bdry l B (hB l hl) I hI',
    card_insert_of_notMem hI', card_erase_of_mem hl,
    Nat.add_sub_cancel, show J.card - (I.card + 1) = J.card - 1 - I.card by omega]

theorem mono_row (F : Finset (Vertex n)) (hd : DownClosed F) (m : ℕ) :
    0 ≤ ∑ j ∈ range (n+1), ((j * kr (j-1) (n-j) m : ℤ) : ℝ) * lev F j := by
  have h := bdry_pos univ F F (fun l _ x hx => hd x hx l) (fun l _ x hx => hd x hx l) m
  rw [← sum_levels F (fun j => ((j * kr (j-1) (n-j) m : ℤ) : ℝ))]
  have h' := mul_nonneg h (inv_nonneg.mpr (sq_nonneg (F.card : ℝ)))
  rw [sum_mul, powerset_univ] at h'
  refine h'.trans_eq (sum_congr rfl fun I _ => ?_)
  rw [coe, div_pow, card_univ, Fintype.card_fin]
  push_cast; ring

end FangHuang
