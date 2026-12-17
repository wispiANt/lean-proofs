module
public import FangHuang.Spectrum
public import FangHuang.Walsh

public section
namespace FangHuang
open Finset
variable {n : ℕ}

theorem cube_card (C : Finset (Vertex n)) (Q : Finset (Fin n)) (b : Q → Bool)
    (hc : ∀ x : Vertex n, x ∈ C ↔ ∀ i : Q, x i.val = b i) :
    C.card = 2 ^ (n - Q.card) := by
  let e : C ≃ ({i : Fin n // i ∉ Q} → Bool) :=
    { toFun := fun x i => x.val i.val
      invFun := fun y => ⟨fun i => if h : i ∈ Q then b ⟨i,h⟩ else y ⟨i,h⟩,
        (hc _).mpr (by intro i; simp [i.property])⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext i
        by_cases h : i ∈ Q
        · exact (dite_eq_left h).trans ((hc x.val).mp x.property ⟨i,h⟩).symm
        · exact dite_eq_right h
      right_inv := by
        intro y
        funext i
        exact dite_eq_right i.property }
  simpa [Fintype.card_fun, Fintype.card_subtype_compl] using Fintype.card_congr e

theorem single_mass (C : Finset (Vertex n)) (Q : Finset (Fin n)) (b : Q → Bool)
    (hc : ∀ x : Vertex n, x ∈ C ↔ ∀ i : Q, x i.val = b i) (i : Fin n) (hi : i ∈ Q) :
    mass C {i} = (C.card : ℝ)^2 := by
  have h : (∑ x ∈ C, chi {i} x) = ∑ _x ∈ C, if b ⟨i,hi⟩ then (-1 : ℝ) else 1 := by
    apply sum_congr rfl
    intro x hx
    have he : x i = b ⟨i,hi⟩ := (hc x).mp hx ⟨i,hi⟩
    simp [chi,he]
  unfold mass
  rw [h]
  cases b ⟨i,hi⟩ <;> simp

theorem quarter_bound (C F : Finset (Vertex n)) (Q : Finset (Fin n)) (b : Q → Bool)
    (hc : ∀ x : Vertex n, x ∈ C ↔ ∀ i : Q, x i.val = b i) (hQ : Q.card = 2)
    (hf : F.card = C.card) :
    (∑ s : Finset (Fin n) with s.card = 1, mass F s) ≤
      ∑ s : Finset (Fin n) with s.card = 1, mass C s := by
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hQ
  have hn := card_le_univ ({i,j} : Finset (Fin n))
  rw [hQ, Fintype.card_fin] at hn
  have hp : (2 : ℝ)^n = 4 * C.card := by
    rw [cube_card C _ b hc, hQ, Nat.cast_pow, Nat.cast_ofNat]
    conv_lhs => rw [show n = 2 + (n-2) by omega, pow_add]
    ring
  have h := first_bound F
  rw [hf,hp] at h
  calc
    _ ≤ ∑ s ∈ ({ {i}, {j} } : Finset (Finset (Fin n))), mass C s := by
      rw [sum_pair (by simpa using hij : ({i} : Finset (Fin n)) ≠ {j}),
        single_mass C _ b hc i (by simp), single_mass C _ b hc j (by simp)]
      linarith
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro s hs
        simp at hs
        rcases hs with rfl | rfl <;> simp
      · exact fun _ _ _ => sq_nonneg _

theorem small_codimension (k : ℕ) (hk : k = 1 ∨ k = 2) : AtCodimension k := by
  intro n hn a _ hm hc F C hf Q b hQ hC
  have he : F.card = C.card := by rw [cube_card C Q b hC, hQ, hf]
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < Q.card by omega)
  let L := eig a Q
  let D := eig a {i} - L
  have hd : 0 ≤ D := sub_nonneg.mpr (eig_one a hm Q {i} (by omega) (by simp))
  let m := fun s => mass F s - mass C s
  have total : ∑ s, m s = 0 := by
    simp only [m, sum_sub_distrib, parseval, he, sub_self]
  have first : D * (∑ s : Finset (Fin n) with s.card = 1, m s) ≤ 0 := by
    rcases hk with h | h
    · have hz : D = 0 := sub_eq_zero.mpr (eig_eq a (by simp [hQ,h]))
      rw [hz, zero_mul]
    · apply mul_nonpos_of_nonneg_of_nonpos hd
      simp only [m, sum_sub_distrib]
      exact sub_nonpos.mpr (quarter_bound C F Q b hC (by omega) he)
  have point (s : Finset (Fin n)) :
      eig a s * m s ≤ L * m s + (if s.card = 1 then D * m s else 0) := by
    by_cases hs : s.card = 1
    · rw [ite_eq_left hs, eig_eq a (s := s) (t := {i}) (by simp [hs])]
      unfold D
      exact le_of_eq (by ring)
    rw [ite_eq_right hs, add_zero]
    by_cases hz : s = ∅
    · subst s
      simp [m,mass,chi,he]
    have h2 : 2 ≤ s.card := by have := card_pos.mpr (nonempty_iff_ne_empty.mpr hz); omega
    by_cases sub : s ⊆ Q
    · have := card_le_card sub
      exact le_of_eq (congrArg (fun z => z * m s) (eig_eq a (t := Q) (by omega)))
    have hm0 : 0 ≤ m s := by
      unfold m
      rw [mass_zero C Q b hC s sub, sub_zero]
      exact sq_nonneg _
    apply mul_le_mul_of_nonneg_right _ hm0
    rcases hk with h | h
    · exact eig_one a hm s Q (by omega) (by omega)
    · exact eig_two a hc s Q h2 (by omega)
  have hsum := sum_le_sum (s := univ) (fun s _ => point s)
  rw [sum_add_distrib, ← mul_sum, total, mul_zero, zero_add, ← sum_filter, ← mul_sum] at hsum
  have hscore := hsum.trans first
  simp only [m, mul_sub, sum_sub_distrib, ← cost_expansion] at hscore
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2^n by positivity)
  linarith

end FangHuang
