module

public import FixedProof.Last.ExchangeC
public import FixedProof.Last.Cutoff

@[expose] public section

/-! Lemma 30, step (3), counting part: `r` rows with prescribed consecutive intervals cannot all be accepted. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

/-- an interval of positions has at most its length many members -/
theorem card_int (a b : ℤ) (o : ℕ) (S : Finset (Fin n)) (h : ∀ x ∈ S, a ≤ (x.val : ℤ) - o ∧ (x.val : ℤ) - o < b) : (S.card : ℤ) ≤ max (b - a) 0 := by
  have h1 : S.card ≤ (Ico a b).card := card_le_card_of_injOn (fun x => (x.val : ℤ) - o) (fun x hx => by
    rw [coe_Ico]; exact h x hx) fun x _ y _ e => by apply Fin.ext; have e : (x.val : ℤ) - o = y.val - o := e; omega
  rw [Int.card_Ico] at h1; omega

/-- the outside part of the required set of row `i` at offset `j` with displacement `D`; `e = d - K`, `f = ⌊N / r⌋` -/
def outReq (e f L : ℕ) (i : ℕ) (j D y : ℤ) : Prop :=
  if f + 1 + L ≤ e then (i * (f + 1) : ℤ) ≤ y ∧ y < (i + 1) * (f + 1) else (i * e - D : ℤ) ≤ y ∧ y < i * e - D + (e - j)

instance (e f L i : ℕ) (j D y : ℤ) : Decidable (outReq e f L i j D y) := by unfold outReq; infer_instance

/-- the positions that row `i` has to contain at offset `j` with displacement `D` -/
def req (n m K e f L i : ℕ) (j D : ℤ) : Finset (Fin n) := univ.filter fun x =>
  (x.val < m ∧ (i * K + D : ℤ) ≤ x.val ∧ (x.val : ℤ) < i * K + D + (K + j)) ∨ (m ≤ x.val ∧ outReq e f L i j D ((x.val : ℤ) - m))

variable {e f L i : ℕ} {j D : ℤ}

theorem req_in {x : Fin n} : x ∈ req n m K e f L i j D ∩ inside n m ↔ x.val < m ∧ (i * K + D : ℤ) ≤ x.val ∧ (x.val : ℤ) < i * K + D + (K + j) := by
  rw [mem_inter, mem_inside]; simp only [req, mem_filter, mem_univ, true_and]; omega
theorem req_out {x : Fin n} : x ∈ req n m K e f L i j D \ inside n m ↔ m ≤ x.val ∧ outReq e f L i j D ((x.val : ℤ) - m) := by
  rw [mem_sdiff, mem_inside]; simp only [req, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h | h, h'⟩
    · omega
    · exact h
  · rintro ⟨h, h'⟩; exact ⟨.inr ⟨h, h'⟩, by omega⟩

theorem req_in_card (hj : -(K : ℤ) ≤ j) : ((req n m K e f L i j D ∩ inside n m).card : ℤ) ≤ K + j := by
  have := card_int (i * K + D) (i * K + D + (K + j)) 0 (req n m K e f L i j D ∩ inside n m) fun x hx => by
    have := req_in.mp hx; push_cast; omega
  omega

theorem req_out_card (hj : j ≤ L) (hLe : L ≤ e) : ((req n m K e f L i j D \ inside n m).card : ℤ) ≤ e - j := by
  by_cases h : f + 1 + L ≤ e
  · have := card_int (i * (f + 1)) ((i + 1) * (f + 1)) m (req n m K e f L i j D \ inside n m) fun x hx => by
      have := (req_out.mp hx).2; unfold outReq at this; rwa [ite_eq_left h] at this
    rw [show ((i : ℤ) + 1) * (f + 1) - i * (f + 1) = f + 1 by ring] at this; omega
  · have := card_int (i * e - D) (i * e - D + (e - j)) m (req n m K e f L i j D \ inside n m) fun x hx => by
      have := (req_out.mp hx).2; unfold outReq at this; rwa [ite_eq_right h] at this
    omega

/-- the required sets move slowly with the displacement -/
theorem req_step : (req n m K e f L i j (D + 1) \ req n m K e f L i j D).card ≤ 2 := by
  have h1 := card_int (i * K + D + (K + j)) (i * K + D + (K + j) + 1) 0
    ((req n m K e f L i j (D + 1) \ req n m K e f L i j D).filter fun x => x.val < m) fun x hx => by
      simp only [req, mem_filter, mem_sdiff, mem_univ, true_and, not_or, not_and] at hx
      obtain ⟨⟨h1 | h1, h2, h3⟩, h4⟩ := hx
      · push_cast; have := h2 h1.1; omega
      · omega
  have h2 := card_int (i * e - D - 1) (i * e - D) m
    ((req n m K e f L i j (D + 1) \ req n m K e f L i j D).filter fun x => ¬ x.val < m) fun x hx => by
      simp only [req, mem_filter, mem_sdiff, mem_univ, true_and, not_or, not_and] at hx
      obtain ⟨⟨h1 | h1, h2, h3⟩, h4⟩ := hx
      · omega
      · have h5 := h3 h1.1; have h6 := h1.2
        unfold outReq at h5 h6
        by_cases h : f + 1 + L ≤ e
        · rw [ite_eq_left h] at h5 h6; exact absurd h6 h5
        · rw [ite_eq_right h] at h5 h6; omega
  have h3 := card_filter_add_card_filter_not (s := req n m K e f L i j (D + 1) \ req n m K e f L i j D) (fun x => x.val < m)
  omega

/-- the first required set is close to a set that contains, up to its size, the bases of the row -/
theorem req_near {g : Equiv.Perm (Fin n)}
    (g1 : ∀ x, x.val < K ↔ i * K ≤ (g x).val ∧ (g x).val < (i + 1) * K)
    (g2 : ∀ x, (m ≤ x.val ∧ x.val < m + f) ↔ m + i * f ≤ (g x).val ∧ (g x).val < m + (i + 1) * f)
    (hKm : r * K ≤ m) (hi : i < r) (hKd : K ≤ d) (he : e = d - K) (hfe : f ≤ e) {b Q : ℕ} (hLb : L ≤ b) (hbK : b ≤ K)
    (hj1 : -(b : ℤ) ≤ j) (hj2 : j ≤ L) (hLe : L ≤ e) (hDQ : |D| ≤ Q) :
    (req n m K e f L i j D \ g • start n m d (rank K j)).card ≤ 4 * Q + 4 * b + r * (L + 1) := by
  classical
  have hrk : (rank K j : ℤ) = K + j := by unfold rank; omega
  obtain ⟨D1, D2⟩ := abs_le.mp hDQ
  have iK : (i + 1) * K ≤ m := (Nat.mul_le_mul_right K (by omega : i + 1 ≤ r)).trans hKm
  set C := g • start n m d (rank K j)
  have notC : ∀ x : Fin n, x ∉ C → ¬ ((((g⁻¹ x).val < m ∧ (g⁻¹ x).val < rank K j ∧ rank K j ≤ d) ∨
      (m ≤ (g⁻¹ x).val ∧ (g⁻¹ x).val < m + (d - rank K j)))) := fun x hx h => hx (mem_smul_iff.mpr (mem_start.mpr h))
  have inv : ∀ x, g (g⁻¹ x) = x := fun x => g.apply_symm_apply x
  have ex1 : ((i : ℤ) + 1) * K = i * K + K := by ring
  have iKm : ((i : ℤ) + 1) * K ≤ m := by exact_mod_cast iK
  have h1i : ((i : ℤ) + 1) ≤ r := by exact_mod_cast (by omega : i + 1 ≤ r)
  have ex2 : ((i : ℤ) + 1) * f = i * f + f := by ring
  have ex3 : (i : ℤ) * f ≤ i * e := by exact_mod_cast Nat.mul_le_mul_left i hfe
  have ex4 : ((i : ℤ) + 1) * (f + 1) = i * f + f + i + 1 := by ring
  have ex5 : ((i : ℤ) + 1) * (L + 1) ≤ r * (L + 1) := by gcongr
  have ex6 : ((i : ℤ) + 1) * (L + 1) = i * L + L + i + 1 := by ring
  have ex7 : (i : ℤ) * (f + 1) = i * f + i := by ring
  have iL : (0 : ℤ) ≤ i * L := by positivity
  set R := req n m K e f L i j D
  have mR : ∀ x ∈ R, (x.val < m ∧ (i * K + D : ℤ) ≤ x.val ∧ (x.val : ℤ) < i * K + D + (K + j)) ∨
      (m ≤ x.val ∧ outReq e f L i j D ((x.val : ℤ) - m)) := fun x hx => (mem_filter.mp hx).2
  have g1' : ∀ x : Fin n, (g⁻¹ x).val < K ↔ (i * K : ℤ) ≤ x.val ∧ (x.val : ℤ) < i * K + K := fun x => by
    have := g1 (g⁻¹ x); rw [inv] at this; rw [this, ← ex1]; norm_cast
  have g2' : ∀ x : Fin n, (m ≤ (g⁻¹ x).val ∧ (g⁻¹ x).val < m + f) ↔ (m + i * f : ℤ) ≤ x.val ∧ (x.val : ℤ) < m + (i * f + f) := fun x => by
    have := g2 (g⁻¹ x); rw [inv] at this; rw [this, ← ex2]; norm_cast
  have cg : ∀ S : Finset (Fin n), (S.image fun x => g⁻¹ x).card = S.card := fun S => card_image_of_injective _ (g⁻¹).injective
  have a1 := card_int (i * K + D) (i * K) 0 ((R \ C).filter fun x => (x.val : ℤ) < i * K) fun x hx => by
    obtain ⟨hx, h2⟩ := mem_filter.mp hx
    have h3 := mR x (mem_sdiff.mp hx).1
    push_cast; omega
  have a2 := card_int (i * K + K) (i * K + D + (K + j)) 0 ((R \ C).filter fun x => (i * K + K : ℤ) ≤ x.val ∧ x.val < m) fun x hx => by
    obtain ⟨hx, h2⟩ := mem_filter.mp hx
    have h3 := mR x (mem_sdiff.mp hx).1
    push_cast; omega
  have a3 := card_int (K + j) K 0 (((R \ C).filter fun x => (i * K : ℤ) ≤ x.val ∧ (x.val : ℤ) < i * K + K).image fun x => g⁻¹ x) fun p hp => by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨hx, h2⟩ := mem_filter.mp hx
    have h3 := (g1' x).mpr h2
    have h4 := notC x (mem_sdiff.mp hx).2
    have : K ≤ m := by have := Nat.mul_le_mul_right K (by omega : 1 ≤ i + 1); omega
    push_cast; omega
  have a4 := card_int (i * f - Q) (i * f) m ((R \ C).filter fun x => m ≤ x.val ∧ (x.val : ℤ) - m < i * f) fun x hx => by
    obtain ⟨hx, h2⟩ := mem_filter.mp hx
    have h3 := (mR x (mem_sdiff.mp hx).1).resolve_left (by omega)
    have h4 := h3.2
    unfold outReq at h4
    by_cases h : f + 1 + L ≤ e
    · rw [ite_eq_left h] at h4; omega
    · rw [ite_eq_right h] at h4; omega
  have a5 := card_int (i * f + f) (i * f + f + r * (L + 1) + Q + b) m ((R \ C).filter fun x => (i * f + f : ℤ) ≤ (x.val : ℤ) - m) fun x hx => by
    obtain ⟨hx, h2⟩ := mem_filter.mp hx
    have h3 := (mR x (mem_sdiff.mp hx).1).resolve_left (by have : (0 : ℤ) ≤ i * f := by positivity
                                                           omega)
    have h4 := h3.2
    unfold outReq at h4
    by_cases h : f + 1 + L ≤ e
    · rw [ite_eq_left h] at h4; omega
    · rw [ite_eq_right h] at h4
      have : (i : ℤ) * e ≤ i * f + i * L := by rw [← mul_add]; exact_mod_cast Nat.mul_le_mul_left i (by omega : e ≤ f + L)
      omega
  have a6 := card_int (e - j) f m (((R \ C).filter fun x => (i * f : ℤ) ≤ (x.val : ℤ) - m ∧ (x.val : ℤ) - m < i * f + f).image fun x => g⁻¹ x) fun p hp => by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨hx, h2⟩ := mem_filter.mp hx
    have h3 := (g2' x).mpr (by omega)
    have h4 := notC x (mem_sdiff.mp hx).2
    omega
  rw [cg] at a3 a6
  have cov : R \ C ⊆ ((R \ C).filter fun x => (x.val : ℤ) < i * K) ∪ ((R \ C).filter fun x => (i * K + K : ℤ) ≤ x.val ∧ x.val < m) ∪
      ((R \ C).filter fun x => (i * K : ℤ) ≤ x.val ∧ (x.val : ℤ) < i * K + K) ∪ ((R \ C).filter fun x => m ≤ x.val ∧ (x.val : ℤ) - m < i * f) ∪
      ((R \ C).filter fun x => (i * f + f : ℤ) ≤ (x.val : ℤ) - m) ∪
      ((R \ C).filter fun x => (i * f : ℤ) ≤ (x.val : ℤ) - m ∧ (x.val : ℤ) - m < i * f + f) := fun x hx => by
    simp only [mem_union, mem_filter, hx, true_and]; omega
  have t := (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _)) _)) _)) _))
  have rL : (0 : ℤ) ≤ r * (L + 1) := by positivity
  replace a1 := a1.trans (by omega : _ ≤ (Q : ℤ))
  replace a2 := a2.trans (by omega : _ ≤ (Q + b : ℤ))
  replace a3 := a3.trans (by omega : _ ≤ (b : ℤ))
  replace a4 := a4.trans (by omega : _ ≤ (Q : ℤ))
  replace a5 := a5.trans (by omega : _ ≤ (r * (L + 1) + Q + b : ℤ))
  replace a6 := a6.trans (by omega : _ ≤ (b : ℤ))
  have t2 := (Nat.cast_le (α := ℤ)).mpr t
  simp only [Nat.cast_add] at t2
  have : ((R \ C).card : ℤ) ≤ 4 * Q + 4 * b + r * (L + 1) := by linarith
  exact_mod_cast this

/-! ## Covering -/

theorem find_step (s : ℕ → ℤ) (x : ℤ) : ∀ k : ℕ, s 0 ≤ x → x < s k → ∃ i < k, s i ≤ x ∧ x < s (i + 1) := by
  intro k
  induction k with
  | zero => intro h1 h2; omega
  | succ k ih =>
    intro h1 h2
    by_cases h : x < s k
    · obtain ⟨i, hi, h3⟩ := ih h1 h; exact ⟨i, by omega, h3⟩
    · exact ⟨k, by omega, by omega, h2⟩

/-- lowering integers until their sum is one -/
theorem reduce {ι : Type*} [Fintype ι] [DecidableEq ι] (lo : ι → ℤ) (hlo : ∑ i, lo i ≤ 1) : ∀ (s : ℕ) (l : ι → ℤ), (∀ i, lo i ≤ l i) →
    ∑ i, l i = 1 + s → ∃ l' : ι → ℤ, (∀ i, lo i ≤ l' i ∧ l' i ≤ l i) ∧ ∑ i, l' i = 1 := by
  intro s
  induction s with
  | zero => intro l h1 h2; exact ⟨l, fun i => ⟨h1 i, le_rfl⟩, by simpa using h2⟩
  | succ s ih =>
    intro l h1 h2
    have : ∃ i, lo i < l i := by
      by_contra h; push Not at h
      have : ∑ i, l i ≤ ∑ i, lo i := sum_le_sum fun i _ => h i
      push_cast at h2; omega
    obtain ⟨i₀, hi⟩ := this
    obtain ⟨l', h3, h4⟩ := ih (Function.update l i₀ (l i₀ - 1)) (fun i => by
      by_cases h : i = i₀
      · subst h; rw [Function.update_self]; omega
      · rw [Function.update_of_ne h]; exact h1 i) (by
      rw [sum_update_of_mem (mem_univ _), ← sum_sdiff (subset_univ {i₀}), sum_singleton] at *
      push_cast at h2; omega)
    refine ⟨l', fun i => ⟨(h3 i).1, (h3 i).2.trans ?_⟩, h4⟩
    by_cases h : i = i₀
    · subst h; rw [Function.update_self]; omega
    · rw [Function.update_of_ne h]

/-- consecutive required sets with offsets of sum one cover all but `t - 1` labels -/
theorem cover (hm : m = t + r * K) (ht : 1 ≤ t) (hN : r * f + r > n - m) (hmn : m ≤ n) (he : r * e = n - m + u + t)
    (l : ℕ → ℤ) (hl : ∑ i ∈ range r, l i = 1) {x : Fin n} (hx : x.val < r * K + 1 ∨ m ≤ x.val) :
    ∃ i < r, x ∈ req n m K e f L i (l i) (∑ k ∈ range i, l k) := by
  rcases hx with hx | hx
  · obtain ⟨i, hi, h1, h2⟩ := find_step (fun i => (i * K : ℤ) + ∑ k ∈ range i, l k) x.val r (by simp) (by
      simp only [hl]; exact_mod_cast hx)
    refine ⟨i, hi, mem_filter.mpr ⟨mem_univ _, .inl ⟨by omega, h1, ?_⟩⟩⟩
    replace h2 : (x.val : ℤ) < ((i + 1 : ℕ) * K : ℤ) + ∑ k ∈ range (i + 1), l k := h2
    rw [sum_range_succ] at h2; push_cast at h2
    linarith [(by ring : ((i : ℤ) + 1) * K = i * K + K)]
  · have xN : (x.val : ℤ) - m < n - m := by have := x.2; omega
    by_cases h : f + 1 + L ≤ e
    · obtain ⟨i, hi, h1, h2⟩ := find_step (fun i => (i * (f + 1) : ℤ)) (x.val - m) r (by simp; omega) (by
        have : (r : ℤ) * (f + 1) = r * f + r := by ring
        have : ((r * f + r : ℕ) : ℤ) > (n - m : ℕ) := by exact_mod_cast hN
        push_cast [Nat.cast_sub hmn] at this
        omega)
      refine ⟨i, hi, mem_filter.mpr ⟨mem_univ _, .inr ⟨hx, ?_⟩⟩⟩
      unfold outReq; rw [ite_eq_left h]; push_cast at h2; exact ⟨h1, h2⟩
    · obtain ⟨i, hi, h1, h2⟩ := find_step (fun i => (i * e : ℤ) - ∑ k ∈ range i, l k) (x.val - m) r (by simp; omega) (by
        have : ((r * e : ℕ) : ℤ) = (n - m : ℕ) + u + t := by exact_mod_cast he
        push_cast [Nat.cast_sub hmn] at this
        simp only [hl]; omega)
      refine ⟨i, hi, mem_filter.mpr ⟨mem_univ _, .inr ⟨hx, ?_⟩⟩⟩
      unfold outReq; rw [ite_eq_right h]
      replace h2 : (x.val : ℤ) - m < ((i + 1 : ℕ) * e : ℤ) - ∑ k ∈ range (i + 1), l k := h2
      rw [sum_range_succ] at h2; push_cast at h2
      exact ⟨h1, by linarith [(by ring : ((i : ℤ) + 1) * e = i * e + e)]⟩

end Last
