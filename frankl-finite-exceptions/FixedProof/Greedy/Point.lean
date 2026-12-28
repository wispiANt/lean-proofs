module

public import FixedProof.Greedy.Lemma31
public import FixedProof.Last.Proj

@[expose] public section

/-! Lemma 32: the influence of one label. `pt Φ x z` is the mean of `Φ` on the event that the label `x` has the position `z`. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {n m d K B L r t u : ℕ}

/-- the mean of `Φ` on the event that the label `x` has the position `z` -/
noncomputable def pt (m : ℕ) (Φ : Equiv.Perm (Fin n) → ℝ) (x z : Fin n) : ℝ := avg n m fun σ => Φ σ * if σ z = x then 1 else 0

theorem pt_swap {Φ : Equiv.Perm (Fin n) → ℝ} {x z z' : Fin n} (hs : z.val < m ↔ z'.val < m)
    (h : ∀ σ ∈ sides n m, Φ (σ * Equiv.swap z z') = Φ σ) : pt m Φ x z = pt m Φ x z' := by
  unfold pt
  rw [← avg_mul_right (swap_mem hs) fun σ => Φ σ * if σ z = x then 1 else 0]
  exact avg_congr fun σ hσ => by rw [h σ hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]

theorem pt_sum {I : Finset (Fin n)} (hI : IsSide n m I) {x : Fin n} (hx : x ∈ I) (Φ : Equiv.Perm (Fin n) → ℝ) :
    ∑ z ∈ I, pt m Φ x z = avg n m Φ := by
  unfold pt
  rw [← avg_sum]
  refine avg_congr fun σ hσ => ?_
  rw [← mul_sum, sum_eq_single (σ⁻¹ x)]
  · rw [ite_eq_left (show σ (σ⁻¹ x) = x from σ.apply_symm_apply x), mul_one]
  · intro z _ hz; exact ite_eq_right fun h => hz (by rw [← h]; exact (σ.symm_apply_apply z).symm)
  · intro h; exact absurd ((side_apply hI ((sides n m).inv_mem hσ)).mpr hx) h

theorem pt_on {Φ : Equiv.Perm (Fin n) → ℝ} (A : Finset (Fin n)) (x : Fin n) :
    avg n m (fun σ => Φ σ * on x (σ • A)) = ∑ z ∈ A, pt m Φ x z := by
  unfold pt
  rw [← avg_sum]
  refine avg_congr fun σ _ => ?_
  rw [← mul_sum]
  congr 1
  unfold on
  by_cases h : x ∈ σ • A
  · rw [ite_eq_left h]
    rw [mem_smul_iff] at h
    rw [sum_eq_single (σ⁻¹ x) (fun z _ hz => ite_eq_right fun h => hz (by rw [← h]; exact (σ.symm_apply_apply z).symm)) fun h' => absurd h h',
      ite_eq_left (show σ (σ⁻¹ x) = x from σ.apply_symm_apply x)]
  · rw [ite_eq_right h]
    exact (sum_eq_zero fun z hz => ite_eq_right fun h' => h (by rw [← h']; exact mem_smul'.mpr hz)).symm

theorem pt_mono {Φ Ψ : Equiv.Perm (Fin n) → ℝ} (h : ∀ σ ∈ sides n m, Φ σ ≤ Ψ σ) (x z : Fin n) : pt m Φ x z ≤ pt m Ψ x z :=
  avg_mono fun σ hσ => mul_le_mul_of_nonneg_right (h σ hσ) (by split <;> norm_num)

theorem pt_nonneg {Φ : Equiv.Perm (Fin n) → ℝ} (h : ∀ σ ∈ sides n m, 0 ≤ Φ σ) (x z : Fin n) : 0 ≤ pt m Φ x z :=
  avg_nonneg fun σ hσ => mul_nonneg (h σ hσ) (by split <;> norm_num)

theorem pt_one {I : Finset (Fin n)} (hI : IsSide n m I) {x z : Fin n} (hx : x ∈ I) (hz : z ∈ I) : I.card * pt m (fun _ => 1) x z = 1 := by
  have h := pt_sum hI hx fun _ => (1 : ℝ)
  rw [avg_const, sum_congr rfl fun z' hz' => pt_swap (Φ := fun _ => (1 : ℝ)) (z' := z) ((side_iff hI hz').mp hz) fun _ _ => rfl,
    sum_const, nsmul_eq_mul] at h
  exact h

theorem pt_sub (Φ Ψ : Equiv.Perm (Fin n) → ℝ) (x z : Fin n) : pt m (fun σ => Φ σ - Ψ σ) x z = pt m Φ x z - pt m Ψ x z := by
  unfold pt; rw [← avg_sub]; exact avg_congr fun σ _ => by ring

/-- a function that is invariant under exchanges inside `A` and inside the rest of the side, `z ∈ A`, `z' ∉ A` -/
structure Two (m : ℕ) (I A : Finset (Fin n)) (Φ : Equiv.Perm (Fin n) → ℝ) (x : Fin n) (e₁ e₂ : ℝ) : Prop where
  hI : IsSide n m I
  hA : A ⊆ I
  hx : x ∈ I
  h1 : ∀ z ∈ A, pt m Φ x z = e₁
  h2 : ∀ z ∈ I \ A, pt m Φ x z = e₂

namespace Two
variable {I A A₀ : Finset (Fin n)} {Φ : Equiv.Perm (Fin n) → ℝ} {x : Fin n} {e₁ e₂ : ℝ} (w : Two m I A Φ x e₁ e₂)
include w

theorem card_le : A.card ≤ I.card := card_le_card w.hA
theorem I0 : (0 : ℝ) < I.card := by exact_mod_cast card_pos.mpr ⟨x, w.hx⟩

theorem mean : avg n m Φ = A.card * e₁ + (I.card - A.card) * e₂ := by
  rw [← pt_sum w.hI w.hx, ← sum_sdiff w.hA, sum_congr rfl w.h1, sum_congr rfl w.h2, sum_const, sum_const, card_sdiff_of_subset w.hA,
    nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub w.card_le]; ring

/-- the covariance with the event that `x` lies in a smaller or a larger set -/
theorem cov (h : A₀ ⊆ A ∨ A ⊆ A₀) (h0 : A₀ ⊆ I) : avg n m (fun σ => Φ σ * on x (σ • A₀)) - A₀.card / I.card * avg n m Φ =
    (if A₀.card ≤ A.card then (A₀.card : ℝ) * (I.card - A.card) else A.card * (I.card - A₀.card)) / I.card * (e₁ - e₂) := by
  have i0 := w.I0
  rw [pt_on, w.mean]
  by_cases hc : A₀.card ≤ A.card
  · have hs : A₀ ⊆ A := h.elim id fun h => (eq_of_subset_of_card_le h hc).ge
    rw [ite_eq_left hc, sum_congr rfl fun z hz => w.h1 z (hs hz), sum_const, nsmul_eq_mul]
    field_simp; ring
  · have hs : A ⊆ A₀ := h.elim (fun h => absurd (card_le_card h) hc) id
    rw [ite_eq_right hc, ← sum_sdiff hs, sum_congr rfl w.h1, sum_congr rfl fun z hz => w.h2 z (sdiff_subset_sdiff h0 le_rfl hz), sum_const,
      sum_const, card_sdiff_of_subset hs, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (card_le_card hs)]
    field_simp; ring

/-- `|α| ≤ C E|Φ - s|` -/
theorem abs_le (s : ℝ) (hA0 : 0 < A.card) (hA1 : A.card < I.card) :
    |e₁ - e₂| ≤ (1 / A.card + 1 / (I.card - A.card)) * avg n m fun σ => |Φ σ - s| := by
  have a0 : (0 : ℝ) < A.card := by exact_mod_cast hA0
  have a1 : (0 : ℝ) < I.card - A.card := by rw [sub_pos]; exact_mod_cast hA1
  have i0 := w.I0
  have cs : ∀ z ∈ I, pt m (fun _ => s) x z = s / I.card := fun z hz => by
    have := pt_one w.hI w.hx hz
    have e : pt m (fun _ => s) x z = s * pt m (fun _ => 1) x z := by unfold pt; rw [← avg_mul]; exact avg_congr fun σ _ => by ring
    rw [e, eq_div_iff i0.ne', mul_assoc, mul_comm (pt m _ x z), this, mul_one]
  have key : ∀ z ∈ I, |pt m Φ x z - s / I.card| ≤ pt m (fun σ => |Φ σ - s|) x z := fun z hz => by
    rw [← cs z hz, ← pt_sub]
    refine (Greedy.abs_avg_le _).trans_eq (avg_congr fun σ _ => ?_)
    rw [abs_mul]; congr 1; split <;> simp
  have pn : ∀ z ∈ I, 0 ≤ pt m (fun σ => |Φ σ - s|) x z := fun z _ => pt_nonneg (fun _ _ => abs_nonneg _) x z
  have b1 : A.card * |e₁ - s / I.card| ≤ avg n m fun σ => |Φ σ - s| := by
    rw [← nsmul_eq_mul, ← sum_const, ← pt_sum w.hI w.hx]
    exact (sum_le_sum fun z hz => by rw [← w.h1 z hz]; exact key z (w.hA hz)).trans (sum_le_sum_of_subset_of_nonneg w.hA fun z hz _ => pn z hz)
  have b2 : (I.card - A.card) * |e₂ - s / I.card| ≤ avg n m fun σ => |Φ σ - s| := by
    rw [← Nat.cast_sub w.card_le, ← card_sdiff_of_subset w.hA, ← nsmul_eq_mul, ← sum_const, ← pt_sum w.hI w.hx]
    exact (sum_le_sum fun z hz => by rw [← w.h2 z hz]; exact key z (mem_sdiff.mp hz).1).trans
      (sum_le_sum_of_subset_of_nonneg sdiff_subset fun z hz _ => pn z hz)
  have b1' := (le_div_iff₀' a0).mpr b1
  have b2' := (le_div_iff₀' a1).mpr b2
  calc |e₁ - e₂| = |(e₁ - s / I.card) - (e₂ - s / I.card)| := by congr 1; ring
    _ ≤ |e₁ - s / I.card| + |e₂ - s / I.card| := abs_sub _ _
    _ ≤ _ := add_le_add b1' b2'
    _ = _ := by ring

end Two

/-! ## Acceptance along the chain -/

namespace Frame
variable (s : Frame r n t u d m K L)
include s

theorem B5 : 5 * ((r - 1) * L) + 15 ≤ K := by
  have := s.hK; have := s.hr
  have : 5 * ((r - 1) * L + r) ≤ (r + 2) * ((r - 1) * L + r) := by gcongr; omega
  omega
theorem Bd : 5 * ((r - 1) * L) + 15 + (u + t - 1) + K ≤ d := by
  have := s.he; have := s.hr
  have : 5 * ((r - 1) * L + r) ≤ (r + 2) * ((r - 1) * L + r) := by gcongr; omega
  omega
theorem LB : L ≤ (r - 1) * L := Nat.le_mul_of_pos_left _ (by have := s.hr; omega)
theorem K3 : 3 * K + t ≤ m := by
  have := s.hm; have := s.hr
  have : 3 * K ≤ r * K := by gcongr
  omega
theorem N3 : 3 * (d - K) + m ≤ n + (t + u) := by
  have := s.hN; have := s.hr; have := s.hKd
  have : (3 : ℤ) * (d - K) ≤ r * (d - K) := by gcongr <;> omega
  omega
theorem N3' : 2 * (d - K) + 5 * ((r - 1) * L) + 15 + m ≤ n + 1 := by
  have := s.N3; have := s.Bd; have := s.ht; omega
end Frame

theorem mem_startS {a : ℕ} (ha : a ≤ d) {x : Fin n} : x ∈ start n m d a ↔ (x.val < m ∧ x.val < a) ∨ (m ≤ x.val ∧ x.val < m + (d - a)) := by
  rw [mem_start]; omega

namespace Test
variable (f : Test n m d K ((r - 1) * L) L) (s : Frame r n t u d m K L)
include s

theorem acc_pred {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ sides n m) {l : ℤ} (h1 : -(((r - 1) * L : ℕ) : ℤ) + 1 < l) (h2 : l ≤ L)
    (h : f.acc l (chain m d σ (rank K l))) : f.acc (l - 1) (chain m d σ (rank K (l - 1))) := by
  have b1 := s.B5; have b2 := s.Bd; have b3 := s.LB; have b4 := s.K3; have b5 := s.N3'
  have e1 : ((rank K l : ℕ) : ℤ) = K + l := by unfold rank; omega
  have e2 : ((rank K (l - 1) : ℕ) : ℤ) = K + l - 1 := by unfold rank; omega
  have hs : start n m d (rank K l) ∈ slice n m d (rank K l) := start_mem_slice (by omega) (by omega) (by omega) (by omega)
  obtain ⟨c1, c2⟩ := mem_slice.mp (smul_slice hσ hs)
  let x : Fin n := ⟨rank K l - 1, by omega⟩
  let y : Fin n := ⟨m + (d - rank K l), by omega⟩
  have hx : x.val < m := by simp only [x]; omega
  have hy : ¬ y.val < m := by simp only [y]; omega
  have key := f.step l _ (σ x) (σ y) h1 h2 (by rw [chain_eq]; exact c1) (by rw [chain_eq, c2]; exact e1) h
    (by rw [chain_eq, mem_smul', mem_startS (by omega)]; simp only [x]; omega) ((hσ x).mpr hx)
    (by rw [chain_eq, mem_smul', mem_startS (by omega)]; simp only [y]; omega) (not_lt.mp (mt (hσ y).mp hy))
  convert key using 1
  rw [chain_eq, chain_eq, ← Greedy.smul_erase', ← Greedy.smul_insert']
  congr 1; ext z
  rw [mem_insert, mem_erase, mem_startS (by omega), mem_startS (by omega), Ne, Fin.ext_iff, Fin.ext_iff]
  simp only [x, y]; omega

/-- the cutoff of a test is its largest accepted offset -/
theorem le_cut {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ sides n m) {l : ℤ} (h1 : -(((r - 1) * L : ℕ) : ℤ) < l) (h2 : l ≤ L) :
    l ≤ f.cut σ ↔ f.acc l (chain m d σ (rank K l)) := by
  classical
  unfold cut
  refine down_card (fun l => f.acc l (chain m d σ (rank K l))) (fun i k hi hik hk h => ?_) h1 h2
  obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hik)
  have : ∀ p : ℕ, p ≤ q → f.acc (k - p) (chain m d σ (rank K (k - p))) := by
    intro p
    induction p with
    | zero => intro _; simpa using h
    | succ p ih =>
      intro hp
      have := f.acc_pred s hσ (by omega) (by omega) (ih (by omega))
      rwa [show k - ((p + 1 : ℕ) : ℤ) = k - p - 1 by push_cast; ring]
  have := this q le_rfl
  rwa [show k - (q : ℤ) = i by omega] at this

end Test
end Last
