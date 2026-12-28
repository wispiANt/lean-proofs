module

public import FixedProof.Locate.Slice
public import Joined.Last.Avg

@[expose] public section

/-!
# Neighbourhoods, Lemma 53 (b)

`nb F` contains the members and all sets that arise from a member by one exchange.
-/

open Finset LastTools
open scoped BigOperators

namespace Locate

variable {n d : ℕ}

/-- `F` and all sets that arise from members by one exchange -/
def nb (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  univ.filter fun X => X ∈ F ∨ ∃ Y ∈ F, ∃ a ∈ Y, ∃ b, b ∉ Y ∧ X = insert b (Y.erase a)

lemma mem_nb {F : Finset (Finset (Fin n))} {X : Finset (Fin n)} :
    X ∈ nb F ↔ X ∈ F ∨ ∃ Y ∈ F, ∃ a ∈ Y, ∃ b, b ∉ Y ∧ X = insert b (Y.erase a) := by unfold nb; simp

lemma subset_nb (F : Finset (Finset (Fin n))) : F ⊆ nb F := fun _ h => mem_nb.2 (Or.inl h)

lemma nb_shifted {F : Finset (Finset (Fin n))} (h : Last.Shifted F) : Last.Shifted (nb F) := by
  intro X hX x y hxy hx hy
  rcases mem_nb.1 hX with hF | ⟨Y, hY, a, ha, b, hb, rfl⟩
  · exact subset_nb F (h X hF x y hxy hx hy)
  have hyb : y ≠ b := fun e => hy (e ▸ mem_insert_self _ _)
  have hab : a ≠ b := fun e => hb (e ▸ ha)
  by_cases hxb : x = b
  · subst hxb
    by_cases hya : y = a
    · subst hya
      refine subset_nb F ?_
      convert hY using 1
      ext z; simp only [mem_insert, mem_erase]; grind
    · have hyY : y ∉ Y := fun hc => hy (mem_insert_of_mem (mem_erase.2 ⟨hya, hc⟩))
      refine mem_nb.2 (Or.inr ⟨Y, hY, a, ha, y, hyY, ?_⟩)
      ext z; simp only [mem_insert, mem_erase]; grind
  · have hxY : x ∈ Y ∧ x ≠ a := by
      rcases mem_insert.1 hx with e | e
      · exact absurd e hxb
      · exact ⟨mem_of_mem_erase e, ne_of_mem_erase e⟩
    by_cases hya : y = a
    · subst hya
      refine mem_nb.2 (Or.inr ⟨Y, hY, x, hxY.1, b, hb, ?_⟩)
      ext z; simp only [mem_insert, mem_erase]; grind
    · have hyY : y ∉ Y := fun hc => hy (mem_insert_of_mem (mem_erase.2 ⟨hya, hc⟩))
      refine mem_nb.2 (Or.inr ⟨_, h Y hY x y hxy hxY.1 hyY, a, ?_, b, ?_, ?_⟩)
      · simp only [mem_insert, mem_erase]; exact Or.inr ⟨fun e => hxY.2 e.symm, ha⟩
      · simp only [mem_insert, mem_erase]; push Not; exact ⟨fun e => hyb e.symm, fun _ => hb⟩
      · ext z; simp only [mem_insert, mem_erase]; grind

lemma nb_feasible {r t : ℕ} {F : Finset (Finset (Fin n))} (h : Last.Feasible r t F) : Last.Feasible r (t - r) (nb F) := by
  intro X hX
  have : ∀ i, ∃ Y ∈ F, (X i \ Y).card ≤ 1 := fun i => by
    rcases mem_nb.1 (hX i) with hF | ⟨Y, hY, a, ha, b, hb, e⟩
    · exact ⟨_, hF, by simp⟩
    · refine ⟨Y, hY, (card_le_card (t := {b}) fun z hz => ?_).trans (card_singleton b).le⟩
      rw [e] at hz; simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton] at hz ⊢; tauto
  choose Y hY hc using this
  have h1 := h Y hY
  have h2 : (univ.biUnion X).card ≤ (univ.biUnion Y).card + r := by
    have : univ.biUnion X ⊆ univ.biUnion Y ∪ univ.biUnion fun i => X i \ Y i := fun z hz => by
      obtain ⟨i, -, hi⟩ := mem_biUnion.1 hz
      by_cases hz : z ∈ Y i
      · exact mem_union_left _ (mem_biUnion.2 ⟨i, mem_univ _, hz⟩)
      · exact mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ _, mem_sdiff.2 ⟨hi, hz⟩⟩)
    refine (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    exact card_biUnion_le.trans ((sum_le_sum fun i _ => hc i).trans (by simp))
  have h3 : (univ.biUnion X).card ≤ n := (card_le_univ _).trans (by simp)
  omega

/-- the `i`-neighbourhood -/
def nbi (F : Finset (Finset (Fin n))) (i : ℕ) : Finset (Finset (Fin n)) := nb^[i] F

lemma nbi_succ (F : Finset (Finset (Fin n))) (i : ℕ) : nbi F (i + 1) = nb (nbi F i) := Function.iterate_succ_apply' _ _ _

lemma nbi_shifted {F : Finset (Finset (Fin n))} (h : Last.Shifted F) (i : ℕ) : Last.Shifted (nbi F i) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [nbi_succ]; exact nb_shifted ih

lemma nbi_feasible {r t : ℕ} {F : Finset (Finset (Fin n))} (h : Last.Feasible r t F) (i : ℕ) : Last.Feasible r (t - r * i) (nbi F i) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [nbi_succ, Nat.mul_succ, ← Nat.sub_sub]; exact nb_feasible ih

lemma nbi_mono (F : Finset (Finset (Fin n))) {i j : ℕ} (h : i ≤ j) : nbi F i ⊆ nbi F j := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => rw [nbi_succ]; exact ih.trans (subset_nb _)

lemma ind_mono {F G : Finset (Finset (Fin n))} (h : F ⊆ G) (X : Finset (Fin n)) : Last.ind F X ≤ Last.ind G X := by
  unfold Last.ind; split
  · rename_i hX; rw [if_pos (h hX)]
  · split <;> norm_num

/-- the mean is invariant under a permutation of the labels -/
lemma E_perm (σ : Equiv.Perm (Fin n)) (g : Finset (Fin n) → ℝ) : E d (fun X => g (X.map σ.toEmbedding)) = E d g := by
  unfold E smean
  refine expect_bij' (fun X _ => X.map σ.toEmbedding) (fun X _ => X.map σ.symm.toEmbedding) ?_ ?_ ?_ ?_ ?_
  · intro X hX; rw [mem_powersetCard] at hX ⊢; exact ⟨subset_univ _, by rw [card_map]; exact hX.2⟩
  · intro X hX; rw [mem_powersetCard] at hX ⊢; exact ⟨subset_univ _, by rw [card_map]; exact hX.2⟩
  · intro X _; ext z; simp
  · intro X _; ext z; simp
  · intro X _; rfl

/-- one step: `E g₁ - E g ≥ E g (1_x - 1_y)` -/
lemma nb_gain (F : Finset (Finset (Fin n))) (x y : Fin n) :
    E d (Last.ind F) + E d (fun X => Last.ind F X * (one x X - one y X)) ≤ E d (Last.ind (nb F)) := by
  by_cases hxy : x = y
  · subst hxy
    have : E d (fun X => Last.ind F X * (one x X - one x X)) = 0 := by
      rw [E_congr (g := fun _ => 0 * (0 : ℝ)) fun X _ => by ring, E_mul, zero_mul]
    rw [this, add_zero]; exact E_mono fun X _ => ind_mono (subset_nb F) X
  let u : Finset (Fin n) → ℝ := fun X => if x ∈ X ∧ y ∉ X then Last.ind F X else 0
  let v : Finset (Fin n) → ℝ := fun X => if y ∈ X ∧ x ∉ X then Last.ind F X else 0
  have e1 : E d (fun X => Last.ind F X * (one x X - one y X)) = E d u - E d v := by
    rw [← E_sub]; refine E_congr fun X _ => ?_
    simp only [u, v, one]; by_cases h1 : x ∈ X <;> by_cases h2 : y ∈ X <;> simp [h1, h2]
  have e2 : E d u = E d fun X => u (X.map (Equiv.swap x y).toEmbedding) := (E_perm _ _).symm
  rw [e1, e2, ← E_sub, ← E_add]
  refine E_mono fun X _ => ?_
  have m1 : x ∈ X.map (Equiv.swap x y).toEmbedding ↔ y ∈ X := by
    rw [mem_map_equiv]; simp
  have m2 : y ∈ X.map (Equiv.swap x y).toEmbedding ↔ x ∈ X := by
    rw [mem_map_equiv]; simp
  simp only [u, v, m1, m2]
  by_cases h : y ∈ X ∧ x ∉ X
  · rw [if_pos h, if_pos h]
    have : Last.ind F (X.map (Equiv.swap x y).toEmbedding) ≤ Last.ind (nb F) X := by
      unfold Last.ind
      split
      · rename_i hF
        rw [if_pos (mem_nb.2 (Or.inr ⟨_, hF, x, m1.2 h.1, y, fun hc => h.2 (m2.1 hc), ?_⟩))]
        ext z
        rw [mem_insert, mem_erase, mem_map_equiv, Equiv.symm_swap]
        by_cases z1 : z = x
        · subst z1; simp [h.2, hxy]
        · by_cases z2 : z = y
          · subst z2; simp [h.1]
          · rw [Equiv.swap_apply_of_ne_of_ne z1 z2]; simp [z1, z2]
      · split <;> norm_num
    linarith
  · rw [if_neg h, if_neg h]; linarith [ind_mono (subset_nb F) X]

/-- selected fraction of a set of labels -/
noncomputable def frac (P X : Finset (Fin n)) : ℝ := (∑ x ∈ P, one x X) / P.card

lemma frac_mem (P X : Finset (Fin n)) : 0 ≤ frac P X ∧ frac P X ≤ 1 := by
  have h1 : 0 ≤ ∑ x ∈ P, one x X := sum_nonneg fun x _ => by unfold one; split <;> norm_num
  have h2 : ∑ x ∈ P, one x X ≤ P.card := (sum_le_sum fun x _ => (by unfold one; split <;> norm_num : one x X ≤ 1)).trans_eq (by simp)
  exact ⟨div_nonneg h1 (Nat.cast_nonneg _), div_le_one_of_le₀ h2 (Nat.cast_nonneg _)⟩

/-- the same averaged over two sets of labels -/
lemma nb_gain_avg (F : Finset (Finset (Fin n))) {P Q : Finset (Fin n)} (hP : P.Nonempty) (hQ : Q.Nonempty) :
    E d (Last.ind F) + E d (fun X => Last.ind F X * (frac P X - frac Q X)) ≤ E d (Last.ind (nb F)) := by
  have p0 : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  have q0 : (0 : ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  have h := sum_le_sum fun x (_ : x ∈ P) => sum_le_sum fun y (_ : y ∈ Q) => nb_gain (d := d) F x y
  simp only [sum_const, nsmul_eq_mul, sum_add_distrib] at h
  have e : ∑ x ∈ P, ∑ y ∈ Q, E d (fun X => Last.ind F X * (one x X - one y X)) = P.card * Q.card * E d (fun X => Last.ind F X * (frac P X - frac Q X)) := by
    rw [← E_mul]
    simp only [← E_sum]
    refine E_congr fun X _ => ?_
    simp only [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
    unfold frac; field_simp
  rw [e] at h
  have : (P.card * Q.card : ℝ) * (E d (Last.ind F) + E d (fun X => Last.ind F X * (frac P X - frac Q X))) ≤ P.card * Q.card * E d (Last.ind (nb F)) := by linarith
  exact le_of_mul_le_mul_left this (by positivity)

/-- the probability that the selected fraction is not near `p` -/
lemma frac_tail (hd : d ≤ n) {P : Finset (Fin n)} (hP : P.Nonempty) {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    E d (fun X => if y ≤ |frac P X - d / n| then 1 else 0) ≤ 2 * Real.exp (-(y ^ 2 * P.card / 12)) := by
  have p0 : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  have n0 : (0 : ℝ) < n := by
    have : P.card ≤ n := (card_le_univ _).trans (by simp)
    have := hP.card_pos; exact_mod_cast (by omega : 0 < n)
  have pn : (P.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ P).trans (by simp)
  let c : Fin n → ℝ := fun x => ((if x ∈ P then 1 else 0) - P.card / n) / P.card
  have c0 : ∑ x, c x = 0 := by
    simp only [c, ← sum_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_mem, univ_inter]
    field_simp; simp
  have c1 : ∀ x, |c x| ≤ 1 / P.card := fun x => by
    simp only [c]; rw [abs_div, abs_of_pos p0]; gcongr
    have : (P.card : ℝ) / n ≤ 1 := by rw [div_le_one n0]; exact pn
    have : 0 ≤ (P.card : ℝ) / n := by positivity
    rw [abs_le]; split <;> constructor <;> linarith
  have c2 : ∑ x, c x ^ 2 ≤ 1 / P.card := by
    have : ∀ x, c x ^ 2 = ((if x ∈ P then 1 else 0) * (1 - 2 * (P.card / n)) + (P.card / n : ℝ) ^ 2) / P.card ^ 2 := fun x => by
      simp only [c]; split <;> ring
    simp only [this, ← sum_div, sum_add_distrib, ← sum_mul, sum_ite_mem, univ_inter, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [div_le_div_iff₀ (by positivity) p0]
    have h1 : (n : ℝ) * (P.card / n) ^ 2 = P.card * (P.card / n) := by field_simp
    rw [h1]
    have : 0 ≤ (P.card : ℝ) * (P.card / n) := by positivity
    nlinarith
  have fr : ∀ X : Finset (Fin n), X.card = d → frac P X - d / n = ∑ x ∈ X, c x := fun X hX => by
    simp only [c]
    rw [← sum_div, sum_sub_distrib, sum_const, hX, nsmul_eq_mul]
    have : ∑ x ∈ P, one x X = ∑ x ∈ X, if x ∈ P then (1 : ℝ) else 0 := by
      unfold one; rw [sum_ite_mem, sum_ite_mem, inter_comm]
    unfold frac; rw [this]; field_simp
  have key := sprob_abs_linear (M := (univ : Finset (Fin n))) (k := d) (by simpa using hd) (c := c) c0 (L := 1 / P.card) (by positivity) (fun x _ => c1 x) hy.le
  have e1 : E d (fun X => if y ≤ |frac P X - d / n| then (1 : ℝ) else 0) = sprob univ d fun X => y ≤ |∑ x ∈ X, c x| := by
    unfold sprob; refine E_congr fun X hX => ?_; rw [fr X hX]
  rw [e1]
  have ex0 : 0 ≤ 2 * Real.exp (-(y ^ 2 * P.card / 12)) := by positivity
  rw [card_univ, Fintype.card_fin] at key
  have s0 : 0 ≤ ∑ x, c x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  by_cases hV : 0 < (d : ℝ) / n * ∑ x, c x ^ 2
  · refine key.trans ?_
    gcongr
    have v1 : (d : ℝ) / n * ∑ x, c x ^ 2 ≤ 1 / P.card := by
      have : (d : ℝ) / n ≤ 1 := by rw [div_le_one n0]; exact_mod_cast hd
      calc _ ≤ 1 * ∑ x, c x ^ 2 := by gcongr
        _ ≤ _ := by rw [one_mul]; exact c2
    have : y ^ 2 * P.card ≤ min (y ^ 2 / ((d : ℝ) / n * ∑ x, c x ^ 2)) (y / (1 / P.card)) := by
      refine le_min ?_ ?_
      · rw [le_div_iff₀ hV]
        calc _ ≤ y ^ 2 * P.card * (1 / P.card) := by gcongr
          _ = y ^ 2 := by field_simp
      · rw [div_div_eq_mul_div, div_one]; gcongr; nlinarith
    linarith
  · have z : ∀ X : Finset (Fin n), X.card = d → ∑ x ∈ X, c x = 0 := fun X hX => by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · rw [card_eq_zero.1 (hX.trans h0)]; simp
      · have dp : 0 < (d : ℝ) / n := div_pos (by exact_mod_cast h0) n0
        have : ∑ x, c x ^ 2 = 0 := le_antisymm (by by_contra h; exact hV (mul_pos dp (not_le.1 h))) s0
        have := (sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (c x)).1 this
        exact sum_eq_zero fun x _ => pow_eq_zero_iff (by norm_num) |>.1 (this x (mem_univ x))
    refine le_trans (le_of_eq ?_) ex0
    unfold sprob
    have := E_congr (n := n) (d := d) (f := fun X => if y ≤ |∑ x ∈ X, c x| then (1 : ℝ) else 0) (g := fun _ => 0) fun X hX => by
      rw [z X hX, abs_zero, if_neg (not_le.2 hy)]
    exact this.trans (E_const hd 0)

lemma ladder {ε g : ℝ} (hε : 0 ≤ ε) (g0 : 0 ≤ g) {e : ℕ → ℝ} (e0 : 0 ≤ e 0) {s : ℕ} (hs : s * ε ≤ 1 / 2) (h : ∀ i < s, e i * (1 - ε) + g ≤ e (i + 1)) :
    ∀ i ≤ s, i * (1 - i * ε) * g ≤ e i := by
  intro i
  induction i with
  | zero => intro _; simpa using e0
  | succ i ih =>
    intro hi
    refine le_trans ?_ (h i (by omega))
    have h1 := ih (by omega)
    have s1 : ((i + 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast hi
    have h2 : ((i + 1 : ℕ) : ℝ) * ε ≤ 1 / 2 := (by gcongr : _ ≤ (s : ℝ) * ε).trans hs
    push_cast at h2 ⊢
    have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have e1 : 0 ≤ i * ε := by positivity
    have h3 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 - ε)
    have : (i + 1) * (1 - (i + 1) * ε) * g ≤ i * (1 - i * ε) * g * (1 - ε) + g := by
      have : i * (1 - i * ε) * g * (1 - ε) + g - (i + 1) * (1 - (i + 1) * ε) * g = (i * ε + ε + i * ε * (i * ε)) * g := by ring
      have : 0 ≤ (i * ε + ε + i * ε * (i * ε)) * g := by positivity
      linarith
    linarith

/-- **Lemma 53 (b)**, with the constant 12288 in the exponent. `b` is a lower bound of `m_f(x) - m_f(y)`, `x ∈ P`, `y ∈ Q`. -/
theorem nbi_gain (hd : d ≤ n) (F : Finset (Finset (Fin n))) {P Q : Finset (Fin n)} {m : ℕ} (hm : 1 ≤ m) (hP : m ≤ P.card) (hQ : m ≤ Q.card) {b : ℝ}
    (hb : ∀ x ∈ P, ∀ y ∈ Q, b ≤ cen d (Last.ind F) x - cen d (Last.ind F) y) {s : ℕ} (hs : 1 ≤ s) :
    s / 2 * (b - 4 * Real.exp (-(m / (12288 * s ^ 2)))) ≤ E d (Last.ind (nbi F s)) - E d (Last.ind F) := by
  have s1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hP' : P.Nonempty := card_pos.1 (by omega)
  have hQ' : Q.Nonempty := card_pos.1 (by omega)
  set exc := 4 * Real.exp (-((m : ℝ) / (12288 * s ^ 2))) with hexc
  set y : ℝ := 1 / (32 * s) with hy
  have y0 : 0 < y := by positivity
  have y1 : y ≤ 1 := by rw [hy, div_le_one (by positivity)]; linarith
  let e : ℕ → ℝ := fun i => E d (Last.ind (nbi F i)) - E d (Last.ind F)
  have e0 : ∀ i, 0 ≤ e i := fun i => sub_nonneg.2 (E_mono fun X _ => ind_mono (nbi_mono F (Nat.zero_le i)) X)
  have tl : ∀ R : Finset (Fin n), R.Nonempty → m ≤ R.card → E d (fun X => if y ≤ |frac R X - d / n| then (1 : ℝ) else 0) ≤ exc / 2 := fun R hR hc => by
    refine (frac_tail hd hR y0 y1).trans ?_
    have hc' : (m : ℝ) ≤ R.card := by exact_mod_cast hc
    have : (m : ℝ) / (12288 * s ^ 2) ≤ y ^ 2 * R.card / 12 := by
      have e1 : (m : ℝ) / (12288 * s ^ 2) = y ^ 2 * m / 12 := by
        rw [hy, div_pow, mul_pow, div_mul_eq_mul_div, div_div, one_pow, one_mul]; congr 1; ring
      rw [e1]; gcongr
    have := Real.exp_le_exp.2 (neg_le_neg this)
    linarith
  rcases lt_or_ge b exc with hlt | hge
  · have : s / 2 * (b - exc) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    exact this.trans (e0 s)
  have p0 : (0 : ℝ) < P.card := by exact_mod_cast hP'.card_pos
  have q0 : (0 : ℝ) < Q.card := by exact_mod_cast hQ'.card_pos
  have hbar : b ≤ E d fun X => Last.ind F X * (frac P X - frac Q X) := by
    have h := sum_le_sum fun x (hx : x ∈ P) => sum_le_sum fun y (hy : y ∈ Q) => hb x hx y hy
    simp only [sum_const, nsmul_eq_mul] at h
    have e : ∑ x ∈ P, ∑ y ∈ Q, (cen d (Last.ind F) x - cen d (Last.ind F) y) = P.card * Q.card * E d (fun X => Last.ind F X * (frac P X - frac Q X)) := by
      unfold cen
      simp only [← E_sub, ← E_sum]
      rw [← E_mul]
      refine E_congr fun X _ => ?_
      have : ∀ x y, Last.ind F X * (one x X - d / n) - Last.ind F X * (one y X - d / n) = Last.ind F X * (one x X - one y X) := fun x y => by ring
      simp only [this, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
      unfold frac; field_simp
    rw [e] at h
    have : (P.card * Q.card : ℝ) * b ≤ P.card * Q.card * E d (fun X => Last.ind F X * (frac P X - frac Q X)) := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  have step : ∀ i < s, e i * (1 - 1 / (16 * s)) + (b - exc) ≤ e (i + 1) := fun i _ => by
    have g := nb_gain_avg (d := d) (nbi F i) hP' hQ'
    rw [← nbi_succ] at g
    have low : E d (fun X => Last.ind F X * (frac P X - frac Q X)) - 1 / (16 * s) * e i - exc ≤ E d fun X => Last.ind (nbi F i) X * (frac P X - frac Q X) := by
      have t1 := tl P hP' hP
      have t2 := tl Q hQ' hQ
      have : E d (fun X => Last.ind F X * (frac P X - frac Q X)) - 1 / (16 * s) * e i -
          (E d (fun X => if y ≤ |frac P X - d / n| then (1 : ℝ) else 0) + E d (fun X => if y ≤ |frac Q X - d / n| then (1 : ℝ) else 0)) ≤
          E d fun X => Last.ind (nbi F i) X * (frac P X - frac Q X) := by
        simp only [e]
        rw [← E_sub, ← E_mul, ← E_add, ← E_sub, ← E_sub]
        refine E_mono fun X _ => ?_
        have i1 := ind_mono (nbi_mono F (Nat.zero_le i)) X
        have i2 := Last.ind_nonneg F X
        have i3 := Last.ind_le_one (nbi F i) X
        have f1 := frac_mem P X
        have f2 := frac_mem Q X
        have i4 : Last.ind F X = Last.ind (nbi F 0) X := rfl
        set u := Last.ind (nbi F i) X - Last.ind F X with hu
        have u0 : 0 ≤ u := by rw [hu, i4]; linarith
        have u1 : u ≤ 1 := by linarith
        have main : -(1 / (16 * s) * u) - ((if y ≤ |frac P X - d / n| then (1 : ℝ) else 0) + (if y ≤ |frac Q X - d / n| then (1 : ℝ) else 0)) ≤ u * (frac P X - frac Q X) := by
          have s0 : 0 ≤ 1 / (16 * (s : ℝ)) * u := by positivity
          have low1 : -u ≤ u * (frac P X - frac Q X) := by nlinarith
          split
          · split <;> linarith
          · split
            · linarith
            · rename_i h1 h2
              push Not at h1 h2
              have h3 := (abs_lt.1 h1).1
              have h4 := (abs_lt.1 h2).2
              have : 1 / (16 * (s : ℝ)) = 2 * y := by rw [hy]; field_simp; norm_num
              rw [this]; nlinarith
        have : Last.ind (nbi F i) X * (frac P X - frac Q X) = Last.ind F X * (frac P X - frac Q X) + u * (frac P X - frac Q X) := by rw [hu]; ring
        linarith
      linarith
    simp only [e] at low ⊢; linarith
  have := ladder (ε := 1 / (16 * s)) (g := b - exc) (by positivity) (by linarith) (e0 0) (s := s) (by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith) step s le_rfl
  refine le_trans ?_ this
  have h5 : (s : ℝ) * (1 / (16 * s)) = 1 / 16 := by field_simp
  rw [h5]
  have : 0 ≤ s * (b - exc) := mul_nonneg (by linarith) (by linarith)
  linarith

end Locate
