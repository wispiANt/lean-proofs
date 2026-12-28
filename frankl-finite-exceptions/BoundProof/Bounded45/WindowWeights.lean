module

public import BoundProof.First45.Weights
public import BoundProof.First45.Label

@[expose] public section

/-! A finite cut grid for the weighting in Lemma 4.4. This grid can meet
either end of the ground set, as happens with bounded t/r. -/

open Finset First45
open scoped BigOperators

namespace Bounded45

/-- The loss from discarding sets with too many points in the cut window.
When the window has size at most `L*r` and `r*d/n` is bounded, the
coefficient of the uniform layer is made small by raising the threshold. -/
theorem windowDiscard_le {V Z : Finset ℕ} (hZ : Z ⊆ V) {d : ℕ} (hd : d ≤ V.card)
    {y : ℝ} (hy : 0 < y) :
    (((V.powersetCard d).filter fun X => y ≤ ((X ∩ Z).card : ℝ)).card : ℝ) ≤
      (d * Z.card / V.card / y) * (V.card.choose d : ℝ) := by
  classical
  have hmean := avg_mean hZ hd
  rw [LastStretch.avg] at hmean
  have hsum := (div_eq_iff (LastStretch.choose_pos' hd).ne').mp hmean
  refine (markov (V.powersetCard d) (fun X => ((X ∩ Z).card : ℝ))
    (fun _ _ => Nat.cast_nonneg _) hy hsum.le).trans_eq ?_
  ring

/-- Every cut outside the common window has strictly positive error on
every retained member, so a witness cut cannot lie there. -/
theorem error_pos_outside {γ H : ℝ} {r n N J h : ℕ} {X : Finset ℕ}
    (hγ : 0 < γ) (hr : 0 < r) (hmax : h ≤ n)
    (hX : ∃ j ≤ J, r * j ≤ N ∧ GoodG γ r n N (N - r * j) H X)
    (hout : (h : ℝ) < (N : ℝ) - r * J - r * (H / γ) ∨
      (N : ℝ) + r * (H / γ) < h) :
    0 < U r N X h := by
  obtain ⟨j, hj, hrj, hgood⟩ := hX
  have hp := hgood h hmax
  change _ ≤ U r N X h at hp
  rw [Nat.cast_sub hrj, Nat.cast_mul] at hp
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr
  have hj' : (j : ℝ) ≤ J := by exact_mod_cast hj
  have hsub : (H / γ) * γ = H := div_mul_cancel₀ _ hγ.ne'
  have hdist : (r : ℝ) * (H / γ) < |(h : ℝ) - ((N : ℝ) - r * j)| := by
    rcases hout with hleft | hright
    · have hb := neg_abs_le ((h : ℝ) - ((N : ℝ) - r * j))
      nlinarith [mul_le_mul_of_nonneg_left hj' hr₀.le]
    · linarith [le_abs_self ((h : ℝ) - ((N : ℝ) - r * j)),
        mul_nonneg hr₀.le (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hpos : H < γ * |(h : ℝ) - ((N : ℝ) - r * j)| / r := by
    rw [lt_div_iff₀ hr₀]
    calc
      H * r = ((H / γ) * γ) * r := by rw [hsub]
      _ = γ * (r * (H / γ)) := by ring
      _ < _ := mul_lt_mul_of_pos_left hdist hγ
  linarith

/-- A fixed grid gives step weights in the mirrored-label convention. Grid cuts
below the leftmost cut carry weight zero. The count of cut positions is the
only dimension used in the finite minimax argument. -/
theorem windowWeights {r t n N d m s L : ℕ} {D G : Finset (Finset ℕ)}
    (F : Fam r t n d D) (hr : 0 < r) (hn : N + t = n) (hG : G ⊆ D) (hne : G.Nonempty)
    (cut : Fin m → ℕ) (hcut : ∀ a, L ≤ cut a ∧ cut a ≤ n)
    {b e : ℝ} (hb : ∀ X ∈ G, ∀ a, |U r N X (cut a)| ≤ b)
    (hgrid : ∀ h ≤ n, (∀ X ∈ G, 0 < U r N X h) ∨ ∃ a : Fin m, h ≤ cut a ∧ cut a ≤ h + s)
    (hse : (s : ℝ) ≤ r * e / 2) (hsize : 2 * ((m : ℝ) + 1) * b < r * e / 2) :
    ∃ w : ℕ → ℝ, Monotone w ∧ (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ x < L, w x = 0) ∧
      ∀ X ∈ G, (∑ x ∈ X, w x) ≤ ((∑ x ∈ range n, w x) - t) / r + e := by
  classical
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr
  have htuple (f : Fin r → Finset ℕ) (hf : ∀ i, f i ∈ G) :
      ∃ a : Fin m, ∑ i, U r N (f i) (cut a) ≤ r * e / 2 := by
    obtain ⟨h, hh, hzero⟩ := U_wit F hr hn f fun i => hG (hf i)
    obtain hpos | ⟨a, hlow, hhigh⟩ := hgrid h hh
    · have hspos : 0 < ∑ i, U r N (f i) h :=
        sum_pos (fun i _ => hpos _ (hf i)) ⟨⟨0, hr⟩, mem_univ _⟩
      exact False.elim (hspos.not_ge hzero)
    · refine ⟨a, ?_⟩
      have hsum : ∑ i, (U r N (f i) (cut a) - (s : ℝ) / r) ≤ ∑ i, U r N (f i) h :=
        sum_le_sum fun i _ => U_shift hr _ hlow hhigh
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hr₀.ne'] at hsum
      linarith
  obtain ⟨π, hπ₀, hπsum, hπ⟩ :=
    dual G hne (fun X a => U r N X (cut a)) hb r hsize htuple
  let w (x : ℕ) := ∑ a : Fin m, if cut a ≤ x then π a else 0
  have hwSum (X : Finset ℕ) : ∑ x ∈ X, w x = ∑ a, π a * ((X \ range (cut a)).card : ℝ) := by
    unfold w
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    have hfilter : X.filter (fun x => cut a ≤ x) = X \ range (cut a) := by
      ext x
      simp
    rw [← sum_filter, hfilter, sum_const, nsmul_eq_mul, mul_comm]
  refine ⟨w, ?_, ?_, ?_, fun X hX => ?_⟩
  · intro x y hxy
    apply sum_le_sum
    intro a _
    by_cases hx : cut a ≤ x
    · simp [hx, hx.trans hxy]
    · by_cases hy : cut a ≤ y
      · simp [hx, hy, hπ₀ a]
      · simp [hx, hy]
  · intro x
    constructor
    · exact sum_nonneg fun a _ => by split_ifs <;> simp [hπ₀]
    · rw [← hπsum]
      exact sum_le_sum fun a _ => by split_ifs <;> simp [hπ₀]
  · intro x hx
    exact sum_eq_zero fun a _ => ite_eq_right (not_le.mpr (hx.trans_le (hcut a).1))
  have hground (a : Fin m) : ((range n \ range (cut a)).card : ℝ) =
      (N : ℝ) - cut a + t := by
    rw [card_sdiff_of_subset (range_subset_range.mpr (hcut a).2), card_range, card_range,
      Nat.cast_sub (hcut a).2]
    have hn' : (N : ℝ) + t = n := by exact_mod_cast hn
    linarith
  have hgrounds : (∑ a, π a * (((N : ℝ) - cut a) / r)) =
      ((∑ x ∈ range n, w x) - t) / r := by
    rw [hwSum]
    simp_rw [hground, mul_add, sum_add_distrib]
    calc
      _ = (∑ a, π a * ((N : ℝ) - cut a)) / r := by simp_rw [← mul_div_assoc]; rw [sum_div]
      _ = ((∑ a, π a * ((N : ℝ) - cut a)) + (∑ a, π a * (t : ℝ)) - t) / r := by
        rw [← sum_mul, hπsum]
        ring
  have hrow := hπ X hX
  simp only [U, mul_sub, sum_sub_distrib] at hrow
  rw [← hwSum, hgrounds] at hrow
  linarith

/-- A clipped arithmetic grid supplies the cut positions in a bounded
window. A count bound for each retained member gives the payoff bound. -/
theorem clippedWindowWeights {r t n N d lo hi s : ℕ} {D G : Finset (Finset ℕ)}
    (F : Fam r t n d D) (hr : 0 < r) (hn : N + t = n) (hG : G ⊆ D) (hne : G.Nonempty)
    (hlo : lo ≤ hi) (hhi : hi ≤ n) (hs : 0 < s)
    {B M e : ℝ}
    (hout : ∀ h ≤ n, h < lo ∨ hi < h → ∀ X ∈ G, 0 < U r N X h)
    (hclose : ∀ h, lo ≤ h → h ≤ hi → |(N : ℝ) - h| ≤ r * B)
    (hcount : ∀ X ∈ G, ((X \ range lo).card : ℝ) ≤ M)
    (hse : (s : ℝ) ≤ r * e / 2)
    (hsize : 2 * (((((hi - lo) / s + 2 : ℕ) : ℝ)) + 1) * (M + B) < r * e / 2) :
    ∃ w : ℕ → ℝ, Monotone w ∧ (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ x < lo, w x = 0) ∧
      ∀ X ∈ G, (∑ x ∈ X, w x) ≤ ((∑ x ∈ range n, w x) - t) / r + e := by
  let m := (hi - lo) / s + 2
  let cut (a : Fin m) := min (lo + s * a.val) hi
  have hcut (a : Fin m) : lo ≤ cut a ∧ cut a ≤ n :=
    ⟨le_min (Nat.le_add_right _ _) hlo, (min_le_right _ _).trans hhi⟩
  have hbound : ∀ X ∈ G, ∀ a, |U r N X (cut a)| ≤ M + B := by
    intro X hX a
    have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr
    have hmass : ((X \ range (cut a)).card : ℝ) ≤ M := by
      refine le_trans ?_ (hcount X hX)
      exact_mod_cast card_le_card (sdiff_subset_sdiff subset_rfl (range_subset_range.mpr (hcut a).1))
    have hnorm : |((N : ℝ) - cut a) / r| ≤ B := by
      rw [abs_div, abs_of_pos hr₀, div_le_iff₀ hr₀, mul_comm B]
      exact hclose (cut a) (hcut a).1 (min_le_right _ _)
    unfold U
    rw [abs_le] at hnorm ⊢
    have hn₀ : (0 : ℝ) ≤ (X \ range (cut a)).card := Nat.cast_nonneg _
    have hM : 0 ≤ M := hn₀.trans hmass
    constructor <;> linarith [hnorm.1, hnorm.2]
  refine windowWeights F hr hn hG hne cut hcut hbound ?_ hse hsize
  intro h hh
  by_cases hwin : lo ≤ h ∧ h ≤ hi
  · right
    have hdiv : (h - lo) / s ≤ (hi - lo) / s := Nat.div_le_div_right (by omega)
    let a : Fin m := ⟨(h - lo) / s + 1, by dsimp [m]; omega⟩
    have hfirst := Nat.lt_mul_div_succ (h - lo) hs
    have hlast := Nat.mul_div_le (h - lo) s
    refine ⟨a, le_min ?_ hwin.2, (min_le_left _ _).trans ?_⟩
    · change h ≤ lo + s * ((h - lo) / s + 1)
      omega
    · change lo + s * ((h - lo) / s + 1) ≤ h + s
      rw [Nat.mul_add, Nat.mul_one]
      omega
  · exact Or.inl (hout h hh (by omega))

end Bounded45
