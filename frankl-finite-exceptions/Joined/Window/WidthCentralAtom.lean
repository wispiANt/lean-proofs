module

public import Joined.Window.Ranks
public import Joined.Window.WidthAtoms

@[expose] public section

open Finset

namespace Window

theorem binomial_atom_pos (m k : ℕ) (hk : k ≤ m) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    0 < binomialAtom m k p := by
  have ha : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos hk
  unfold binomialAtom
  exact mul_pos (mul_pos ha (pow_pos hp.1 _)) (pow_pos (sub_pos.mpr hp.2) _)

/-- The central hypergeometric atom can use any common binomial sampling rate. -/
theorem central_atom_factor {a : Parameters} (b : Split a)
    (hm : b.m ≤ a.n) (hK : b.K ≤ a.d) (hkm : b.K ≤ b.m) (hg : b.g ≤ b.N)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    b.W 0 = binomialAtom b.m b.K p * binomialAtom b.N b.g p / binomialAtom a.n a.d p := by
  have hSum : b.K + b.g = a.d := by unfold Split.g; omega
  have hn : b.m + b.N = a.n := by unfold Split.N; omega
  have hs : b.m - b.K + (b.N - b.g) = a.n - a.d := by omega
  have hcard := rank_card b hm b.K b.g hSum
  simp only [Int.sub_self] at hcard
  have hd : a.d ≤ a.n := by omega
  have hp' := sub_pos.mpr hp.2
  rw [Split.W, hcard, show (slice a.n a.d).card = a.n.choose a.d by simp [slice]]
  simp only [binomialAtom, Nat.cast_mul]
  have he : (↑(b.m.choose b.K) * p ^ b.K * (1-p) ^ (b.m-b.K)) *
      (↑(b.N.choose b.g) * p ^ b.g * (1-p) ^ (b.N-b.g)) =
      (↑(b.m.choose b.K) * ↑(b.N.choose b.g) : ℝ) * (p ^ a.d * (1-p) ^ (a.n-a.d)) := by
    rw [← hs, ← hSum, pow_add p, pow_add (1-p)]
    ring
  rw [he, mul_assoc (↑(a.n.choose a.d) : ℝ),
    mul_div_mul_right _ _ (mul_pos (pow_pos hp.1 _) (pow_pos hp' _)).ne']

/-- The rate 1/r adds a quadratic error to the one-step log atom bound at
the population's mean rate. -/
theorem fixed_rate_atom_step_log_bound (m k r : ℕ) (hr : 1 ≤ r)
    (hk : 0 < k) (hkm : 2*k ≤ m)
    (hRate : |((r : ℝ) + 1) * ((k : ℝ) / m) - 1| ≤ 1/2) :
    let p := 1 / ((r : ℝ) + 1)
    |Real.log (binomialAtom (m + (r + 1)) (k + 1) p / binomialAtom m k p)| ≤
      18 / (k : ℝ) + 4 * |((r : ℝ) + 1) * ((k : ℝ) / m) - 1|^2 := by
  let z := ((r : ℝ) + 1) * ((k : ℝ) / m) - 1
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have e : (1 + z) / ((r : ℝ) + 1) = (k : ℝ) / m := by
    unfold z
    field_simp
    ring
  have hComp := atom_update_rate_comparison m k r (by omega) hr hRate
  dsimp only at hComp
  change |Real.log (binomialAtom (m + (r + 1)) (k + 1) ((1 + z) / ((r : ℝ) + 1)) /
      binomialAtom m k ((1 + z) / ((r : ℝ) + 1))) -
      Real.log (binomialAtom (m + (r + 1)) (k + 1) (1 / ((r : ℝ) + 1)) /
        binomialAtom m k (1 / ((r : ℝ) + 1)))| ≤ 4 * |z|^2 at hComp
  rw [e, abs_sub_comm] at hComp
  have hSmall := mean_atom_step_log_bound m k r hk hkm (by linarith [(abs_le.mp hRate).2])
  dsimp only at hSmall ⊢
  let A := Real.log (binomialAtom (m + (r + 1)) (k + 1) (1 / ((r : ℝ) + 1)) /
    binomialAtom m k (1 / ((r : ℝ) + 1)))
  let B := Real.log (binomialAtom (m + (r + 1)) (k + 1) ((k : ℝ) / m) /
    binomialAtom m k ((k : ℝ) / m))
  change |A - B| ≤ 4 * |z|^2 at hComp
  change |B| ≤ 18 / (k : ℝ) at hSmall
  change |A| ≤ 18 / (k : ℝ) + 4 * |z|^2
  calc
    |A| = |(A - B) + B| := congrArg abs (sub_add_cancel A B).symm
    _ ≤ |A - B| + |B| := abs_add_le (A - B) B
    _ ≤ 4 * |z|^2 + 18 / (k : ℝ) := add_le_add hComp hSmall
    _ = _ := add_comm _ _

theorem central_width_step_log_bound {a : Parameters} (K : ℕ) (hr : 2 ≤ a.r)
    (hK : K + 1 ≤ a.d) (hm : width a (K + 1) ≤ a.n)
    (hk : 0 < K) (hkm : 2*K ≤ width a K)
    (hg : 0 < (Split.pure a (K + 1)).g)
    (hgN : 2*(Split.pure a (K + 1)).g ≤ (Split.pure a (K + 1)).N)
    (hα : |(Split.pure a K).α| ≤ 1/2)
    (hβ : |(Split.pure a (K + 1)).β| ≤ 1/2) :
    let b := Split.pure a K
    let b' := Split.pure a (K + 1)
    |Real.log (b'.W 0 / b.W 0)| ≤ 18 / (K : ℝ) + 18 / (b'.g : ℝ) +
      4 * |b.α|^2 + 4 * |b'.β|^2 := by
  let b := Split.pure a K
  let b' := Split.pure a (K + 1)
  change 2*K ≤ b.m at hkm
  change 2*b'.g ≤ b'.N at hgN
  change 0 < b'.g at hg
  let r := a.r - 1
  let p := 1 / (a.r : ℝ)
  have hrr : r + 1 = a.r := by dsimp [r]; omega
  have hr' : ((r : ℝ) + 1) = a.r := by exact_mod_cast hrr
  have hR : (1 : ℝ) < a.r := by exact_mod_cast (show 1 < a.r by omega)
  have hm' : b'.m = b.m + (r+1) := by simp [b', b, Split.pure, width, hrr, Nat.mul_succ, Nat.add_assoc]
  have hm₀ : b.m ≤ a.n := by change b'.m ≤ a.n at hm; omega
  have hg' : b.g = b'.g + 1 := by
    change a.d - K = a.d - (K+1) + 1
    omega
  have hN : b.N = b'.N + (r+1) := by
    change b'.m ≤ a.n at hm
    unfold Split.N
    rw [hm']
    omega
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos zero_lt_one (zero_lt_one.trans hR), (div_lt_one (zero_lt_one.trans hR)).mpr hR⟩
  have hkmb : b.K ≤ b.m := by change K ≤ b.m; omega
  have hkm' : b'.K ≤ b'.m := by
    have h : b'.K = K + 1 := rfl
    omega
  have hg₀ : b.g ≤ b.N := by rw [hg', hN]; omega
  have fa := central_atom_factor b hm₀ (by change K ≤ a.d; omega)
    hkmb hg₀ hp
  have fb := central_atom_factor b' hm hK hkm' (by omega) hp
  have hA := fixed_rate_atom_step_log_bound b.m K r (by dsimp [r]; omega) hk hkm
    (by rw [hr', abs_sub_comm]; exact hα)
  have hB := fixed_rate_atom_step_log_bound b'.N b'.g r (by dsimp [r]; omega) hg hgN
    (by rw [hr']; exact hβ)
  dsimp only at hA hB ⊢
  rw [hr', ← hm'] at hA
  rw [hr', ← hN, ← hg'] at hB
  have he : |(a.r : ℝ) * (K / (b.m : ℝ)) - 1| = |b.α| := by
    rw [← abs_neg, neg_sub]
    rfl
  rw [he] at hA
  let A := binomialAtom b'.m b'.K p / binomialAtom b.m b.K p
  let B := binomialAtom b'.N b'.g p / binomialAtom b.N b.g p
  have hpA : 0 < A := div_pos (binomial_atom_pos _ _ hkm' hp)
    (binomial_atom_pos _ _ hkmb hp)
  have hpB : 0 < B := div_pos (binomial_atom_pos _ _ (by omega) hp) (binomial_atom_pos _ _ hg₀ hp)
  have hDen : 0 < binomialAtom a.n a.d p := by
    have ha := (Nat.sub_add_cancel (show K ≤ a.d by omega))
    change a.d - K + K = a.d at ha
    have he : b.g = a.d - K := rfl
    have hn : b.N + b.m = a.n := by unfold Split.N; omega
    apply binomial_atom_pos _ _ _ hp
    omega
  have hRat : b'.W 0 / b.W 0 = A * B := by
    rw [fa, fb, div_div_div_cancel_right₀ hDen.ne']
    exact (div_mul_div_comm _ _ _ _).symm
  have ha : |Real.log A| ≤ 18 / (K : ℝ) + 4 * |b.α|^2 := hA
  have hb : |Real.log B| ≤ 18 / (b'.g : ℝ) + 4 * |b'.β|^2 := by
    have hInv : B⁻¹ = binomialAtom b.N b.g (1 / (a.r : ℝ)) /
        binomialAtom b'.N b'.g (1 / (a.r : ℝ)) := by unfold B; rw [inv_div]
    rw [← hInv, Real.log_inv, abs_neg] at hB
    simpa [Split.β, Split.e, abs_sub_comm] using hB
  rw [hRat, Real.log_mul hpA.ne' hpB.ne']
  calc
    _ ≤ |Real.log A| + |Real.log B| := abs_add_le _ _
    _ ≤ (18 / (K : ℝ) + 4 * |b.α|^2) + (18 / (b'.g : ℝ) + 4 * |b'.β|^2) :=
      add_le_add ha hb
    _ = _ := by ring

end Window
