module

public import FixedProof.Scores.P43
public import FixedProof.Scores.L41D
public import FixedProof.Scores.SplitE

@[expose] public section

/-! # Lemma 43(a) for shifted feasible families -/

open Finset
open scoped BigOperators Classical Pointwise

namespace Last

variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

/-- the paper's `M(g) = Σ_j E (f_j - s_j)(X_j) g(p(X_j))` over the clip `-(r-1) L < j ≤ L`, for the vector `p` (`= c / P` in the paper) -/
noncomputable def Mfam (r m d K L : ℕ) (F : Finset (Finset (Fin n))) (p : Fin n → ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ j ∈ Ioc (-BL r L) (L : ℤ), avg n m fun σ => (ind F (chain m d σ (rank K j)) - if j ≤ 0 then 1 else 0) * g (lin p (chain m d σ (rank K j)))

theorem Cut.bridge_row (c : Cut r n t u d m K h η F) (hη : 5 * r ^ 2 * η ≤ 1) {L : ℕ} (hL : 1 ≤ L) (hLm : 12 * r ^ 3 * L ≤ m) (p : Fin n → ℝ) (g : ℝ → ℝ) :
    Mfam r m d K L F p g = MM (IU n m) (OV n m) (famT n m (BL r L) L F) K ((d : ℤ) - K) (BL r L) L (gd p g) := by
  have hn : NumO r (IU n m).card (OV n m).card (BL r L) L K ((d : ℤ) - K) (p1 r) (RR r L) := (c.numO hη hL hLm).1
  have hmn : m ≤ n := by have := c.hdm; omega
  have hB : (0 : ℤ) ≤ BL r L := by unfold BL; positivity
  have R0 : (0 : ℤ) ≤ RR r L := by unfold RR; positivity
  have hK' : BL r L ≤ K := by
    have := hn.toNum.room.one (j := -BL r L) (l := 0) (by rw [abs_neg, abs_of_nonneg hB]; linarith) (by simpa using by linarith)
    linarith [this.1]
  have hd' : (K : ℤ) + L ≤ d := by have := hn.e1; have := hn.LB.2; linarith
  unfold Mfam MM
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨j1, j2⟩ := mem_Ioc.1 hj
  refine avg_E2 hmn _ _ fun σ => ?_
  have k1 := chain_parts (K := K) (d := d) hmn σ (l := j) (by linarith) (by linarith)
  have u1 := Od.im_sub (wU hmn σ) (pI _ K j)
  have u2 := Od.im_sub (wV hmn σ) (pO _ ((d : ℤ) - K) j)
  obtain ⟨p1, p2⟩ := union_parts (n := n) (m := m) u1 u2
  rw [lin_parts (m := m) p, k1, p1, p2]
  have e : famT n m (BL r L) L F j ((wU hmn σ).im (pI _ K j)) ((wV hmn σ).im (pO _ ((d : ℤ) - K) j)) ↔
      (wU hmn σ).im (pI _ K j) ∪ (wV hmn σ).im (pO _ ((d : ℤ) - K) j) ∈ F := by
    unfold famT
    constructor
    · rintro (h | h)
      · omega
      · exact h.2.2.2
    · intro h; exact .inr ⟨j2, u1, u2, h⟩
  unfold atR lay gd zs ind ii st
  simp only [e]

/-- the numbers in the error of Lemma 43(a) -/
theorem num43 {r m D A α ϱ β Q : ℝ} (hr : 3 ≤ r) (hm : 0 < m) (hD : 1 ≤ D) (hDm : D ≤ √m) (hA : 0 ≤ A) (hα : 1 ≤ α) (hϱ : 0 ≤ ϱ)
    (hβ : β = 2 / (1 / (4 * r) * m)) (hQ : Q = D ^ 2 / m) :
    128 * r * D ^ 2 * (β * (5 * A * √Q + 10 * A * Q)) + 2048 * r * A * D ^ 2 / ((1 / (4 * r)) ^ 4 * m) + 3072 * r * D ^ 2 * (2 * A * √(β * Q)) / ((1 / (4 * r)) ^ 2 * √m) +
        32 * r * D * (210 * A * (D / √m) * (α / √m + ϱ)) ≤ 2 ^ 20 * r ^ 5 * A * D ^ 2 * (α / m + ϱ / √m) := by
  have r0 : 0 < r := by linarith
  have D0 : 0 < D := by linarith
  set s := √m with hs
  have s0 : 0 < s := Real.sqrt_pos.2 hm
  have ms : m = s ^ 2 := (Real.sq_sqrt hm.le).symm
  have β' : β = 8 * r / s ^ 2 := by rw [hβ, ms]; field_simp; norm_num
  have Q1 : Q = (D / s) ^ 2 := by rw [hQ, ms, div_pow]
  have z0 : 0 ≤ D / s := by positivity
  have z1 : D / s ≤ 1 := (div_le_one s0).2 hDm
  have Q2 : √Q = D / s := by rw [Q1, Real.sqrt_sq z0]
  have b1 : √(β * Q) ≤ 3 * r * (D / s ^ 2) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [β', Q1]
    have e1 : 8 * r / s ^ 2 * (D / s) ^ 2 = 8 * r * (D ^ 2 / s ^ 4) := by field_simp
    have e2 : (3 * r * (D / s ^ 2)) ^ 2 = 9 * r ^ 2 * (D ^ 2 / s ^ 4) := by field_simp; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  set w : ℝ := D ^ 2 / s ^ 2 with hw
  have w0 : 0 ≤ w := by positivity
  have Aw : 0 ≤ A * w := by positivity
  have t1 : 128 * r * D ^ 2 * (β * (5 * A * √Q + 10 * A * Q)) ≤ 15360 * r ^ 2 * (A * w) := by
    have : 5 * A * √Q + 10 * A * Q ≤ 15 * A := by rw [Q2, Q1]; nlinarith [mul_nonneg hA (by linarith : 0 ≤ 1 - D / s), mul_nonneg hA (by nlinarith : 0 ≤ 1 - (D / s) ^ 2)]
    calc _ ≤ 128 * r * D ^ 2 * (8 * r / s ^ 2 * (15 * A)) := by rw [β']; gcongr
      _ = _ := by rw [hw]; ring
  have t2 : 2048 * r * A * D ^ 2 / ((1 / (4 * r)) ^ 4 * m) = 524288 * r ^ 5 * (A * w) := by rw [hw, ms]; field_simp; ring
  have t3 : 3072 * r * D ^ 2 * (2 * A * √(β * Q)) / ((1 / (4 * r)) ^ 2 * s) ≤ 294912 * r ^ 4 * (A * w) := by
    calc _ ≤ 3072 * r * D ^ 2 * (2 * A * (3 * r * (D / s ^ 2))) / ((1 / (4 * r)) ^ 2 * s) := by gcongr
      _ = 294912 * r ^ 4 * (A * w) * (D / s) := by rw [hw]; field_simp; ring
      _ ≤ 294912 * r ^ 4 * (A * w) * 1 := by gcongr
      _ = _ := mul_one _
  have t4 : 32 * r * D * (210 * A * (D / s) * (α / s + ϱ)) = 6720 * r * (A * (α * w + D ^ 2 * (ϱ / s))) := by rw [hw]; field_simp; ring
  have t5 : 2 ^ 20 * r ^ 5 * A * D ^ 2 * (α / m + ϱ / s) = 2 ^ 20 * r ^ 5 * (A * (α * w + D ^ 2 * (ϱ / s))) := by rw [hw, ms]; field_simp
  set v := A * (α * w + D ^ 2 * (ϱ / s)) with hv
  have v1 : A * w ≤ v := by
    rw [hv]; refine mul_le_mul_of_nonneg_left ?_ hA
    have : 0 ≤ D ^ 2 * (ϱ / s) := by positivity
    nlinarith
  have v0 : 0 ≤ v := Aw.trans v1
  rw [t2, t4, t5]
  have r2 : r ^ 2 ≤ r ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have r4 : r ^ 4 ≤ r ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have r1 : r ≤ r ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have x1 := mul_le_mul r2 v1 Aw (by positivity)
  have x2 := mul_le_mul_of_nonneg_left v1 (by positivity : 0 ≤ r ^ 5)
  have x3 := mul_le_mul r4 v1 Aw (by positivity)
  have x4 := mul_le_mul_of_nonneg_right r1 v0
  have x5 : 0 ≤ r ^ 5 * v := by positivity
  have x6 : 15360 * r ^ 2 * (A * w) + 524288 * r ^ 5 * (A * w) + 294912 * r ^ 4 * (A * w) + 6720 * r * v ≤ 841280 * (r ^ 5 * v) := by linarith
  have x7 : (2 : ℝ) ^ 20 * r ^ 5 * v = 1048576 * (r ^ 5 * v) := by ring
  rw [x7]
  linarith

theorem eps43 {A a ϱ Q' q : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a) (hϱ : 0 ≤ ϱ) (hQ0 : 0 ≤ Q') (hq : √Q' ≤ q) (q1 : q ≤ 1) :
    8 * ((a * (64 * A * √Q' + 8 * A * Q')) ^ 2 + A ^ 2 * ϱ ^ 2 * Q' + A ^ 2 * (1 + 3 * 3) * a ^ 2 * Q' + A ^ 2 * ϱ ^ 2 * Q' ^ 2) ≤ (210 * A * q * (a + ϱ)) ^ 2 := by
  have s0 := Real.sqrt_nonneg Q'
  have q0 : 0 ≤ q := s0.trans hq
  have e : Q' = √Q' ^ 2 := (Real.sq_sqrt hQ0).symm
  have h1 : Q' ≤ q ^ 2 := by rw [e]; exact pow_le_pow_left₀ s0 hq 2
  have h2 : Q' ≤ q := h1.trans (by nlinarith)
  have h3 : Q' ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ hQ0 h2 2
  have a1 : (a * (64 * A * √Q' + 8 * A * Q')) ^ 2 ≤ (a * (72 * A * q)) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ ha) 2
    nlinarith
  have a2 : A ^ 2 * ϱ ^ 2 * Q' ≤ A ^ 2 * ϱ ^ 2 * q ^ 2 := by gcongr
  have a3 : A ^ 2 * (1 + 3 * 3) * a ^ 2 * Q' ≤ A ^ 2 * (1 + 3 * 3) * a ^ 2 * q ^ 2 := by gcongr
  have a4 : A ^ 2 * ϱ ^ 2 * Q' ^ 2 ≤ A ^ 2 * ϱ ^ 2 * q ^ 2 := by gcongr
  have e1 : (210 * A * q * (a + ϱ)) ^ 2 = 44100 * (A ^ 2 * q ^ 2 * a ^ 2) + 44100 * (A ^ 2 * q ^ 2 * ϱ ^ 2) + 88200 * (A ^ 2 * q ^ 2 * (a * ϱ)) := by ring
  have p1 : 0 ≤ A ^ 2 * q ^ 2 * a ^ 2 := by positivity
  have p2 : 0 ≤ A ^ 2 * q ^ 2 * ϱ ^ 2 := by positivity
  have p3 : 0 ≤ A ^ 2 * q ^ 2 * (a * ϱ) := by positivity
  rw [e1]
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **Lemma 43(a)** for shifted feasible families, for any vector `c` with sum zero on both sides, `P = √m`:
`E (T - F(X_T)) g(c(X_T)/P) = M(g + (r-1) 𝒫g) + error`. `α` bounds the entries of `c`, `A` bounds `g` and its derivatives. -/
theorem Cut.lemma43a (c : Cut r n t u d m K h η F) (hη : 5 * r ^ 2 * η ≤ 1) {L : ℕ} (hL : 1 ≤ L) (hLm : 1200 * r ^ 3 * L ≤ m) {D : ℝ} (hD1 : 1 ≤ D) (hDm : D ≤ √(m : ℝ))
    (hD : avg n m (fun σ => |(cutoff r m d K L F σ : ℝ)| ^ 12) ≤ D ^ 12) {v : Fin n → ℝ} (hv : Centred m v) (hQ : normSq v ≤ D ^ 2) {α : ℝ} (hα : 1 ≤ α)
    (hvα : ∀ x, |v x| ≤ α) {g g1 g2 : ℝ → ℝ} {A : ℝ} (hg : Smo g g1 A A A) (tm : Sc.Tame g g1 g2 A A A) :
    |avg n m (fun σ => ((cutoff r m d K L F σ : ℝ) - partnerMean r m d K L F (atCut r m d K L F σ)) * g (lin v (atCut r m d K L F σ) / √(m : ℝ))) -
      Mfam r m d K L F (fun x => v x / √(m : ℝ)) (fun x => g x + (r - 1) * PG (1 / ((r : ℝ) - 1)) (((r : ℝ) - 2) / (r * (r - 1))) (normSq v / m) g x)| ≤
      2 ^ 20 * r ^ 5 * A * D ^ 2 * (α / m + (12 * h + 24 * r * L / m) / √(m : ℝ)) := by
  have hr3 := c.hr
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast c.hr
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLm' : 1200 * (r : ℝ) ^ 3 * L ≤ m := by exact_mod_cast hLm
  have hLm12 : 12 * r ^ 3 * L ≤ m := le_trans (by gcongr; norm_num) hLm
  have hn : NumO r (IU n m).card (OV n m).card (BL r L) L K ((d : ℤ) - K) (p1 r) (RR r L) := (c.numO hη hL hLm12).1
  have hUV := (c.numO hη hL hLm12).2
  have hmn : m ≤ n := by have := c.hdm; omega
  have r33 : (27 : ℝ) ≤ r ^ 3 := by have := pow_le_pow_left₀ (by norm_num) r3 3; linarith
  have m0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hLm'
  have s0 : 0 < √(m : ℝ) := Real.sqrt_pos.2 m0
  have ss : √(m : ℝ) ^ 2 = m := Real.sq_sqrt m0.le
  have cU : (IU n m).card = m := card_IU hmn
  have cV : (OV n m).card = n - m := card_OV hmn
  have U0 : 0 < (IU n m).card := by rw [cU]; exact_mod_cast m0
  have hB : (0 : ℤ) ≤ BL r L := by unfold BL; positivity
  have cb : ((BL r L : ℤ) : ℝ) ≤ r * L := by
    unfold BL; push_cast [Nat.cast_sub (show 1 ≤ r by omega)]; nlinarith
  have nest : Nest (OV n m) (BL r L) L (famT n m (BL r L) L F) := famT_nest c.shifted hB (by positivity)
  have br := fun G => c.bridge hη hL hLm12 G
  have brr := fun p g => c.bridge_row hη hL hLm12 p g
  have hK' : BL r L ≤ K := by
    have R0 : (0 : ℤ) ≤ RR r L := by unfold RR; positivity
    have := hn.LB.2
    have := hn.toNum.room.one (j := -BL r L) (l := 0) (by rw [abs_neg, abs_of_nonneg hB]; linarith) (by simpa using by linarith)
    linarith [this.1]
  have hz := hn.siz U0 hUV
  set f := famT n m (BL r L) L F with hf
  set p : Fin n → ℝ := fun x => v x / √(m : ℝ) with hp
  have ps : ∀ X : Finset (Fin n), lin p X = lin v X / √(m : ℝ) := fun X => by unfold lin; rw [sum_div]
  have psq : ∀ X : Finset (Fin n), ∑ x ∈ X, p x ^ 2 = (∑ x ∈ X, v x ^ 2) / m := fun X => by
    rw [sum_div]; exact sum_congr rfl fun x _ => by rw [hp]; simp only [div_pow, ss]
  have sub : ∀ I : Finset (Fin n), ∑ x ∈ I, p x ^ 2 ≤ D ^ 2 / m := fun I => by
    rw [psq]; exact div_le_div_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg (subset_univ I) fun _ _ _ => sq_nonneg _).trans hQ) m0.le
  have pc : Centred m p := ⟨by rw [ps, hv.1, zero_div], by rw [ps, hv.2, zero_div]⟩
  have hd : Score (IU n m) (OV n m) p (D ^ 2 / m) := ⟨pc.1, pc.2, sub _, sub _⟩
  have hQ' : ∑ x ∈ IU n m, p x ^ 2 + ∑ x ∈ OV n m, p x ^ 2 = normSq v / m := by
    rw [psq, psq, ← add_div]; congr 1; exact sum_add_sum_compl _ _
  have hQ0 : 0 ≤ normSq v / m := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) m0.le
  have D0 : 0 < D := by linarith
  have hsq : √(normSq v / m) ≤ D / √(m : ℝ) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, ss]; exact div_le_div_of_nonneg_right hQ m0.le
  have A0 : 0 ≤ A := hg.nn.1
  have h0 := c.hh
  set ϱ : ℝ := 12 * h + 24 * r * L / m with hϱ
  have ϱ0 : 0 ≤ ϱ := by positivity
  have small : 4 * (r : ℝ) * L / m ≤ 1 / 300 := by
    rw [div_le_div_iff₀ m0 (by norm_num)]
    have : (r : ℝ) ≤ r ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  have hs : 2 * h ≤ 1 / 150 := by have := c.hη; have := c.hhη; nlinarith
  have sh : ∀ j ∈ Ioc (-BL r L) (L : ℤ), Sc.Share (IU n m).card (pI (IU n m) K j).card (pI (IU n m) K 0).card (1 / ((r : ℝ) - 1)) (((r : ℝ) - 2) / (r * (r - 1))) ϱ 3 ∧
      Sc.Share (OV n m).card (pO (OV n m) ((d : ℤ) - K) j).card (pO (OV n m) ((d : ℤ) - K) 0).card (1 / ((r : ℝ) - 1)) (((r : ℝ) - 2) / (r * (r - 1))) ϱ 3 := by
    intro j hj
    obtain ⟨j1, j2⟩ := mem_Ioc.1 hj
    have hLB := hn.LB.2
    have hjB : |j| ≤ BL r L := abs_le.2 ⟨by linarith, by linarith⟩
    have hjr : |(j : ℝ)| ≤ r * L := le_trans (by exact_mod_cast hjB) cb
    have z : |(0 : ℤ)| ≤ BL r L := by simpa using hB
    have pos : ∀ x : ℝ, 1 ≤ 2 / (p1 r * (IU n m).card) * x → 0 ≤ x := fun x hx => by
      by_contra hc; have := mul_neg_of_pos_of_neg hz.hβ (not_le.1 hc); linarith
    have ci : ∀ i : ℤ, |i| ≤ BL r L → (pI (IU n m) K i).card = rank K i ∧ (pO (OV n m) ((d : ℤ) - K) i).card = d - rank K i := by
      intro i hi
      have q1 : 0 ≤ (K : ℤ) + i := by have := pos _ (hz.b1 i hi); exact_mod_cast this
      have q2 : (K : ℤ) + i ≤ (IU n m).card := by have := pos _ (hz.b2 i hi); exact_mod_cast (by linarith : ((K : ℤ) : ℝ) + i ≤ (IU n m).card)
      have q3 : 0 ≤ (d : ℤ) - K - i := by have := pos _ (hz.b3 i hi); exact_mod_cast this
      have q4 : (d : ℤ) - K - i ≤ (OV n m).card := by have := pos _ (hz.b4 i hi); exact_mod_cast (by linarith : (((d : ℤ) - K : ℤ) : ℝ) - i ≤ (OV n m).card)
      have w1 := card_iv le_rfl q1 q2
      have w2 := card_iv le_rfl q3 q4
      unfold pI pO rank
      constructor <;> omega
    have hlm : |(j : ℝ)| ≤ m / (64 * r) := by
      refine hjr.trans ?_
      rw [le_div_iff₀ (by positivity)]
      have : (r : ℝ) ^ 2 ≤ r ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    have he : 2 * h + 2 * (1 + |(j : ℝ)|) / m ≤ 2 * h + 4 * r * L / m := by
      have : 2 * (1 + |(j : ℝ)|) ≤ 4 * r * L := by nlinarith
      have := div_le_div_of_nonneg_right this m0.le
      linarith
    have q := Sc.shares42 c hlm he (by linarith)
    have e6 : 6 * (2 * h + 4 * r * L / m) = ϱ := by rw [hϱ]; ring
    have r0 : rank K 0 = K := by simp [rank]
    rw [e6] at q
    rw [(ci j hjB).1, (ci j hjB).2, (ci 0 z).1, (ci 0 z).2, cU, cV, r0]
    exact q
  have mom := br fun T _ _ _ _ => |(T : ℝ)| ^ 12
  rw [mom] at hD
  have pa : ∀ x, |p x| ≤ α / √(m : ℝ) := fun x => by
    rw [hp]; simp only [abs_div, abs_of_pos s0]; exact div_le_div_of_nonneg_right (hvα x) s0.le
  have ω0 : 0 ≤ ((r : ℝ) - 2) / (r * (r - 1)) := div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  have key := Last.lemma43a nest hn hUV hD1 hD U0 hd hg hz.hβ hz.b1 hz.b4 (ε := 210 * A * (D / √(m : ℝ)) * (α / √(m : ℝ) + ϱ)) ω0 (by norm_num) sh
    (by positivity) (fun x _ => pa x) (fun x _ => pa x) hQ' tm (by positivity) (eps43 A0 (by positivity) ϱ0 hQ0 hsq ((div_le_one s0).2 hDm))
  rw [brr]
  have e1 : ∀ X, partnerMean r m d K L F X = FF r (IU n m) (OV n m) f K ((d : ℤ) - K) (BL r L) L (X ∩ IU n m) (X ∩ OV n m) := fun X => rfl
  have e2 : ∀ X, lin v X / √(m : ℝ) = zs p (X ∩ IU n m) (X ∩ OV n m) := fun X => by rw [← ps, lin_parts (m := m) p]
  have g1' : avg n m (fun σ => ((cutoff r m d K L F σ : ℝ) - partnerMean r m d K L F (atCut r m d K L F σ)) * g (lin v (atCut r m d K L F σ) / √(m : ℝ))) = _ :=
    (congrArg (avg n m) (funext fun σ => by rw [e1, e2])).trans
      (br fun T X Y _ _ => ((T : ℝ) - FF r (IU n m) (OV n m) f K ((d : ℤ) - K) (BL r L) L X Y) * g (zs p X Y))
  rw [g1']
  refine le_trans key ?_
  rw [cU]
  simp only [p1]
  exact num43 r3 m0 hD1 hDm A0 hα ϱ0 rfl rfl

end Last
