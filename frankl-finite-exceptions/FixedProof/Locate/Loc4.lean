module

public import FixedProof.Locate.Loc5
public import FixedProof.Locate.Small

@[expose] public section

/-!
# Theorem 56, core: the mean, the gain `e₁` of one exchange and the entries of `a` are located to `O(1/√w)`

`f₁ = nb F` (all sets one exchange away) is feasible for `t − r`; Lemma 55 for `f₁` and Lemma 50 for `F` squeeze
`e₁ = E f₁ − E f` between `0` and `C/√w`, and `k |a_x| ≤ e₁` (Lemma 53 (b)).
-/

open Finset LastTools
open scoped BigOperators

namespace Locate

/-- the smallness used for `t` large: `1/t` and `e^{−c t^ξ}` below `ε` -/
lemma exp_tiny {c ξ ε : ℝ} (c0 : 0 < c) (ξ0 : 0 < ξ) (ε0 : 0 < ε) : ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t → Real.exp (-(c * t ^ ξ)) ≤ ε := by
  refine ⟨(1 / (c * ε)) ^ ξ⁻¹, by positivity, fun t ht => ?_⟩
  have t0 : 0 ≤ t := le_trans (by positivity) ht
  have h1 : 1 / (c * ε) ≤ t ^ ξ := by
    have := Real.rpow_le_rpow (by positivity) ht ξ0.le
    rwa [Real.rpow_inv_rpow (by positivity) ξ0.ne'] at this
  have h2 : 1 + c * t ^ ξ ≤ Real.exp (c * t ^ ξ) := by have := Real.add_one_le_exp (c * t ^ ξ); linarith
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) ε0]
  have : 1 / ε ≤ c * t ^ ξ := by
    rw [div_le_iff₀ ε0]; rw [div_le_iff₀ (by positivity)] at h1; nlinarith
  rw [one_div] at this; linarith

set_option maxHeartbeats 2000000 in
/-- **Theorem 56, core** (finite form). `θ = 1/√w`. The mean of `F` is located to `O(θ)` (squeezed between Lemma 50 and
Lemma 55 for `f₁ = nb F`), one exchange gains at most `O(θ)`, and every entry of the unit vector `a` is `O(θ)`. -/
theorem location_core {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ (x : Last.Data r) (K : ℕ) (F : Finset (Finset (Fin x.n))),
      T₀ ≤ x.t → (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) → (x.t : ℝ) ^ 64 ≤ x.w → |(x.m K : ℝ) - x.w| ≤ r →
      Last.Sized x.d F → Last.Feasible r x.t F → Last.Shifted F → (Last.block x.n x.d (x.m K) K).card ≤ F.card →
      |E x.d (Last.ind F) - (1 / 2 - phi 0 * lamT x.n (x.t - 1) x.u / (r * LastClose.sig x))| ≤ C / √x.w ∧
      E x.d (Last.ind (nb F)) - E x.d (Last.ind F) ≤ C / √x.w ∧
      ∀ y, |dir x.d (Last.ind F) y| ≤ C / √x.w := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  set p₀ : ℝ := 1 / r with hp₀
  have hp : 0 < p₀ := by positivity
  have ph := phi_zero_bounds
  obtain ⟨c16, T16, c160, T160, H16⟩ := LastClose.close_threshold hr hξ0 hξ1
  obtain ⟨Cbl, Cbl0, HB⟩ := block_density hr
  set A : ℝ := 2 + Cbl with hA
  have A0 : 0 ≤ A := by positivity
  obtain ⟨Cs, εs, Ts, Cs1, εs0, HS⟩ := small_entries hr hp A0
  obtain ⟨Cb, εb, Cerr, Cb0, εb0, Cerr0, HT⟩ := tilt_apply hr Cs1 A0
  obtain ⟨δ, δ0, ND⟩ := near_dir hp εb0
  set ε : ℝ := min (min δ εs) (min εb (1 / (4 * (A + Cs + 2)))) with hε
  have ε0 : 0 < ε := by positivity
  have eδ : ε ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have es : ε ≤ εs := (min_le_left _ _).trans (min_le_right _ _)
  have eb : ε ≤ εb := (min_le_right _ _).trans (min_le_left _ _)
  have eA : ε ≤ 1 / (4 * (A + Cs + 2)) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Te, Te0, HE⟩ := exp_tiny c160 hξ0 (by positivity : (0:ℝ) < ε / 4)
  obtain ⟨Cm, hCm⟩ : ∃ Cm : ℝ, Cm = Cerr * Cb + 4 * (r + 1) + Cbl + A + 2 := ⟨_, rfl⟩
  have Cm0 : 0 < Cm := by rw [hCm]; nlinarith [mul_nonneg Cerr0 Cb0]
  have kφ : 0 < p₀ * phi 0 / 2 := by have := ph.1; positivity
  refine ⟨Cm + Cm / (p₀ * phi 0 / 2), max (max (max T16 Ts) (max Te (8 * r + 8))) (4 * (Cs + A + 2) / ε),
    add_pos Cm0 (div_pos Cm0 kφ), fun x K F hT hlog h64 hm hsz hf hs hBF => ?_⟩
  have tT : T16 ≤ x.t ∧ Ts ≤ x.t ∧ Te ≤ x.t ∧ 8 * r + 8 ≤ (x.t : ℝ) ∧ 4 * (Cs + A + 2) / ε ≤ x.t := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine le_trans ?_ hT <;> simp
  obtain ⟨tT16, tTs, tTe, t8, tε⟩ := tT
  obtain ⟨hn0, hd0, hdn, hn, hw0, w1, hw8, hwr, hw3, hθ2, θ0, θz, z1, R32, Rz2, Rpz, Rlog, Rz, R, hq, nθ, tw, tθz, pg, pl, a1⟩ :=
    regime_pack hr x t8 h64
  set θ : ℝ := 1 / √x.w with hθ
  set z : ℝ := x.t * θ with hz
  have z0 : 0 ≤ z := θ0.le.trans θz
  have ht1 : (1 : ℝ) ≤ x.t := by linarith
  have zε : z ≤ ε / (4 * (Cs + A + 2)) := by
    refine Rz.trans ?_; rw [div_le_div_iff₀ (by linarith) (by positivity)]; rw [div_le_iff₀ ε0] at tε; linarith
  have zε' : (Cs + A + 2) * z ≤ ε / 4 := by
    rw [le_div_iff₀ (by positivity)] at zε; linarith
  have zεb : (Cs + A + 2) * z ≤ εb / 4 := by linarith
  have ε1 := HE x.t tTe
  obtain ⟨Ha, Hb⟩ := H16 x tT16 hlog
  have Hmean : ∀ (s : ℕ) (G : Finset (Finset (Fin x.n))), x.t ≤ 2 * s → Last.Shifted G → Last.Feasible r s G →
      E x.d (Last.ind G) ≤ 1 / 2 + ε / 4 := fun s G hs hG hf => by
    rw [← E_sz (d := x.d), E_ind_card (sz_sized G)]
    have : (x.t : ℝ) / 2 ≤ s := by have : (x.t : ℝ) ≤ 2 * s := by exact_mod_cast hs
                                   linarith
    have := Ha s (sz x.d G) this (sz_sized G) (sz_feasible hf) (sz_shifted hG)
    linarith
  -- Lemma 50: the block bound from below
  have hbd := HB x K hw8 hwr hw3 hm
  rw [show Cbl / √x.w = Cbl * θ by rw [hθ]; ring] at hbd
  set tgt := 1 / 2 - phi 0 * lamT x.n (x.t - 1) x.u / (r * LastClose.sig x) with htgt
  have EF : E x.d (Last.ind F) = (F.card : ℝ) / x.n.choose x.d := E_ind_card hsz
  have cp : (0 : ℝ) < x.n.choose x.d := by exact_mod_cast Nat.choose_pos hdn.le
  have lowF : tgt - Cbl * θ ≤ E x.d (Last.ind F) := by
    rw [EF]
    have : ((Last.block x.n x.d (x.m K) K).card : ℝ) / x.n.choose x.d ≤ F.card / x.n.choose x.d :=
      div_le_div_of_nonneg_right (by exact_mod_cast hBF) cp.le
    have := (abs_le.1 hbd).1
    linarith
  have sb := sig_bounds hr x hw8
  have lt0 : 0 ≤ lamT x.n ((x.t : ℝ) - 1) x.u := lamT_nonneg
  have lsub1 := lamT_sub x (T := (x.t : ℝ) - 1) (by linarith) (by linarith)
  have lt2 : lamT x.n x.t x.u ≤ 2 * z := by
    have e : 2 * (x.t : ℝ) / √x.w = 2 * z := by rw [hz, hθ]; ring
    exact (lamT_le x).trans_eq e
  have tgt_lo : 1 / 2 - z ≤ tgt := by
    have e : phi 0 * lamT x.n (x.t - 1) x.u / (r * LastClose.sig x) = phi 0 * lamT x.n (x.t - 1) x.u * (1 / (r * LastClose.sig x)) := by ring
    have : phi 0 * lamT x.n (x.t - 1) x.u * (1 / (r * LastClose.sig x)) ≤ 1 / 2 * (2 * z) * 1 := by
      apply mul_le_mul (mul_le_mul ph.2 (by linarith) lt0 (by norm_num)) sb.2.1 (by have := sb.1; positivity) (by linarith)
    rw [htgt, e]; linarith
  have Cbz : Cbl * θ ≤ Cbl * z := mul_le_mul_of_nonneg_left θz Cbl0.le
  have Aze : A * z = 2 * z + Cbl * z := by rw [hA]; ring
  have lowF' : 1 / 2 - A * z ≤ E x.d (Last.ind F) := by linarith
  have Az : A * z ≤ ε / 4 := by
    have : A * z ≤ (Cs + A + 2) * z := mul_le_mul_of_nonneg_right (by linarith) z0
    linarith
  -- `f₁ = nb F`
  set F₁ := nb F with hF₁
  have s1 : Last.Shifted F₁ := nb_shifted hs
  have f1 : Last.Feasible r (x.t - r) F₁ := nb_feasible hf
  have EF1 : E x.d (Last.ind F) ≤ E x.d (Last.ind F₁) := E_mono fun X _ => ind_mono (subset_nb F) X
  have t8n : 8 * r + 8 ≤ x.t := by exact_mod_cast t8
  have t2r : x.t ≤ 2 * (x.t - r) := by omega
  have up1 := Hmean (x.t - r) F₁ t2r s1 f1
  -- Theorem 16 (b)
  obtain ⟨a, amono, asum, anorm, ale, adiff⟩ := Hb K F hm hsz hf hs hBF
  have Da : Dir a (ε / 4) := ⟨amono, asum, anorm, fun i => (ale i).trans ε1⟩
  have Ea : (E x.d fun X => |Last.ind F X - half a X|) ≤ ε / 4 := by rw [E_half_thr hsz]; linarith
  have Ea1 : (E x.d fun X => |Last.ind F₁ X - half a X|) ≤ 3 * ε / 4 := by
    have : (E x.d fun X => |Last.ind F₁ X - half a X|) ≤ E x.d fun X => |Last.ind F X - half a X| + (Last.ind F₁ X - Last.ind F X) := by
      refine E_mono fun X _ => ?_
      have := ind_mono (subset_nb F) X
      calc |Last.ind F₁ X - half a X| = |(Last.ind F X - half a X) + (Last.ind F₁ X - Last.ind F X)| := by ring_nf
        _ ≤ |Last.ind F X - half a X| + |Last.ind F₁ X - Last.ind F X| := abs_add_le _ _
        _ = _ := by rw [abs_of_nonneg (show 0 ≤ Last.ind F₁ X - Last.ind F X by linarith)]
    rw [E_add, E_sub] at this; linarith
  have pl' : (x.d : ℝ) / x.n ≤ 1 - p₀ := by
    have : p₀ ≤ 1 / 3 := by rw [hp₀]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) r3
    linarith
  have hqε : dq x ≤ ε := by
    have : z ≤ (Cs + A + 2) * z := le_mul_of_one_le_left z0 (by linarith)
    linarith
  -- Lemma 53 (c) for `f₁`, Lemma 52 for `F` and `f₁`
  have t34 : 3 * x.t ≤ 4 * (x.t - r) := by omega
  obtain ⟨τ₁, c₁, Dd1, τ1le, Dc1, cd1⟩ := HS R F₁ a (ε / 4) tTs R32 nθ (by linarith) s1 f1 (Nat.sub_le _ _) t34 Da
    (by linarith) (by linarith) (by linarith) (by linarith [EF1]) (fun s G hs hG hf => by have := Hmean s G hs hG hf; linarith)
  obtain ⟨kF, DF, NF⟩ := ND hd0 hdn pg pl' F a (ε / 4) hs Da (by linarith) (by linarith) (by linarith)
  obtain ⟨kF1, DF1, NF1⟩ := ND hd0 hdn pg pl' F₁ a (ε / 4) s1 Da (by linarith) (by linarith) (by linarith)
  have Csθ : Cs * θ ≤ Cs * z := mul_le_mul_of_nonneg_left θz (by linarith)
  have Csz : Cs * z ≤ ε / 4 := by
    have : Cs * z ≤ (Cs + A + 2) * z := mul_le_mul_of_nonneg_right (by linarith) z0
    linarith
  have Ec1 := NF1 c₁ Dc1.sum (by linarith)
  have Ed1 := NF1 (dir x.d (Last.ind F₁)) Dd1.sum (by simp; linarith)
  -- Lemma 55 for `f₁`
  have upF1 := HT x F₁ c₁ τ₁ t8 h64 zεb s1 f1 Dc1 cd1 Dd1 τ1le (by linarith) (by linarith) (by linarith [EF1])
  rw [← hθ] at upF1
  set κ := phi 0 / (r * LastClose.sig x) with hκ
  have κ0 : 0 ≤ κ := by have := sb.1; have := ph.1; positivity
  have κ1 : κ ≤ 1 / 2 := by
    have : κ = phi 0 * (1 / (r * LastClose.sig x)) := by rw [hκ]; ring
    rw [this]; have := mul_le_mul ph.2 sb.2.1 (by have := sb.1; positivity) (by norm_num); linarith
  have hhR : ((x.t - r - 1 : ℕ) : ℝ) = x.t - r - 1 := by
    have : x.t - r - 1 + r + 1 = x.t := by omega
    have : ((x.t - r - 1 : ℕ) : ℝ) + r + 1 = x.t := by exact_mod_cast this
    linarith
  have ls := lamT_sub x (T := (x.t : ℝ) - r - 1) (by linarith) (by linarith)
  have htg : tgt = 1 / 2 - κ * lamT x.n ((x.t : ℝ) - 1) x.u := by rw [htgt, hκ]; ring
  have s2 : lamT x.n x.t x.u - lamT x.n ((x.t - r - 1 : ℕ) : ℝ) x.u ≤ 4 * (r + 1) * θ := by
    rw [hhR]
    have e : 4 * ((x.t : ℝ) - (x.t - r - 1)) / √x.w = 4 * (r + 1) * θ := by rw [hθ]; ring
    linarith [ls.2]
  obtain ⟨fa1, fa2⟩ := final_arith (Cb := Cb) (Cerr := Cerr) (err := Cerr * θ) θ0.le κ0 κ1 htg lowF EF1 upF1 le_rfl
    Cb0 Cbl0.le lsub1.1 s2 (by linarith) Cerr0
  -- conclusions
  have Cmθ : (2 * ((r : ℝ) + 1) + Cb * Cerr + Cbl) * θ ≤ Cm * θ := by
    apply mul_le_mul_of_nonneg_right _ θ0.le
    rw [hCm, mul_comm Cb Cerr]; linarith
  have Cθ : Cm * θ ≤ (Cm + Cm / (p₀ * phi 0 / 2)) * θ :=
    mul_le_mul_of_nonneg_right (by have := div_pos Cm0 kφ; linarith) θ0.le
  rw [show (Cm + Cm / (p₀ * phi 0 / 2)) / √x.w = (Cm + Cm / (p₀ * phi 0 / 2)) * θ by rw [hθ]; ring]
  refine ⟨by linarith, by linarith, fun y => ?_⟩
  have eg := entry_gain (d := x.d) F hn0 y
  have kpos : 0 < knorm x.d (Last.ind F) := lt_of_lt_of_le kφ kF
  have hdir : |dir x.d (Last.ind F) y| = |cen x.d (Last.ind F) y| / knorm x.d (Last.ind F) := by
    unfold dir; rw [abs_div, abs_of_pos kpos]
  rw [hdir, div_le_iff₀ kpos]
  have e1 : |cen x.d (Last.ind F) y| ≤ Cm * θ := by linarith
  have : Cm * θ ≤ Cm / (p₀ * phi 0 / 2) * θ * knorm x.d (Last.ind F) := by
    have := mul_le_mul_of_nonneg_left kF (by positivity : 0 ≤ Cm / (p₀ * phi 0 / 2) * θ)
    have e : Cm / (p₀ * phi 0 / 2) * θ * (p₀ * phi 0 / 2) = Cm * θ := by
      have := ph.1.ne'; have := hp.ne'; field_simp
    linarith
  have : Cm / (p₀ * phi 0 / 2) * θ * knorm x.d (Last.ind F) ≤ (Cm + Cm / (p₀ * phi 0 / 2)) * θ * knorm x.d (Last.ind F) := by
    apply mul_le_mul_of_nonneg_right _ kpos.le
    apply mul_le_mul_of_nonneg_right _ θ0.le; linarith
  linarith

end Locate
