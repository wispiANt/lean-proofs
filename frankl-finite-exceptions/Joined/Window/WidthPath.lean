module

public import Joined.Window.FrameReduction
public import Joined.Window.Parameters
public import Joined.Window.WidthCentralAtom

@[expose] public section

open Filter
open scoped Topology

namespace Window

/-- The logarithmic rank-zero bound along an increasing pure-width path.
The endpoint values bound the rates and reciprocal ranks along the path. -/
theorem central_width_path_log_bound {a : Parameters} (hv : a.Valid)
    (hu : 0 ≤ a.u) (K v : ℕ) (hk : 0 < K)
    (hK : K + v ≤ a.d) (hm : width a (K + v) < a.n)
    (hg : 0 < (Split.pure a (K + v)).g)
    (hα : (Split.pure a K).α ≤ 1/2)
    (hβ : (Split.pure a (K + v)).β ≤ 1/2) :
    let b := Split.pure a K
    let b' := Split.pure a (K + v)
    |Real.log (b'.W 0 / b.W 0)| ≤ (v : ℝ) *
      (18 / (K : ℝ) + 18 / (b'.g : ℝ) + 4 * |b.α|^2 + 4 * |b'.β|^2) := by
  let b j := Split.pure a (K + j)
  let C := 18 / (K : ℝ) + 18 / ((b v).g : ℝ) +
    4 * |(b 0).α|^2 + 4 * |(b v).β|^2
  have hα₀ : (b 0).α ≤ 1/2 := by simpa [b] using hα
  have hWidth {i j : ℕ} (hij : i ≤ j) : (b i).m ≤ (b j).m := by
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left hij K)) _
  have hOut {i j : ℕ} (hij : i ≤ j) : (b j).N ≤ (b i).N :=
    Nat.sub_le_sub_left (hWidth hij) _
  have hG {i j : ℕ} (hij : i ≤ j) : (b j).g ≤ (b i).g :=
    Nat.sub_le_sub_left (Nat.add_le_add_left hij K) _
  have hM (j : ℕ) (hj : j ≤ v) : (b j).m < a.n := (hWidth hj).trans_lt hm
  have hD (j : ℕ) (hj : j ≤ v) : (b j).K ≤ a.d :=
    (Nat.add_le_add_left hj K).trans hK
  have hGpos (j : ℕ) (hj : j ≤ v) : 0 < (b j).g := lt_of_lt_of_le hg (hG hj)
  have ht : (0 : ℝ) < a.t := by exact_mod_cast hv.2.1
  have hr : (0 : ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 3).trans_le hv.1)
  have hr₃ : (3 : ℝ) ≤ a.r := by exact_mod_cast hv.1
  have hu' : (0 : ℝ) ≤ a.u := by exact_mod_cast hu
  have hMpos (j : ℕ) : (0 : ℝ) < (b j).m := by
    exact_mod_cast Nat.add_pos_left (show 0 < a.t from hv.2.1) _
  have hNpos (j : ℕ) (hj : j ≤ v) : (0 : ℝ) < (b j).N := by
    exact_mod_cast Nat.sub_pos_of_lt (hM j hj)
  have hRates (j : ℕ) (hj : j ≤ v) : 0 ≤ (b j).α ∧ (b j).α ≤ (b 0).α ∧
      0 ≤ (b j).β ∧ (b j).β ≤ (b v).β := by
    obtain ⟨ha, hb⟩ := width_identities hv (K+j) (hM j hj) (hD j hj)
    have ha₀ := (width_identities hv (K+0) (hM 0 (Nat.zero_le v)) (hD 0 (Nat.zero_le v))).1
    have hb₀ := (width_identities hv (K+v) hm hK).2
    change (b j).α = (a.t : ℝ) / (b j).m at ha
    change (b j).β = ((a.t : ℝ) + a.u) / (b j).N at hb
    change (b 0).α = (a.t : ℝ) / (b 0).m at ha₀
    change (b v).β = ((a.t : ℝ) + a.u) / (b v).N at hb₀
    rw [ha, hb, ha₀, hb₀]
    exact ⟨by positivity, div_le_div_of_nonneg_left ht.le (hMpos 0)
      (by exact_mod_cast hWidth (Nat.zero_le j)), by positivity,
      div_le_div_of_nonneg_left (by positivity) (hNpos v le_rfl) (by exact_mod_cast hOut hj)⟩
  have hInside (j : ℕ) (hj : j ≤ v) : 2 * (b j).K ≤ (b j).m := by
    have h := (hRates j hj).1
    unfold Split.α Split.a at h
    have hb : ((b j).K : ℝ) / (b j).m ≤ 1 / (a.r : ℝ) := by
      apply (le_div_iff₀ hr).mpr
      nlinarith only [h]
    have h₂r : (1 : ℝ) / a.r ≤ 1/2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [hr₃])
    have hh := (div_le_iff₀ (hMpos j)).mp (hb.trans h₂r)
    exact_mod_cast (show (2 : ℝ) * (b j).K ≤ (b j).m by linarith)
  have hOutside (j : ℕ) (hj : j ≤ v) : 2 * (b j).g ≤ (b j).N := by
    have h := (hRates j hj).2.2.2.trans hβ
    unfold Split.β Split.e at h
    have hb : ((b j).g : ℝ) / (b j).N ≤ (3/2 : ℝ) / a.r := by
      apply (le_div_iff₀ hr).mpr
      nlinarith only [h]
    have h₂r : (3/2 : ℝ) / a.r ≤ 1/2 := (div_le_iff₀ hr).mpr (by linarith [hr₃])
    have hh := (div_le_iff₀ (hNpos j hj)).mp (hb.trans h₂r)
    exact_mod_cast (show (2 : ℝ) * (b j).g ≤ (b j).N by linarith)
  have hPos (j : ℕ) (hj : j ≤ v) : 0 < (b j).W 0 := by
    have hJ := hD j hj
    have hB := hInside j hj
    have hG := hOutside j hj
    have hrank := rank_card (b j) (hM j hj).le (b j).K (b j).g
      (by unfold Split.g; omega)
    simp only [Int.sub_self] at hrank
    have hd : a.d ≤ a.n := by have := hv.2.2; omega
    unfold Split.W
    rw [hrank, show (slice a.n a.d).card = a.n.choose a.d by simp [slice]]
    exact div_pos (by exact_mod_cast (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))))
      (by exact_mod_cast Nat.choose_pos hd)
  have hStep (j : ℕ) (hj : j < v) :
      |Real.log ((b (j+1)).W 0 / (b j).W 0)| ≤ C := by
    have hj' : j+1 ≤ v := by omega
    have ha := hRates j hj.le
    have hb := hRates (j+1) hj'
    have hstep := central_width_step_log_bound (K+j) (by have := hv.1; omega)
      (by simpa [b, Split.pure, Nat.add_assoc] using hD (j+1) hj')
      (by simpa [b, Split.pure, Nat.add_assoc] using (hM (j+1) hj').le) (by omega)
      (hInside j hj.le)
      (by simpa [Nat.add_assoc] using hGpos (j+1) hj')
      (by simpa [Nat.add_assoc] using hOutside (j+1) hj')
      (by rw [abs_of_nonneg ha.1]; exact ha.2.1.trans hα₀)
      (by
        change |(b (j+1)).β| ≤ 1/2
        rw [abs_of_nonneg hb.2.2.1]
        exact hb.2.2.2.trans hβ)
    change |Real.log ((b (j+1)).W 0 / (b j).W 0)| ≤
      18 / ((K+j : ℕ) : ℝ) + 18 / ((b (j+1)).g : ℝ) +
      4 * |(b j).α|^2 + 4 * |(b (j+1)).β|^2 at hstep
    refine hstep.trans ?_
    unfold C
    rw [abs_of_nonneg ha.1, abs_of_nonneg hb.2.2.1,
      abs_of_nonneg (hRates 0 (Nat.zero_le v)).1,
      abs_of_nonneg (hRates v le_rfl).2.2.1]
    exact add_le_add (add_le_add (add_le_add
      (div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hk) (by exact_mod_cast Nat.le_add_right K j))
      (div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hg) (by exact_mod_cast hG hj')))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.1 ha.2.1 2) (by norm_num)))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.2.2.1 hb.2.2.2 2) (by norm_num))
  have hSum (j : ℕ) (hj : j ≤ v) :
      |Real.log ((b j).W 0 / (b 0).W 0)| ≤ (j : ℝ) * C := by
    induction j with
    | zero => rw [div_self (hPos 0 hj).ne']; simp
    | succ j ih =>
      have hj' : j ≤ v := Nat.le_of_succ_le hj
      have hpos₀ := hPos 0 (Nat.zero_le v)
      have hp := hPos j hj'
      have hpn := hPos (j+1) hj
      have he : Real.log ((b (j+1)).W 0 / (b 0).W 0) =
          Real.log ((b (j+1)).W 0 / (b j).W 0) + Real.log ((b j).W 0 / (b 0).W 0) := by
        rw [Real.log_div hpn.ne' hpos₀.ne', Real.log_div hpn.ne' hp.ne', Real.log_div hp.ne' hpos₀.ne']
        ring
      rw [he]
      exact (abs_add_le _ _).trans ((add_le_add (hStep j hj) (ih hj')).trans_eq (by push_cast; ring))
  simpa [b, C] using hSum v le_rfl


/-- The logarithmic atom clause of §21.2 for either direction of a relative
width change. The block discrepancy clause requires a different argument. -/
theorem width_change_log_atoms :
    ∀ c₁ : ℝ, 0 < c₁ → ∃ C : ℝ, 0 < C ∧
      ∀ (s : Sequence) (K K' : ℕ → ℕ), s.Base → PureWidths s K →
        PureWidths s K' → AssumptionA s K c₁ →
        LittleO (fun i => (K' i : ℝ) - K i) (fun i => K i) →
        let b i := Split.pure (s.params i) (K i)
        let b' i := Split.pure (s.params i) (K' i)
        let v i := |(K' i : ℝ) - K i|
        let pathRate i := max (b i).α (b' i).α + max (b i).β (b' i).β
        ∀ᶠ i in atTop, |Real.log ((b' i).W 0 / (b i).W 0)| ≤
          C * v i * (1 / (K i : ℝ) + (pathRate i)^2) := by
  intro c₁ hc₁
  let C := 36 + 36 / c₁ + 4
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro s K K' hs hP hP' hA hMove
  dsimp only
  let ε := min (1/2 : ℝ) (c₁ / 8)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε₀ : ε ≤ 1/2 := min_le_left _ _
  have hε₁ : ε ≤ c₁ / 8 := min_le_right _ _
  filter_upwards [hP, hP', hA.1.eventually_ge_atTop 1, hA.2.1,
    hA.2.2.1.eventually (gt_mem_nhds (show 0 < (1/8 : ℝ) by norm_num)), hMove ε hε]
    with i hi hi' hK hg hrates hmove
  let a := s.params i
  let k := K i
  let k' := K' i
  let l := min k k'
  let h := max k k'
  let v := h - l
  let b := Split.pure a k
  let cl := Split.pure a l
  let ch := Split.pure a h
  let rate := max b.α (Split.pure a k').α + max b.β (Split.pure a k').β
  have hr : (0 : ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 i).1.1)
  have hlk : l ≤ k := min_le_left _ _
  have hkh : k ≤ h := le_max_left _ _
  have hlh : l ≤ h := hlk.trans hkh
  have hvl : l+v = h := Nat.add_sub_of_le hlh
  have hD : h ≤ a.d := max_le hi.1 hi'.1
  have hm : width a h < a.n := by
    rcases le_total k k' with hle | hle
    · simpa [h, max_eq_right hle] using hi'.2
    · simpa [h, max_eq_left hle] using hi.2
  have hℓm : cl.m ≤ b.m := Nat.add_le_add_left (Nat.mul_le_mul_left _ hlk) _
  have hmh : b.m ≤ ch.m := Nat.add_le_add_left (Nat.mul_le_mul_left _ hkh) _
  have hNh : (0 : ℝ) < ch.N := by exact_mod_cast Nat.sub_pos_of_lt hm
  have hNk : (0 : ℝ) < b.N := by exact_mod_cast Nat.sub_pos_of_lt hi.2
  have hml : (0 : ℝ) < cl.m := by
    exact_mod_cast Nat.add_pos_left (show 0 < a.t from (hs.1 i).1.2.1) (a.r*l)
  have hvEq : (v : ℝ) = |(k' : ℝ) - k| := by
    rcases le_total k k' with hj | hj
    · simp [v, h, l, min_eq_left hj, max_eq_right hj, Nat.cast_sub hj,
        abs_of_nonneg (sub_nonneg.mpr (show (k : ℝ) ≤ k' by exact_mod_cast hj))]
    · simp [v, h, l, min_eq_right hj, max_eq_left hj, Nat.cast_sub hj,
        abs_of_nonpos (sub_nonpos.mpr (show (k' : ℝ) ≤ k by exact_mod_cast hj)), neg_sub]
  have hkPos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from hK)
  have hvB : (v : ℝ) ≤ ε * k := by
    rw [hvEq]
    exact (show |(k' : ℝ) - k| ≤ ε * |(k : ℝ)| from hmove).trans_eq
      (by rw [abs_of_pos hkPos])
  have hv₀ := hvB.trans (mul_le_mul_of_nonneg_right hε₀ hkPos.le)
  have hv₁ := hvB.trans (mul_le_mul_of_nonneg_right hε₁ hkPos.le)
  have hlHalf : (k : ℝ) / 2 ≤ l := by
    have hh : (k : ℝ) ≤ (l : ℝ) + v := by exact_mod_cast (hvl ▸ hkh)
    linarith only [hh, hv₀]
  have hlPos : 0 < l := by exact_mod_cast ((by positivity : (0 : ℝ) < (k : ℝ) / 2).trans_le hlHalf)
  have hgHalf : c₁ * (k : ℝ) / 2 ≤ ch.g := by
    have hh : b.g ≤ ch.g + v := by
      change a.d - k ≤ a.d - h + v
      omega
    have hh' : (b.g : ℝ) ≤ (ch.g : ℝ) + v := by exact_mod_cast hh
    linarith only [hh', hv₁, show c₁ * (k : ℝ) ≤ b.g from hg]
  have hgPos : 0 < ch.g := by exact_mod_cast ((by positivity : 0 < c₁ * (k : ℝ) / 2).trans_le hgHalf)
  let t : ℝ := a.t
  let u : ℝ := a.u
  have ht : 0 < t := by
    change (0 : ℝ) < a.t
    exact_mod_cast (show 0 < a.t from (hs.1 i).1.2.1)
  have hu : 0 ≤ u := by
    change (0 : ℝ) ≤ a.u
    exact_mod_cast ((hs.1 i).2.2.1 : 0 ≤ a.u)
  have hvA := (hs.1 i).1
  have ⟨ha, hb⟩ := width_identities hvA k hi.2 hi.1
  have ⟨hal, _⟩ := width_identities hvA l (hℓm.trans_lt hi.2) (hlh.trans hD)
  have ⟨_, hbh⟩ := width_identities hvA h hm hD
  change b.α = t / b.m at ha
  change b.β = (t+u) / b.N at hb
  change cl.α = t / cl.m at hal
  change ch.β = (t+u) / ch.N at hbh
  have hapos : 0 ≤ b.α := by rw [ha]; positivity
  have hbpos : 0 ≤ b.β := by rw [hb]; positivity
  have hrates' : b.α + b.β < 1/8 := hrates
  have hNscale : (a.r : ℝ) * b.g ≤ 2 * b.N := by
    have he : (a.r : ℝ) * b.g = (1 + b.β) * b.N := by
      unfold Split.β Split.e
      field_simp [hNk.ne']
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (by linarith) hNk.le
  have hNhalf : (b.N : ℝ) / 2 ≤ ch.N := by
    have hDiff : (b.N : ℝ) - ch.N ≤ (a.r : ℝ) * v := by
      have hn₁ : b.N + b.m = a.n := Nat.sub_add_cancel (hmh.trans_lt hm).le
      have hn₂ : ch.N + ch.m = a.n := Nat.sub_add_cancel hm.le
      have hmw : ch.m ≤ b.m + a.r*v := by
        have hvK : h ≤ k + v := by omega
        change a.t + a.r*h ≤ a.t + a.r*k + a.r*v
        rw [Nat.add_assoc, ← Nat.mul_add]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hvK) _
      have hno : (b.N : ℝ) + b.m = a.n := by exact_mod_cast hn₁
      have hnt : (ch.N : ℝ) + ch.m = a.n := by exact_mod_cast hn₂
      have hmf : (ch.m : ℝ) ≤ b.m + (a.r : ℝ)*v := by exact_mod_cast hmw
      linarith only [hno, hnt, hmf]
    have htmp := mul_le_mul_of_nonneg_left hv₁ hr.le
    have hgb := mul_le_mul_of_nonneg_left (show c₁ * (k : ℝ) ≤ b.g from hg) hr.le
    nlinarith only [hDiff, htmp, hgb, hNscale, hNk]
  have hMhalf : (b.m : ℝ) / 2 ≤ cl.m := by
    have hml' : (a.r : ℝ) * ((k : ℝ) / 2) ≤ (a.r : ℝ) * l :=
      mul_le_mul_of_nonneg_left hlHalf hr.le
    simp only [b, cl, Split.pure, width, Nat.cast_add, Nat.cast_mul]
    nlinarith only [ht, hml']
  have hAl : cl.α ≤ 1/2 := by
    rw [hal]
    have hm' : (0 : ℝ) < b.m := by exact_mod_cast (Nat.add_pos_left (show 0 < a.t from hvA.2.1) (a.r*k))
    have hh : t / (b.m : ℝ) ≤ 1/8 := by rw [← ha]; linarith
    apply (div_le_iff₀ hml).mpr
    have ht' := (div_le_iff₀ hm').mp hh
    linarith only [ht', hMhalf, hm']
  have hBh : ch.β ≤ 1/2 := by
    rw [hbh]
    have hh : (t + u) / (b.N : ℝ) ≤ 1/8 := by rw [← hb]; linarith
    apply (div_le_iff₀ hNh).mpr
    have ht' := (div_le_iff₀ hNk).mp hh
    linarith only [ht', hNhalf, hNk]
  have hαL : 0 ≤ cl.α := by rw [hal]; positivity
  have hβH : 0 ≤ ch.β := by rw [hbh]; positivity
  have hrate : cl.α + ch.β ≤ rate := by
    refine add_le_add ?_ ?_
    · rcases le_total k k' with hle | hle
      · exact (show cl.α = b.α by simp [cl, b, l, min_eq_left hle]) ▸ le_max_left _ _
      · exact (show cl.α = (Split.pure a k').α by simp [cl, l, min_eq_right hle]) ▸ le_max_right _ _
    · rcases le_total k k' with hle | hle
      · exact (show ch.β = (Split.pure a k').β by simp [ch, h, max_eq_right hle]) ▸ le_max_right _ _
      · exact (show ch.β = b.β by simp [ch, b, h, max_eq_left hle]) ▸ le_max_left _ _
  have hRateSq : |cl.α|^2 + |ch.β|^2 ≤ rate^2 := by
    rw [abs_of_nonneg hαL, abs_of_nonneg hβH]
    have hh := pow_le_pow_left₀ (add_nonneg hαL hβH) hrate 2
    nlinarith only [hh, mul_nonneg hαL hβH]
  have hPath := central_width_path_log_bound hvA (hs.1 i).2.2.1 l v hlPos
    (by rwa [hvl]) (by rwa [hvl]) (by rwa [hvl]) hAl (by rwa [hvl])
  dsimp only at hPath
  rw [hvl] at hPath
  have hAbs : |Real.log ((Split.pure a k').W 0 / b.W 0)| = |Real.log (ch.W 0 / cl.W 0)| := by
    rcases le_total k k' with hle | hle
    · simp [b, cl, ch, l, h, min_eq_left hle, max_eq_right hle]
    · simp only [b, cl, ch, l, h, min_eq_right hle, max_eq_left hle, ← inv_div
        ((Split.pure a k).W 0) ((Split.pure a k').W 0), Real.log_inv, abs_neg]
  have hRat₁ : 18 / (l : ℝ) ≤ 36 / (k : ℝ) := by
    have hl := (by positivity : (0 : ℝ) < (k : ℝ)/2)
    calc
      _ ≤ 18 / ((k : ℝ)/2) := div_le_div_of_nonneg_left (by norm_num) hl hlHalf
      _ = _ := by ring
  have hRat₂ : 18 / (ch.g : ℝ) ≤ (36 / c₁) / (k : ℝ) := by
    have hg := (by positivity : 0 < c₁ * (k : ℝ) / 2)
    calc
      _ ≤ 18 / (c₁ * (k : ℝ) / 2) := div_le_div_of_nonneg_left (by norm_num) hg hgHalf
      _ = _ := by ring
  have hCoeff : 18 / (l : ℝ) + 18 / (ch.g : ℝ) + 4 * |cl.α|^2 + 4 * |ch.β|^2 ≤
      C * (1 / (k : ℝ) + rate^2) := by
    have hq := mul_le_mul_of_nonneg_left hRateSq (show (0 : ℝ) ≤ 4 by norm_num)
    have hsum := add_le_add hRat₁ hRat₂
    rw [← add_div] at hsum
    calc
      _ ≤ (36 + 36/c₁) / (k : ℝ) + 4 * rate^2 := by linarith only [hsum, hq]
      _ = (36 + 36/c₁) * (1 / (k : ℝ)) + 4 * rate^2 := by ring
      _ ≤ C * (1 / (k : ℝ)) + C * rate^2 := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity)
        · exact mul_le_mul_of_nonneg_right (by unfold C; linarith [div_nonneg (show (0 : ℝ) ≤ 36 by norm_num) hc₁.le]) (sq_nonneg _)
      _ = _ := by ring
  change |Real.log ((Split.pure a k').W 0 / b.W 0)| ≤ C * |(k' : ℝ) - k| * (1 / (k : ℝ) + rate^2)
  rw [hAbs, ← hvEq, mul_comm C, mul_assoc]
  exact hPath.trans (mul_le_mul_of_nonneg_left hCoeff (Nat.cast_nonneg _))

/-- The block discrepancy clause of §21.2, isolated from the log-atom
estimate. It asks for the two blocks' symmetric difference at the smaller
width-change scale. -/
def WidthBlockChange : Prop :=
  ∀ (c₁ : ℝ) (_hc₁ : 0 < c₁) (s : Sequence) (K K' : ℕ → ℕ),
    s.Base → PureWidths s K → PureWidths s K' → AssumptionA s K c₁ →
    LittleO (fun i => (K' i : ℝ) - K i) (fun i => K i) →
    Tendsto (fun i => |(K' i : ℝ) - K i| * (Split.pure (s.params i) (K i)).H^2) atTop (𝓝 0) →
    LittleO (fun i => relDistance (block (s.params i) (K i)) (block (s.params i) (K' i)))
      (fun i => (block (s.params i) (K i)).card)

theorem width_change_iff_block : Stmt_21_2 ↔ WidthBlockChange := by
  constructor
  · intro h c₁ hc₁ s K K' hs hP hP' hA hv hSmall
    obtain ⟨_, _, h⟩ := h c₁ hc₁
    exact (h s K K' hs hP hP' hA hv).2 hSmall
  · intro h c₁ hc₁
    obtain ⟨C, hC, hAtom⟩ := width_change_log_atoms c₁ hc₁
    refine ⟨C, hC, ?_⟩
    intro s K K' hs hP hP' hA hv
    exact ⟨hAtom s K K' hs hP hP' hA hv, h c₁ hc₁ s K K' hs hP hP' hA hv⟩

theorem penalized_width_of_block_change (h : WidthBlockChange) : Stmt_22_2 :=
  penalized_width_of_change (width_change_iff_block.mpr h)

end Window
