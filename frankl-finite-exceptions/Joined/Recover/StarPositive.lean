module

public import Joined.Recover.StarMarkedPools
public import Joined.Recover.StarSingleChoice
public import Joined.Recover.StarSparseFinish
public import Joined.Recover.StarSparsePool

@[expose] public section

open Finset LastStretch

namespace Window.Recover

/-- The passing threshold link is shifted on the surviving labels. -/
theorem star_threshold_shift {n P x : ℕ} {D : Family n} (hShift : Shifted D)
    (hx : P ≤ x) (hxn : x < n) :
    ∀ A ⊆ range P, starMirror n (insert x A) ∈ D →
      ∀ u ∈ A, ∀ v ∈ range P, v < u → v ∉ A →
        starMirror n (insert x (insert v (A.erase u))) ∈ D := by
  intro A hA hG u hu v hv hvu hvA
  have huP := mem_range.mp (hA hu)
  have hvP := mem_range.mp hv
  have hS : insert x A ⊆ range n := insert_subset (mem_range.mpr hxn)
    (hA.trans (range_mono (hx.trans hxn.le)))
  have h := starMirror_left hShift hS hG (mem_insert_of_mem hu) hvu
    (fun h => (mem_insert.mp h).elim (by omega) hvA)
  rwa [erase_insert_of_ne (show x ≠ u by omega),insert_comm] at h

set_option maxHeartbeats 1400000 in
/-- The two positive-b cases of §8, with finite bounds for the population
sizes and tracking budgets. The mark count is chosen inside the proof. -/
theorem star_positive_contradiction (a : Parameters) (D : Family a.n)
    (hShift : Shifted D) (hAdm : Admissible a D) (ht : 1 ≤ a.t)
    (hn : a.n ≤ a.r*a.d) (hd : 3 ≤ a.d)
    (P b s M : ℕ) (hP : P+a.t+b=a.n) (hPpos : 0 < P)
    (hb : b+3 ≤ a.r) (hbt : b+2 < a.t) (hs : 100 ≤ s)
    (hlarge : s*a.d+(b+1)*(a.d-1)+M+2 ≤ P)
    (hgap : 2*(M+1)*(a.d-1) ≤ s*a.d)
    (γ κ η Δ e : ℝ) (hγ : 0 < γ) (hγκ : γ ≤ κ/2)
    (hmean : avg (range P) (a.d-1) (passRow (fun A => starMirror a.n (insert (P+b) A) ∈ D)) = γ)
    (hsmall : (γ/(κ-γ)^2)^2/2 ≤ γ/4)
    (hM : γ/(κ-γ)^2 * P/(a.d-1 : ℕ) ≤ M)
    (hsize : ((a.d-1 : ℕ) : ℝ)/P ≤ 1/12)
    (hη : 0 < η)
    (hDsteps : (b+1 : ℕ)*η ≤ κ^2/24)
    (hDcost : 3*(2/((s : ℝ)-1)^2/η^2) < κ^2/24)
    (hSsteps : (b+1 : ℕ)*e ≤ γ/8)
    (he : 256 * Real.sqrt (Real.sqrt Δ)/s + 256/(s : ℝ)^2 ≤ e)
    (hScost : 3*(2/((s : ℝ)-1)^2/η^2) < γ/16)
    (hΔ : Δ ≤ 1) (hΔbudget : 2*(2*κ+(b+1 : ℕ)*η) ≤ Δ)
    (hκbudget : 2*κ/s ≤ γ/12)
    (μ₀ μ₁ : ℝ)
    (h₀ : avg ((range P).erase (P-1)) a.d
      (fun X => missingRow D (starMirror a.n X)) ≤ μ₀)
    (h₁ : avg ((range P).erase (P-1)) (a.d-1)
      (fun X => missingRow D (starMirror a.n (insert (P-1) X))) ≤ μ₁)
    (hm : μ₀+(b+1 : ℕ)*η+1/(s : ℝ) ≤ 0.05)
    (hL : 6*(μ₀+(b+1 : ℕ)*η+1/(s : ℝ)) ≤ 1-(μ₁+(b+1 : ℕ)*η)) : False := by
  classical
  let k := a.d-1
  let O := range P
  let y := P-1
  let V := O.erase y
  let C := fun A => starMirror a.n (insert (P+b) A) ∈ D
  let L (x : ℕ) := avg (O.erase x) (k-1) (fun A => passRow C (insert x A))
  let H := O.filter (fun x => κ ≤ L x)
  let W := V \ H
  have hκ : 0 < κ := by linarith
  have hγκ' : γ < κ := by linarith
  have hs2 : 2 ≤ s := by omega
  have hdO : 2*a.d ≤ P :=
    le_trans (Nat.mul_le_mul_right a.d hs2) (by omega)
  have hkO : k ≤ P-1 := by dsimp [k]; omega
  have hy : y ∈ O := mem_range.mpr (by dsimp [y]; omega)
  have hV : V.card=P-1 := by rw [card_erase_of_mem hy,card_range]
  have hinc : Inc O (ms (fun _ : Unit => C) ()) :=
    star_missing_inc (star_threshold_shift hShift (by omega) (by omega))
  have hmax : ∀ x ∈ V, x < y := fun x hx => by
    have hh := (mem_erase.mp hx).1
    have hh' := mem_range.mp (mem_of_mem_erase hx)
    dsimp [y] at *
    omega
  have hk0 : k-1+1=k := by dsimp [k]; omega
  have hkR : ((k-1 : ℕ) : ℝ)+1=k := by exact_mod_cast hk0
  have hlink : L y ≤ γ := by
    have hh := (star_reserved_split hy hmax (show k-1+1 ≤ V.card by rwa [hV,hk0]) hinc).2
    rw [hk0] at hh
    have he : L y = 1-avg V (k-1) (fun A => ms (fun _ : Unit => C) () (insert y A)) := by
      unfold L
      simp_rw [passRow_compl]
      rw [avg_sub,avg_const (show k-1 ≤ V.card by rw [hV]; omega)]
    change avg O k (passRow C) = γ at hmean
    rw [avg_passRow_compl (by rw [card_range]; omega)] at hmean
    rw [he]
    linarith
  have hHO : H ⊆ O := filter_subset _ _
  have hyH : y ∉ H := fun h => (not_le_of_gt hγκ') ((mem_filter.mp h).2.trans hlink)
  have hmark : ∀ x ∈ H, κ ≤ L x := fun x hx => (mem_filter.mp hx).2
  have hHrate : (k : ℝ)*H.card/P ≤ γ/(κ-γ)^2 := by
    have hh := star_marked_labels O H (k-1) hHO (by rw [card_range,hk0]; omega) (passRow C)
      (fun A => by by_cases h : C A <;> simp [passRow,h])
      (fun A => by by_cases h : C A <;> simp [passRow,h]) γ κ hγκ'
      (by rw [hk0]; exact hmean.le) hmark
    simpa only [hkR,card_range,O] using hh
  have hH : H.card ≤ M := by
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (by dsimp [k]; omega : 0 < k)
    have hPp : (0 : ℝ) < P := by exact_mod_cast hPpos
    have hh := (div_le_iff₀ hPp).mp hHrate
    have hm' := (div_le_iff₀ hkpos).mp hM
    exact_mod_cast ((mul_le_mul_iff_of_pos_right hkpos).mp
      (show (H.card : ℝ)*k ≤ (M : ℝ)*k by nlinarith only [hh,hm']))
  have hHV : H ⊆ V := fun x hx => mem_erase.mpr ⟨fun h => hyH (h ▸ hx),hHO hx⟩
  have hWc : W.card = V.card-H.card := card_sdiff_of_subset hHV
  have hW : W ⊆ V := sdiff_subset
  have hlargeW : s*a.d+(b+1)*k+1 ≤ W.card := by rw [hWc,hV]; dsimp [k]; omega
  have hkW : k ≤ W.card :=
    (Nat.sub_le a.d 1).trans ((Nat.le_mul_of_pos_left a.d (by omega : 0 < s)).trans (by omega))
  have hr := star_marked_pool (show 2 ≤ k by dsimp [k]; omega) hy hHO hyH γ κ hγ hγκ
    hmean hmark hlink hsmall (by rwa [card_range]) hkW
  obtain ⟨z,hz,hzero,hone⟩ := hr
  rcases Nat.eq_zero_or_pos z with rfl | hz0
  · have hzero' : γ/3 ≤ avg W k (passRow C) := by simpa using hzero rfl
    have hWne : W.Nonempty := card_pos.mp (by dsimp [k] at hkW; omega)
    let x := W.min' hWne
    have hx : x ∈ W := min'_mem _ _
    have hxu : x < P := mem_range.mp ((hW.trans (erase_subset _ _)) hx)
    have hxH : x ∉ H := (mem_sdiff.mp hx).2
    have hκx : L x ≤ κ := by
      by_contra! h
      exact hxH (mem_filter.mpr ⟨mem_range.mpr hxu,h.le⟩)
    let U := W.erase x
    have hU : U ⊆ V := (erase_subset _ _).trans hW
    have hUc : U.card=W.card-1 := card_erase_of_mem hx
    have hlargeU : s*a.d+(b+1)*k ≤ U.card := by omega
    have hxO : x ∈ O := mem_range.mpr hxu
    have hcond : ((((O.erase x).card - (W.erase x).card : ℕ) : ℝ) * (k-1 : ℕ) /
        (O.erase x).card) ≤ 1/2 := by
      have hn₁ : (O.erase x).card = P-1 := by rw [card_erase_of_mem hxO,card_range]
      have hC : (O.erase x).card - (W.erase x).card ≤ M+1 := by rw [hn₁,card_erase_of_mem hx,hWc,hV]; omega
      have hG : 2*((O.erase x).card - (W.erase x).card)*(k-1) ≤ (O.erase x).card :=
        calc
          _ ≤ 2*(M+1)*k := by gcongr; omega
          _ ≤ _ := hgap.trans (by rw [hn₁]; omega)
      have hG' : (2 : ℝ)*((O.erase x).card - (W.erase x).card : ℕ)*(k-1 : ℕ) ≤ (O.erase x).card := by
        exact_mod_cast hG
      rw [div_le_iff₀ (by rw [hn₁]; exact_mod_cast (by omega : 0 < P-1))]
      linarith
    obtain ⟨hl,hp⟩ := star_sparse_pool (hW.trans (erase_subset _ _)) hx
      (show 1 ≤ k by dsimp [k]; omega) hkW hcond C κ hκx
    have hsR : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
    have hWp : (0 : ℝ) < W.card := by exact_mod_cast card_pos.mpr hWne
    have hratio : (k : ℝ)/W.card ≤ 1/(s : ℝ) := by
      rw [div_le_div_iff₀ hWp hsR,one_mul]
      have h : k*s ≤ W.card := by
        rw [Nat.mul_comm k s]
        exact (Nat.mul_le_mul_left s (Nat.sub_le a.d 1)).trans (by omega)
      exact_mod_cast h
    have hLoss : ((k : ℝ)/W.card)*(2*κ) ≤ γ/12 := by
      have hh := mul_le_mul_of_nonneg_right hratio (show 0 ≤ 2*κ by positivity)
      apply hh.trans
      calc
        _ = 2*κ/s := by ring
        _ ≤ _ := hκbudget
    have hSm : 2*(γ/8) ≤ avg U k (passRow C) := by
      change _ ≤ avg (W.erase x) k (passRow C)
      linarith only [hLoss,hp,hzero']
    have hSu : 2*(V.card-U.card)*k ≤ s*a.d := by
      have hh : V.card-U.card ≤ M+1 := by omega
      exact (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hh)).trans hgap
    have hxlt (v : ℕ) (hv : v ∈ U) : x < v :=
      lt_of_le_of_ne (min'_le _ _ (mem_of_mem_erase hv)) (mem_erase.mp hv).1.symm
    refine star_sparse_finish a D hShift hAdm ht hn (by omega) P b s hP hPpos hb hbt hs U hU x hxu hxlt
      hlargeU hSu (γ/8) η Δ e (by positivity) hη hΔ hSsteps he (by linarith only [hScost])
      hSm ?_ μ₀ μ₁ h₀ h₁ hm hL
    change avg U (k-1) (fun A => passRow C (insert x A)) ≤ 2*κ at hl
    change 2*(avg U (k-1) (fun A => passRow C (insert x A))+(b+1 : ℕ)*η) ≤ Δ
    linarith only [hl,hΔbudget]
  · have h1 : z=1 := by omega
    have hh := hone h1
    rw [h1] at hh
    have hLg : s*a.d+(b+1)*(a.d-1-1) ≤ W.card := by
      have := Nat.mul_le_mul_left (b+1) (Nat.sub_le k 1)
      dsimp [k] at *
      omega
    have hG : 2*(V.card-W.card)*(a.d-1-1) ≤ s*a.d := by
      have hcards : V.card-W.card ≤ M+1 := by omega
      calc
        _ ≤ 2*(M+1)*(a.d-1) := by gcongr; omega
        _ ≤ _ := hgap
    apply star_dense_finish a D hShift hAdm ht hn (by omega) P b s hP hPpos hb hbt hs2 W H hW hHO
      hLg hG (κ^2/24) η hη hDsteps hDcost _ μ₀ μ₁ h₀ h₁ hm hL
    convert hh using 1; ring

end Window.Recover
