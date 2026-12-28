module

public import Joined.Recover.StarBudgets
public import Joined.Recover.StarEventually
public import Joined.Recover.StarNoBad

@[expose] public section

open Finset LastStretch

namespace Window.Recover

set_option maxHeartbeats 1800000 in
/-- A finite version of Theorem 8.1. The tolerances depend only on the
limit parameter and the final four lower bounds concern the row count. -/
theorem star_finite_recovery (a : Parameters) (D : Family a.n)
    (hvalid : a.Valid) (hShift : Shifted D) (hAdm : Admissible a D) (hdom : DominatesBlocks a D)
    (hn : a.n ≤ a.r*a.d) (hsize : a.r*a.d ≤ 2*(a.n-a.t)) (hd : 3 ≤ a.d) (hr : 512 ≤ a.r)
    (lam κ ε τ δ : ℝ) (hlam : 0 < lam) (hκ : 0 < κ) (hε : 0 < ε) (hτ : 0 < τ)
    (hδ : 0 ≤ δ) (hlo : lam/2 ≤ a.lam) (hhi : a.lam ≤ lam+1/2)
    (hκ₀ : κ ≤ 1/12) (hκ₁ : κ ≤ Real.exp (-4*(lam+1))/1000)
    (hκ₂ : 1280 * Real.sqrt (Real.sqrt (6*κ)) ≤ Real.exp (-4*(lam+1))/128)
    (hε₀ : ε ≤ κ/4) (hε₁ : ε ≤ κ^2/4096) (hε₂ : ε ≤ κ^4/64)
    (hε₃ : ε ≤ Real.exp (-4*(lam+1))*lam/8)
    (hτ₀ : τ ≤ ε/100) (hτ₁ : τ ≤ 1/100) (hτ₂ : τ ≤ κ) (hτ₃ : τ ≤ κ^2/24)
    (hδ₀ : δ ≤ τ/2) (hδ₁ : δ ≤ lam/16) (hδ₂ : δ ≤ 1/512)
    (hδ₃ : 2*δ ≤ Real.exp (-4*(lam+1))*τ^2/60000)
    (hR₀ : 16 ≤ lam*a.r) (hR₁ : 5 ≤ τ*a.r)
    (hR₂ : 288 ≤ Real.exp (-4*(lam+1))*τ^2*a.r)
    (hR₃ : 819200 ≤ Real.exp (-4*(lam+1))*a.r)
    (hmean : density (block a 0) (· ∉ D) ≤ δ) : D = block a 0 := by
  classical
  let α := Real.exp (-4*(lam+1))
  let r : ℝ := a.r
  let s := a.r/4
  let M := a.r/64
  change κ ≤ α/1000 at hκ₁
  change 1280*Real.sqrt (Real.sqrt (6*κ)) ≤ α/128 at hκ₂
  change 2*δ ≤ α*τ^2/60000 at hδ₃
  change 288 ≤ α*τ^2*r at hR₂
  change 819200 ≤ α*r at hR₃
  have hα : 0 < α := Real.exp_pos _
  have hrp : 0 < r := by dsimp [r]; exact_mod_cast (by omega : 0 < a.r)
  have hs : 100 ≤ s := by dsimp [s]; omega
  have hsn : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hs5 : r/5 ≤ s := by
    have h : a.r ≤ 5*s := by dsimp [s]; omega
    have h' : r ≤ 5*(s : ℝ) := by dsimp [r]; exact_mod_cast h
    linarith
  have hs6 : r/6 ≤ (s : ℝ)-1 := by
    have h : a.r+6 ≤ 6*s := by dsimp [s]; omega
    have h' : r+6 ≤ 6*(s : ℝ) := by dsimp [r]; exact_mod_cast h
    linarith
  have h1s : 1/(s : ℝ) ≤ τ := by
    rw [div_le_iff₀ hsn]
    have h := mul_le_mul_of_nonneg_right hs5 hτ.le
    change 5 ≤ τ*r at hR₁
    nlinarith only [h,hR₁]
  have hRbig : (512 : ℝ) ≤ r := by dsimp [r]; exact_mod_cast hr
  have hsmall : ε+δ ≤ 1/4 := by linarith only [hε₀,hκ₀,hδ₂]
  rcases star_prepare a D hvalid hShift hAdm hdom (by omega) (by omega) hn hsize lam ε δ
    hlam hlo hhi hε₃ hδ (by linarith only [hδ₂]) hsmall hmean with h | hsPrep
  · exact h
  obtain ⟨P,b,hP,hRem,hbδ,hδ',hGood,hγ,hγlow,hγup⟩ := hsPrep
  let G (X : Finset ℕ) := starMirror a.n X ∈ D
  let δ' := avg (range P) a.d (ms (fun _ : Unit => G) ())
  let γ := avg (range P) (a.d-1) (passRow (fun A => starMirror a.n (insert (P+b) A) ∈ D))
  change 0 < γ at hγ
  rw [show -(4*(lam+1)) = -4*(lam+1) by ring] at hγlow
  change α/2*((b : ℝ)/r+δ') ≤ γ at hγlow
  change 0 < b → γ ≤ 2*ε at hγup
  have hMissing (X : Finset ℕ) : ms (fun _ : Unit => G) () X = missingRow D (starMirror a.n X) := by
    by_cases h : G X <;> simp [G,ms,missingRow] at h ⊢
  have hδ'0 : 0 ≤ δ' := avg_nonneg fun A _ _ => ms_nonneg _ _
  have hP3 : 3*(a.r*a.d) ≤ 8*P := by omega
  have hPpos : 0 < P := by have := Nat.mul_pos (by omega : 0 < a.r) (by omega : 0 < a.d); omega
  have hPp : (0 : ℝ) < P := by exact_mod_cast hPpos
  have hb64 : 32*(b+1) ≤ a.r := by
    have h := (div_le_iff₀ hrp).mp hbδ
    have h' := mul_le_mul_of_nonneg_right hδ₂ hrp.le
    have h'' : (32 : ℝ)*((b : ℝ)+1) ≤ r := by nlinarith only [h,h',hRbig]
    dsimp [r] at h''
    exact_mod_cast h''
  have hM64 : 32*(M+2) ≤ a.r := by dsimp [M]; omega
  have hgeometry : s*a.d+(b+1)*(a.d-1)+M+2 ≤ P := by
    have h1 := Nat.mul_le_mul_right a.d (show 4*s ≤ a.r by dsimp [s]; omega)
    have h2 := Nat.mul_le_mul_right a.d hb64
    have h3 := Nat.mul_le_mul_right a.d hM64
    have h4 := Nat.mul_le_mul_left (b+1) (Nat.sub_le a.d 1)
    have h5 := Nat.le_mul_of_pos_right (32*(M+2)) (by omega : 0 < a.d)
    rw [Nat.mul_assoc] at h1 h2 h3 h5
    omega
  have hgap : 2*(M+1)*(a.d-1) ≤ s*a.d := by
    have h1 : 2*(M+1) ≤ s := by dsimp [M,s]; omega
    exact Nat.mul_le_mul h1 (Nat.sub_le _ _)
  have hQ : ((a.d-1 : ℕ) : ℝ)/P ≤ 1/12 := by
    rw [div_le_iff₀ hPp]
    have h1 := Nat.mul_le_mul_right a.d (show 32 ≤ a.r by omega)
    have h2 : 12*(a.d-1) ≤ P := by rw [Nat.mul_comm 3, Nat.mul_assoc] at hP3; omega
    have h2' : (12 : ℝ)*(a.d-1 : ℕ) ≤ P := by exact_mod_cast h2
    linarith
  have hbr : b+3 ≤ a.r := by omega
  have hbt : b+2 < a.t := by
    have hh := (div_le_iff₀ hrp).mp hbδ
    have ht' := (le_div_iff₀ hrp).mp (show lam/2 ≤ (a.t : ℝ)/a.r from hlo)
    have hδr := mul_le_mul_of_nonneg_right hδ₁ hrp.le
    exact_mod_cast (show (b : ℝ)+2 < a.t by nlinarith only [hh,ht',hδr,hR₀])
  let y := P-1
  let V := (range P).erase y
  let μ₀ := avg V a.d (fun X => missingRow D (starMirror a.n X))
  let μ₁ := avg V (a.d-1) (fun X => missingRow D (starMirror a.n (insert y X)))
  have hy : y ∈ range P := mem_range.mpr (by dsimp [y]; omega)
  have hv : V.card = P-1 := by rw [card_erase_of_mem hy,card_range]
  have hmax : ∀ x ∈ V, x < y := fun x hx => by
    have hx' := mem_range.mp (mem_of_mem_erase hx)
    have hx'' := (mem_erase.mp hx).1
    dsimp [y] at *
    omega
  have hinc : Inc (range P) (ms (fun _ : Unit => G) ()) := by
    apply star_missing_inc
    intro A hA hG x hx z _ hxy hzA
    exact starMirror_left hShift (hA.trans (range_mono (by omega))) hG hx hxy hzA
  have hd0 : a.d-1+1=a.d := by omega
  have hdR : ((a.d-1 : ℕ) : ℝ)+1=a.d := by exact_mod_cast hd0
  have hdd : a.d ≤ V.card := by
    rw [hv]
    have := Nat.le_mul_of_pos_left a.d (by omega : 0 < s)
    omega
  have hsplit := star_reserved_split hy hmax (by rwa [hd0]) hinc
  rw [hd0] at hsplit
  have hμ₀ : μ₀ ≤ δ' := by
    dsimp only [μ₀]
    simp_rw [← hMissing]
    exact hsplit.1
  have hμ₀0 : 0 ≤ μ₀ := avg_nonneg (fun X _ _ => by
    rw [← hMissing]; exact ms_nonneg _ _)
  have hμ₁ : μ₁ ≤ 1-ε+3*δ := by
    dsimp only [μ₁]
    simp_rw [← hMissing]
    exact hGood y (mem_range.mp hy)
  have hμ₁r : μ₁ ≤ r*δ' := by
    have hh := avg_split (a := a.d-1) hy (by rw [hd0,card_range]; have := hdd; rw [hv] at this; omega)
      (ms (fun _ : Unit => G) ())
    rw [hd0,hdR,card_range] at hh
    have he : δ' = ((a.d : ℝ)/P)*μ₁+(1-(a.d : ℝ)/P)*μ₀ := by
      have hμe : ms (fun _ : Unit => G) () = (fun X => missingRow D (starMirror a.n X)) :=
        funext hMissing
      change δ' = ((a.d : ℝ)/P)*avg V (a.d-1) (fun A => ms (fun _ : Unit => G) () (insert y A)) +
        (1-(a.d : ℝ)/P)*avg V a.d (ms (fun _ : Unit => G) ()) at hh
      rw [hμe] at hh
      exact hh
    have hq : (a.d : ℝ)/P ≤ 1 := by rw [div_le_one hPp]; exact_mod_cast (by rw [hv] at hdd; omega : a.d ≤ P)
    have hμ := mul_nonneg (sub_nonneg.mpr hq) hμ₀0
    have hL : (a.d : ℝ)/P*μ₁ ≤ δ' := by linarith only [hμ,he]
    have hR : 1/r ≤ (a.d : ℝ)/P := by
      rw [div_le_div_iff₀ hrp hPp,one_mul]
      dsimp [r]
      exact_mod_cast (show P ≤ a.d*a.r by rw [Nat.mul_comm]; omega)
    have hμ₁0 : 0 ≤ μ₁ := avg_nonneg (fun X _ _ => by rw [← hMissing]; exact ms_nonneg _ _)
    have h := (mul_le_mul_of_nonneg_right hR hμ₁0).trans hL
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hrp] at h
    linarith only [h]
  have hμ₀τ : μ₀ ≤ τ := by change δ' ≤ 2*δ at hδ'; linarith only [hδ',hδ₀,hμ₀]
  have hμ₁ε : μ₁+τ ≤ 1-ε/2 := by
    nlinarith only [hμ₁,hδ₀,hτ₀,hε]
  have hsm : μ₀+τ+1/(s : ℝ) ≤ 0.05 := by linarith only [hμ₀τ,h1s,hτ₁]
  have hL : 6*(μ₀+τ+1/(s : ℝ)) ≤ 1-(μ₁+τ) := by linarith only [hμ₀τ,h1s,hτ₀,hμ₁ε,hε]
  exfalso
  by_cases hb0 : b=0
  · subst b
    have hratio : (a.d : ℝ)/(P-(a.d-1) : ℕ) ≤ 1/(s : ℝ) := by
      have hh : s*a.d ≤ P-(a.d-1) := by omega
      have hp : (0 : ℝ) < (P-(a.d-1) : ℕ) := by
        have := Nat.mul_pos (show 0 < s by omega) (show 0 < a.d by omega)
        exact_mod_cast (by omega : 0 < P-(a.d-1))
      rw [div_le_div_iff₀ hp hsn,one_mul]
      rw [mul_comm]
      exact_mod_cast hh
    have hγb : α/2*δ' ≤ γ := by simpa only [Nat.cast_zero,zero_div,zero_add] using hγlow
    have htests : μ₀+μ₁ ≤ (1+r)*δ' := by nlinarith only [hμ₀,hμ₁r]
    have htest : μ₀/((s : ℝ)-1)^2/τ^2+μ₁/((s : ℝ)-1)^2/τ^2 < γ := by
      have hs' : (0 : ℝ) < (s : ℝ)-1 := by linarith only [hrp,hs6]
      rw [← add_div,← add_div,div_lt_iff₀ (sq_pos_of_pos hτ),div_lt_iff₀ (sq_pos_of_pos hs')]
      have hζ : (1+r)*δ' ≤ γ*τ^2*((s : ℝ)-1)^2/2 := by
        have hr' : 1 ≤ r := by linarith only [hRbig]
        have h1 := mul_le_mul_of_nonneg_right (show 1+r ≤ 2*r by linarith only [hr']) hδ'0
        have h2 := mul_le_mul_of_nonneg_left hγb (show 0 ≤ (4*r)/α by positivity)
        have h2' : 2*r*δ' ≤ 4*r*γ/α := by
          convert h2 using 1 <;> field_simp [hα.ne'] <;> ring
        have h3 : 4*r/α ≤ τ^2*((s : ℝ)-1)^2/2 := by
          have hSq := pow_le_pow_left₀ (show 0 ≤ r/6 by positivity) hs6 2
          have h4 := mul_le_mul_of_nonneg_left hSq (sq_nonneg τ)
          have h5 := mul_le_mul_of_nonneg_right hR₂ hrp.le
          rw [div_le_iff₀ hα]
          nlinarith only [mul_le_mul_of_nonneg_left h4 hα.le,h5]
        have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ γ from hγ.le)
        rw [show 4*r*γ/α = 4*r/α*γ by ring] at h2'
        exact ((h1.trans h2').trans h4).trans_eq (by ring)
      have hp := mul_pos (mul_pos (show 0 < γ from hγ) (sq_pos_of_pos hτ)) (sq_pos_of_pos hs')
      linarith only [htests,hζ,hp]
    apply star_no_bad_contradiction a D hShift hAdm (by omega) (by omega) (by omega) hn
      P s (by omega) (by omega) (by omega) τ τ hτ hτ htest
    · linarith only [hsm,hratio]
    · linarith only [hL,hratio]
  · have hb : 0 < b := Nat.pos_of_ne_zero hb0
    let η := τ/(b+1 : ℕ)
    let e := α/(64*r)
    have hη : 0 < η := by dsimp [η]; positivity
    have hηe : (b+1 : ℕ)*η = τ := by
      dsimp [η]
      rw [mul_div_cancel₀ _ (by positivity : ((b+1 : ℕ) : ℝ) ≠ 0)]
    have hγb : α/2*((b : ℝ)/r) ≤ γ := by
      have hh := mul_nonneg hα.le hδ'0
      nlinarith only [hh,hγlow]
    have hγε := hγup hb
    have hkR : (((a.d-1 : ℕ) : ℝ)) > 0 := by exact_mod_cast (by omega : 0 < a.d-1)
    have hPR : (P : ℝ) ≤ 2*r*(a.d-1 : ℕ) := by
      have h := Nat.mul_le_mul_left a.r (show a.d ≤ 2*(a.d-1) by omega)
      have h' : P ≤ a.r*(2*(a.d-1)) := (show P ≤ a.r*a.d by omega).trans h
      have hR' : (P : ℝ) ≤ r*(2*(a.d-1 : ℕ)) := by dsimp [r]; exact_mod_cast h'
      nlinarith only [hR']
    have hMR : r/256 ≤ M := by
      have hh : a.r ≤ 256*M := by dsimp [M]; omega
      have h' : r ≤ 256*(M : ℝ) := by dsimp [r]; exact_mod_cast hh
      linarith
    obtain ⟨hγκ,hmarks,hM⟩ := star_mark_budgets hkR hκ hγ hγε hε₀ hε₁ hε₂ hPp.le hPR hMR
    have hScost : 3*(2/((s : ℝ)-1)^2/η^2) < γ/16 := by
      have hh := star_sparse_cost (S := s) hrp hs6 (by exact_mod_cast hb) hα hτ (hbδ.trans hδ₃)
      push_cast at *
      have heq : η = τ/((b : ℝ)+1) := by dsimp [η]; push_cast; rfl
      rw [← heq] at hh
      exact hh.trans_le (by linarith only [hγb])
    have hDcost : 3*(2/((s : ℝ)-1)^2/η^2) < κ^2/24 :=
      hScost.trans_le (by linarith only [hγε,hε₁,sq_nonneg κ])
    have hSsteps : (b+1 : ℕ)*e ≤ γ/8 := by
      have hh : ((b+1 : ℕ) : ℝ) ≤ 2*(b : ℝ) := by exact_mod_cast (by omega : b+1 ≤ 2*b)
      have he₀ : 0 ≤ e := by dsimp [e]; positivity
      have heq : 2*(b : ℝ)*e = (α/2*((b : ℝ)/r))/16 := by dsimp [e]; ring
      have h' := (mul_le_mul_of_nonneg_right hh he₀).trans_eq heq
      exact h'.trans ((div_le_div_of_nonneg_right hγb (by norm_num : 0 ≤ (16 : ℝ))).trans (by linarith only [hγ]))
    have he : 256*Real.sqrt (Real.sqrt (6*κ))/s + 256/(s : ℝ)^2 ≤ e := by
      have hf : 256*Real.sqrt (Real.sqrt (6*κ))/s ≤ α/(128*r) := by
        refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < r/5) hs5).trans ?_
        have heq : 256*Real.sqrt (Real.sqrt (6*κ))/(r/5) = (1280*Real.sqrt (Real.sqrt (6*κ)))/r := by ring
        rw [heq,show α/(128*r) = (α/128)/r by ring]
        exact div_le_div_of_nonneg_right hκ₂ hrp.le
      have hg : 256/(s : ℝ)^2 ≤ α/(128*r) := by
        have hh : 256/(s : ℝ)^2 ≤ 256/(r/5)^2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (pow_le_pow_left₀ (by positivity) hs5 2)
        refine hh.trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        change 819200 ≤ α*r at hR₃
        nlinarith only [mul_le_mul_of_nonneg_right hR₃ hrp.le]
      dsimp [e]
      linarith only [hf,hg,show α/(128*r)+α/(128*r)=α/(64*r) by ring]
    have hκb : 2*κ/s ≤ γ/12 := by
      have hh := div_le_div_of_nonneg_left (show 0 ≤ 2*κ by positivity) (by positivity : 0 < r/5) hs5
      have hαr := div_le_div_of_nonneg_right hκ₁ hrp.le
      have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
      have hαrb := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbR hα.le) hrp.le
      have hC : 2*κ/(r/5) = 10*(κ/r) := by ring
      rw [hC] at hh
      rw [show α*(1 : ℝ)/r = α/r by ring,show α*(b : ℝ)/r = α*((b : ℝ)/r) by ring] at hαrb
      rw [show (α/1000)/r = (α/r)/1000 by ring] at hαr
      have he := (mul_le_mul_of_nonneg_right (show α/r ≤ α*((b : ℝ)/r) from hαrb) (by norm_num : 0 ≤ (1/100 : ℝ)))
      have hp : 0 ≤ α*((b : ℝ)/r) := by positivity
      nlinarith only [hh,hαr,he,hγb,hp]
    exact star_positive_contradiction a D hShift hAdm hvalid.2.1 hn hd P b s M hP hPpos hbr hbt hs
      hgeometry hgap γ κ η (6*κ) e hγ hγκ rfl hmarks hM hQ hη
      (by rw [hηe]; exact hτ₃) hDcost hSsteps he hScost (by linarith only [hκ₀])
      (by rw [hηe]; linarith only [hτ₂]) hκb μ₀ μ₁ le_rfl le_rfl
      (by rwa [hηe]) (by rwa [hηe])

end Window.Recover
