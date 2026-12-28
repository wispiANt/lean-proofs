module

public import Joined.Recover.StarLinkAverage
public import Joined.Recover.StarSlice

@[expose] public section

open Finset LastStretch

namespace Window.Recover

set_option maxHeartbeats 1000000 in
/-- The cutoff and counting stages of Theorem 8.1. Either the family is
already the star or the resulting threshold link is positive and has the
bounds in (8.2). All densities use the original uniform slices. -/
theorem star_prepare (a : Parameters) (D : Family a.n)
    (hvalid : a.Valid) (hShift : Shifted D) (hAdm : Admissible a D)
    (hdom : DominatesBlocks a D) (hr : 8 ≤ a.r) (hd : 0 < a.d)
    (hne : a.n ≤ a.r*a.d) (hsize : a.r*a.d ≤ 2*(a.n-a.t))
    (lam ε δ : ℝ) (hlam : 0 < lam) (hlaml : lam/2 ≤ a.lam)
    (hlamu : a.lam ≤ lam+1/2) (hε : ε ≤ Real.exp (-4*(lam+1))*lam/8)
    (hδ : 0 ≤ δ) (hδu : δ ≤ 1/8) (hsmall : ε+δ ≤ 1/4)
    (hmean : density (block a 0) (· ∉ D) ≤ δ) :
    let G := fun X => starMirror a.n X ∈ D
    let α := Real.exp (-(4*(lam+1)))
    D = block a 0 ∨ ∃ P b : ℕ, P+a.t+b=a.n ∧
      3*(a.n-a.t) ≤ 4*P ∧ (b : ℝ)/a.r ≤ 2*δ ∧
      let δ' := avg (range P) a.d (ms (fun _ : Unit => G) ())
      let γ := avg (range P) (a.d-1) (fun A => passRow G (insert (P+b) A))
      δ' ≤ 2*δ ∧
      (∀ y < P, avg ((range P).erase y) (a.d-1)
        (fun A => ms (fun _ : Unit => G) () (insert y A)) ≤ 1-ε+3*δ) ∧
      0 < γ ∧ α/2*((b : ℝ)/a.r+δ') ≤ γ ∧ (0 < b → γ ≤ 2*ε) := by
  classical
  dsimp only
  let P₀ := a.n-a.t
  let G (X : Finset ℕ) := starMirror a.n X ∈ D
  let cap := 4*(lam+1)
  let α := Real.exp (-cap)
  have hα : 0 < α := Real.exp_pos _
  have hP₀n : P₀ ≤ a.n := Nat.sub_le _ _
  have hP₀d : 2*a.d ≤ P₀ := by
    have hh := Nat.mul_le_mul_right a.d (show 4 ≤ a.r by omega)
    dsimp [P₀]
    omega
  have hs (S : Finset ℕ) (hS : S ⊆ range a.n) (hg : G S)
      (x : ℕ) (hx : x ∈ S) (y : ℕ) (hxy : y < x) (hyS : y ∉ S) :
      G (insert y (S.erase x)) := starMirror_left hShift hS hg hx hxy hyS
  have hinc := star_missing_inc (V := range P₀) (G := G)
    (fun A hA hG x hx y _ hxy hyA => hs A (hA.trans (range_mono hP₀n)) hG x hx y hxy hyA)
  have hi : avg (range P₀) a.d (ms (fun _ : Unit => G) ()) ≤ δ :=
    (star_initial_mean a D).trans_le hmean
  obtain ⟨P,b,hPb,hdP,hRem,hBad,hMean,hGood,hTail⟩ :=
    star_bad_cut P₀ a.d (by omega) hP₀d G hinc δ ε hδ hsmall hδu hi
  have hn : P+a.t+b=a.n := by dsimp [P₀] at hPb; have := hvalid.2.2; omega
  have hPOr : P ≤ a.r*a.d := by omega
  have hdP' : a.d < P := by omega
  let I := Ico P a.n
  let O := range P
  have hI : I.Nonempty := ⟨P,mem_Ico.mpr ⟨le_rfl,by have := hvalid.2.1; omega⟩⟩
  have hIO : Disjoint I O := disjoint_left.mpr fun x hx hy =>
    (not_le_of_gt (mem_range.mp hy)) (mem_Ico.mp hx).1
  have hUnion : I ∪ O = range a.n := by
    ext x
    simp only [I,O,mem_union,mem_Ico,mem_range]
    omega
  have hIcard : I.card = b+a.t := by dsimp [I]; rw [Nat.card_Ico]; omega
  have hOcard : O.card=P := card_range P
  have hP₀pos : (0 : ℝ) < P₀ := by exact_mod_cast (by omega : 0 < P₀)
  have hrpos : (0 : ℝ) < a.r := by exact_mod_cast (by omega : 0 < a.r)
  have hr8 : (8 : ℝ) ≤ a.r := by exact_mod_cast hr
  have hrd : (P₀ : ℝ) ≤ (a.r : ℝ)*a.d := by exact_mod_cast hP₀n.trans hne
  have hrate : (b : ℝ)/a.r ≤ 2*δ := by
    refine le_trans ?_ hBad
    rw [div_le_div_iff₀ hrpos hP₀pos]
    exact (mul_le_mul_of_nonneg_left hrd (Nat.cast_nonneg b)).trans (by ring_nf; rfl)
  have hdc : (0 : ℝ) < a.d := by exact_mod_cast hd
  have hP' : (a.d : ℝ) < P := by exact_mod_cast hdP'
  have hden : (a.r : ℝ)*a.d ≤ 4*((P : ℝ)-a.d) := by
    have hsizeR : (a.r : ℝ)*a.d ≤ 2*P₀ := by exact_mod_cast hsize
    have hRemR : (3 : ℝ)*P₀ ≤ 4*P := by exact_mod_cast hRem
    nlinarith only [hsizeR,hRemR,mul_le_mul_of_nonneg_right hr8 hdc.le]
  have hcap : (I.card : ℝ)*a.d/(O.card-a.d) ≤ cap := by
    rw [hIcard,hOcard,Nat.cast_add,div_le_iff₀ (sub_pos.mpr hP')]
    have hrt := (div_le_iff₀ hrpos).mp hrate
    have ht' := (div_le_iff₀ hrpos).mp (show (a.t : ℝ)/a.r ≤ lam+1/2 from hlamu)
    have hb' : (b : ℝ)+a.t ≤ (lam+1)*a.r := by
      nlinarith only [hrt,ht',mul_le_mul_of_nonneg_right hδu hrpos.le]
    have h1 := mul_le_mul_of_nonneg_right hb' hdc.le
    have h2 := mul_le_mul_of_nonneg_left hden (show 0 ≤ lam+1 by linarith)
    dsimp [cap]
    nlinarith only [h1,h2]
  let total := ∑ X ∈ (I ∪ O).powersetCard a.d, passRow G X
  have htotal : total = D.card := by dsimp [total]; rw [hUnion]; exact star_total_count a D hAdm.1
  have hdom0 : (block a 0).card ≤ D.card := hdom 0 (by simpa [width] using (show a.t ≤ a.n by omega))
  have hlarge : ((O.card+b).choose a.d : ℝ) ≤ total := by
    rw [htotal,hOcard, hPb, ← star_block_card]
    exact_mod_cast hdom0
  have hshift' : ∀ A ⊆ I, ∀ B ⊆ O, ∀ x ∈ A, ∀ y ∈ O \ B,
      G (A ∪ B) → G (A.erase x ∪ insert y B) := by
    intro A hAI B hBO x hx y hy hG
    have hxI := mem_Ico.mp (hAI hx)
    obtain ⟨hyO,hyB⟩ := mem_sdiff.mp hy
    have hyP := mem_range.mp hyO
    have hsub : A ∪ B ⊆ range a.n := hUnion ▸ union_subset_union hAI hBO
    have hyA : y ∉ A := fun h => disjoint_left.mp hIO (hAI h) hyO
    have hxB : x ∉ B := fun h => disjoint_left.mp hIO (hAI hx) (hBO h)
    have hh := hs _ hsub hG x (mem_union_left _ hx) y (by omega) (by simp [hyA,hyB])
    rw [erase_union_distrib,erase_eq_of_notMem hxB,← union_insert] at hh
    exact hh
  let β := avg I 1 (fun A => avg O (a.d-1) (fun B => passRow G (A ∪ B)))
  let δ' := avg O a.d (ms (fun _ : Unit => G) ())
  let γ := avg O (a.d-1) (fun A => passRow G (insert (P+b) A))
  have hO : a.d < O.card := by rwa [hOcard]
  have hβ : α*((b : ℝ)/a.r+δ') ≤ β :=
    star_counting_lower hd hI hO (by rwa [hOcard]) hIO cap hcap G hshift' hlarge
  have hδ' : 0 ≤ δ' := avg_nonneg fun A _ _ => ms_nonneg _ _
  have hβsplit : β ≤ γ + ((b : ℝ)/(b+a.t))*(2*ε) := by
    have hn' : P+b+a.t=a.n := by omega
    have hlink := star_link_average P b a.t (a.d-1) (by have := hvalid.2.1; omega) G
      ?_ ε hTail
    · rwa [hn'] at hlink
    · intro A hA x hx y hy hxy hG
      rw [hn'] at hx hy
      obtain ⟨hxP,hxn⟩ := mem_Ico.mp hx
      obtain ⟨hyP,hyn⟩ := mem_Ico.mp hy
      have hxA : x ∉ A := fun h => (not_le_of_gt (mem_range.mp (hA h))) hxP
      have hyA : y ∉ A := fun h => (not_le_of_gt (mem_range.mp (hA h))) hyP
      have hS : insert x A ⊆ range a.n :=
        insert_subset (mem_range.mpr hxn) (hA.trans (range_mono (by omega)))
      have hh := hs _ hS hG x (mem_insert_self _ _) y hxy
        (fun h => (mem_insert.mp h).elim hxy.ne hyA)
      rwa [erase_insert hxA] at hh
  have hε' : ε ≤ α*lam/8 := by simpa only [α,cap,neg_mul] using hε
  have hsplit : ((b : ℝ)/(b+a.t))*(2*ε) ≤ (α/2)*((b : ℝ)/a.r) := by
    have ht : (0 : ℝ) < a.t := by exact_mod_cast (by have := hvalid.2.1; omega : 0 < a.t)
    have hbt : 0 < (b : ℝ)+a.t := by positivity
    have htR := (le_div_iff₀ hrpos).mp (show lam/2 ≤ (a.t : ℝ)/a.r from hlaml)
    have hh : 2*ε*a.r ≤ α/2*((b : ℝ)+a.t) := by
      have h1 := mul_le_mul_of_nonneg_right hε' hrpos.le
      have h2 := mul_le_mul_of_nonneg_left htR hα.le
      nlinarith only [h1,h2,mul_nonneg hα.le (Nat.cast_nonneg b)]
    calc
      _ = (b : ℝ)*(2*ε/((b : ℝ)+a.t)) := by ring
      _ ≤ (b : ℝ)*((α/2)/a.r) :=
        mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hbt hrpos).mpr hh) (Nat.cast_nonneg b)
      _ = _ := by ring
  have hβγ : β ≤ γ + (α/2)*((b : ℝ)/a.r) := hβsplit.trans (add_le_add_right hsplit γ)
  have hγ := star_threshold_link_lower hα.le hδ' hβ hβγ
  by_cases hβ0 : β = 0
  · left
    have hrate0 : (b : ℝ)/a.r = 0 := by
      have h := (mul_le_mul_iff_of_pos_left hα).mp
        (show α*((b : ℝ)/a.r+δ') ≤ α*0 by simpa [hβ0] using hβ)
      have hq : 0 ≤ (b : ℝ)/a.r := by positivity
      linarith
    have hb0 : b=0 := by
      have hdv := (div_eq_zero_iff.mp hrate0).resolve_right hrpos.ne'
      exact_mod_cast hdv
    have hδ0 : δ'=0 := by
      have hh : α*δ' ≤ 0 := by simpa [hβ0,hrate0] using hβ
      exact le_antisymm (nonpos_of_mul_nonpos_right hh hα) hδ'
    have hupper := star_extra_row_count hd hI hO hIO G hshift'
    change total ≤ _ + β * _ * _ at hupper
    rw [avg_passRow_compl hO.le] at hupper
    change total ≤ (O.card.choose a.d : ℝ)*(1-δ')+β*_*_ at hupper
    simp only [hβ0,hδ0,sub_zero,mul_one,zero_mul,add_zero,htotal,hOcard] at hupper
    have hPk : P=a.n-a.t := by omega
    have hmissing : density (block a 0) (· ∉ D) = 0 := by
      rw [← star_initial_mean a D, ← hPk]
      exact hδ0
    have hsD : block a 0 ⊆ D := by
      have hcard : 0 < (block a 0).card := by
        rw [star_block_card, ← hPk]
        exact Nat.choose_pos hdP
      unfold density at hmissing
      have hfilter : ((block a 0).filter (· ∉ D)).card = 0 := by
        have h := (div_eq_zero_iff.mp hmissing).resolve_right (by exact_mod_cast hcard.ne')
        exact_mod_cast h
      intro X hX
      by_contra hXD
      have hh : X ∈ (block a 0).filter (· ∉ D) := mem_filter.mpr ⟨hX,hXD⟩
      simp [card_eq_zero.mp hfilter] at hh
    apply (eq_of_subset_of_card_le hsD ?_).symm
    rw [star_block_card, ← hPk]
    exact_mod_cast hupper
  · right
    have hbpos : 0 ≤ (b : ℝ)/a.r := by positivity
    have hβpos : 0 < β := lt_of_le_of_ne
      ((mul_nonneg hα.le (add_nonneg hbpos hδ')).trans hβ) (Ne.symm hβ0)
    have hγpos : 0 < γ := by
      have hh := mul_le_mul_of_nonneg_left (show (b : ℝ)/a.r ≤ (b : ℝ)/a.r+δ' by linarith) hα.le
      nlinarith only [hh.trans hβ,hβγ,hβpos]
    have hγup (hb : 0 < b) : γ ≤ 2*ε := by
      have hPn : P+b < a.n := by have := hvalid.2.1; omega
      have hm : γ ≤ avg O (a.d-1) (fun A => passRow G (insert P A)) := by
        apply avg_mono
        intro A hA _
        by_cases h : G (insert (P+b) A)
        · have hxA : P+b ∉ A := fun h => by have := mem_range.mp (hA h); omega
          have hyA : P ∉ A := fun h => (lt_irrefl P) (mem_range.mp (hA h))
          have hh := hs _ (insert_subset (mem_range.mpr hPn) (hA.trans (range_mono (by omega))))
            h (P+b) (mem_insert_self _ _) P (by omega)
            (fun hm => (mem_insert.mp hm).elim (by omega) hyA)
          rw [erase_insert hxA] at hh
          unfold passRow
          rw [ite_eq_left h,ite_eq_left hh]
        · unfold passRow
          rw [ite_eq_right h]
          split_ifs <;> norm_num
      exact hm.trans (hTail hb)
    exact ⟨P,b,hn,hRem,hrate,hMean,hGood,hγpos,hγ,hγup⟩

end Window.Recover
