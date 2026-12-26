module
public import KSUrectExclude
public import KSUglobal
@[expose] public section

namespace URect
open Finset KS KSWarning KSLocal KSRandom KSScalar KSAttachment U ULocal Filter Topology
noncomputable section

def Extraction (c : ℝ) := ∀ {δ z ε : ℝ}, 0 < δ → 0 < z → 0 < ε →
  ∀ t R : ℕ, 0 < R →
    ∃ κ > (0:ℝ), ∀ L : ℕ, R ≤ L → ∃ ξ > (0:ℝ), Usually c z (fun n s =>
      ∀ P : Finset (Fin n), (P.card:ℝ) ≤ ξ*n →
      (¬ ∃ T : Finset (Fin n), (beta c - δ)*n ≤ T.card ∧
        Disjoint T P ∧ Stable (outside (U.net s) P P) (· ∈ T)) →
      ∃ I : Finset (Fin n), Packet (clock (U.net s) P) t R L I ∧
        κ*n ≤ (span (clock (U.net s) P) I).card ∧
        ((span (clock (U.net s) P) I).card:ℝ) ≤ ε*n)

theorem large_scale {δ : ℝ} (h : 0 < δ) : ∃ R : ℕ, 0 < R ∧ 1 ≤ δ*R := by
  obtain ⟨R,hr⟩ := exists_nat_gt (1/δ)
  have pos : 0 < (R:ℝ) := (by positivity : 0 < 1/δ).trans hr
  exact ⟨R,by exact_mod_cast pos,by linarith [(div_lt_iff₀ h).mp hr]⟩

theorem shrink {δ : ℝ} (h : 0 < δ) (M : ℕ) : ∃ a > (0:ℝ), a*M ≤ δ := by
  refine ⟨δ/(M+1),by positivity,?_⟩
  have := div_mul_cancel₀ δ (by positivity : (M:ℝ)+1 ≠ 0)
  linarith [show 0 < δ/(M+1) by positivity]

theorem robust_of_extract {c : ℝ} (hc : 0 < c) (hne : c ≠ Real.exp 1)
    (extract : Extraction c) : Robust c := by
  intro goal hgoal z hz
  have hz' : 0 < z/4 := by positivity
  obtain ⟨d,hd,e,he,no⟩ := no_ex hc hne
  let δ := min 1 (d/300)
  have hδ : 0 < δ := by unfold δ; positivity
  have room : 300*δ ≤ d := by linarith [show δ ≤ d/300 from min_le_right _ _]
  obtain ⟨R,hr,rd⟩ := large_scale hδ
  obtain ⟨ζ,hζ,crude⟩ := errors_rare hc hδ
  let b := min (ζ/4) (d/3)
  have hb : 0 < b := by unfold b; positivity
  have budget : 3*b ≤ d := by linarith [show b ≤ d/3 from min_le_right _ _]
  have thin : 4*b ≤ ζ := by linarith [show b ≤ ζ/4 from min_le_left _ _]
  obtain ⟨u,K,st⟩ := stats_law hc hz' hb R
  let t := u+R
  let M := volume K (radius t)
  obtain ⟨f,hf,fix⟩ := crude K u t
  obtain ⟨g,hg,mg⟩ := shrink hb M
  let ε := min (min e f) g
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨κ,hκ,force⟩ := extract hgoal hz' hε t R hr
  obtain ⟨J,_,no'⟩ := no κ hκ
  obtain ⟨ρ,hρ,good⟩ := fix κ hκ
  obtain ⟨L₀,_,bl⟩ := large_scale hρ
  let L := max (max L₀ R) J
  have rl : R ≤ L := le_trans (le_max_right _ _) (le_max_left _ _)
  have ll : J ≤ L := le_max_right _ _
  have hl : 1 ≤ ρ*L := bl.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_left _ _))) hρ.le)
  obtain ⟨ξ,hξ,found⟩ := force L rl
  obtain ⟨r,hrr,mr⟩ := shrink (mul_pos hδ hκ) M
  let p := min ξ r / 2
  have hp : 0 < p := by unfold p; positivity
  have left : 2*p ≤ ξ := by unfold p; linarith [min_le_left ξ r]
  have right : 2*p ≤ r := by unfold p; linarith [min_le_right ξ r]
  refine ⟨p,hp,?_⟩
  have all := Usually.and hc.le (Usually.and hc.le found st)
    (Usually.and hc.le (good _ hz') (Usually.not_event (no' u) hz'))
  rw [show z/4+z/4+(z/4+z/4)=z by ring] at all
  refine Usually.imp hc.le all ?_
  rintro n hn s ⟨⟨bad,stat⟩,err,ok⟩ P ps
  by_contra fail
  obtain ⟨I,packet,lo,hi⟩ := bad P (ps.trans (mul_le_mul_of_nonneg_right left hn.le)) fail
  let W := span (clock (U.net s) P) I
  have up : (W.card:ℝ) ≤ min e f*n := hi.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hn.le)
  have mg' : ((W.card * M : ℕ):ℝ) ≤ b*n := by
    rw [Nat.cast_mul]
    have l : (W.card:ℝ) ≤ g*n := hi.trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hn.le)
    linarith only [mul_le_mul_of_nonneg_right l (Nat.cast_nonneg M : (0:ℝ) ≤ M),
      mul_le_mul_of_nonneg_right mg hn.le]
  have mr' : ((P.card * M : ℕ):ℝ) ≤ δ*W.card := by
    rw [Nat.cast_mul]
    have l := ps.trans (mul_le_mul_of_nonneg_right right hn.le)
    linarith only [mul_le_mul_of_nonneg_right l (Nat.cast_nonneg M : (0:ℝ) ≤ M),
      mul_le_mul_of_nonneg_right mr hn.le,mul_le_mul_of_nonneg_left
      (show κ*n ≤ (W.card:ℝ) from lo) hδ.le]
  have sym := U.rev_net s
  obtain ⟨low,high,tr⟩ := stat.outside sym (by omega) W mg'
  have regular := err W lo (up.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn.le))
    (packet.far.large sym (hr.trans_le rl) hl)
    (tr.trans (mul_le_mul_of_nonneg_right thin hn.le))
  apply ok
  refine ⟨W,lo,up.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn.le),?_⟩
  refine packet.ex sym (U.irr s) hr (u := u) (K := K) (by omega) rl hδ (min_le_left _ _) rd rfl
    ?_ mr' room ll ?_ ?_
  · simpa only [Fintype.card_fin] using regular
  · rw [Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left budget _) hn.le).trans low
  rw [Fintype.card_fin]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left budget _) hn.le).trans high
end
end URect
