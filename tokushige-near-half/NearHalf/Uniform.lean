module

public import NearHalf.Window
public import NearHalf.Printed

@[expose] public section

/-! The general near-half theorem and Tokushige's 2007 Conjecture 1. -/
open EF Finset
noncomputable section
namespace NearHalf
variable {n k r t a : ℕ} {I : Finset ℕ}

theorem core_exists (fit : t+r*a ≤ n) :
    ∃ C : PointSet n, C.card = t+r*a := by
  obtain ⟨C,_,h⟩ := exists_subset_card_eq
    (show t+r*a ≤ (univ : PointSet n).card by simpa using fit)
  exact ⟨C,h⟩

theorem uniform_sharp (ne : I.Nonempty) (fit : ∀ b ∈ I, t+r*b ≤ n)
    (classify : ∀ F : Family n, Intersecting r t F → Uniform k F →
      I.sup (size r t n k) ≤ F.card → ∃ b ∈ I, Model r t b k F) :
    Sharp (n := n) (fun F => Intersecting r t F ∧ Uniform k F)
      (fun F => ∃ b ∈ I, size r t n k b = I.sup (size r t n k) ∧ Model r t b k F)
      (I.sup (size r t n k)) := by
  have bound (F : Family n) (h : Intersecting r t F ∧ Uniform k F) :
      F.card ≤ I.sup (size r t n k) := by
    by_contra! lt
    obtain ⟨b,hb,C,hC,rfl⟩ := classify F h.1 h.2 lt.le
    rw [count_layer C hC] at lt
    exact lt.not_ge (Finset.le_sup hb)
  obtain ⟨a,ha,eq⟩ := exists_mem_eq_sup I ne (size r t n k)
  obtain ⟨C,hC⟩ := core_exists (fit a ha)
  obtain ⟨cross,unif,_,card⟩ := (realized (k := k) (fit a ha)).2 C hC
  refine ⟨⟨_,⟨cross,unif⟩,card.trans eq.symm⟩,bound,fun F => ⟨?_,?_⟩⟩
  · rintro ⟨⟨hf,hu⟩,he⟩
    obtain ⟨b,hb,D,hD,rfl⟩ := classify F hf hu he.ge
    exact ⟨b,hb,(count_layer D hD).symm.trans he,D,hD,rfl⟩
  · rintro ⟨b,hb,he,D,hD,rfl⟩
    obtain ⟨hf,hu,_,hc⟩ := (realized (k := k) (fit b hb)).2 D hD
    exact ⟨⟨hf,hu⟩,hc.trans he⟩

theorem candidate_lower {d δ : ℝ} (hd : 0 < d) (du : d ≤ 1/100)
    (approx : K r t a * (2*d) ≤ δ/4) (hn : 0 < n) (hk : k ≤ n)
    (big : 1 ≤ δ/4*d^2*n) (low : n*(1/2-2*d)+d*n ≤ k)
    (high : k+d*n ≤ n*(1/2+2*d))
    (fit : t+r*a ≤ n) {F : Family n} (hf : Uniform k F)
    (best : size r t n k a ≤ F.card) :
    V r t a - δ ≤ μ (1/2+2*d) (closure F) := by
  obtain ⟨C,hC⟩ := core_exists fit
  have h : Shape r t a (omissions C a) := ⟨C,hC,rfl⟩
  have e := block_change h (show 0 < 1/2-2*d by linarith) (by linarith)
  rw [show 1/2-2*d-1/2 = -(2*d) by ring,abs_neg,abs_of_pos (by positivity : 0 < 2*d)] at e
  have l := chain_upper (show 0 < 1/2-2*d by linarith) (by linarith) hd hn big
    (block_up C a) hk low
  have u := chain_lower (show 0 < 1/2+2*d by linarith) (by linarith) hd hn big
    (closure_up F) hk high
  have mid : density (omissions C a) k ≤ density (closure F) k := by
    apply le_trans _ (density_sub (sub_closure F) k)
    rw [density_uniform hf,density_eq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (count_layer (k := k) C hC).le.trans best
  linarith only [approx,(abs_le.mp e).1,l,u,mid,show 0 ≤ δ by
    have hK : 0 ≤ K r t a := by unfold K; positivity
    linarith [mul_nonneg hK hd.le]]

def budget (L : ℕ) : ℝ := (9/20:ℝ)^L * (tolerance L / 2)

theorem budget_pos (L : ℕ) : 0 < budget L := by
  have := tol_pos L
  unfold budget; positivity

theorem budget_le {i j : ℕ} (h : i ≤ j) : budget j ≤ budget i :=
  mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
    (div_le_div_of_nonneg_right (tol_le h) (by norm_num)) (half_pos (tol_pos j)).le
    (by positivity)

theorem local_of_peaks (hr : 3 ≤ r) (ht : 1 ≤ t) (hi : Peaks r t I) :
    LocalBound r t I (fun n k => I.sup (size r t n k)) := by
  obtain ⟨a,ha⟩ := hi.1
  let L := t+r*I.max' hi.1
  have fit (b) (hb : b ∈ I) : t+r*b ≤ L :=
    Nat.add_le_add_left (Nat.mul_le_mul_left r (le_max' _ _ hb)) _
  obtain ⟨δ,hδ,H,stab⟩ := diagonal_stability hr ht hi ha (budget_pos L)
  obtain ⟨d,hd,du,dδ,approx⟩ := choose_width hδ (K r t a) (by unfold K; positivity)
  let η := min (δ/4) (tolerance L / 2)
  have hη : 0 < η := lt_min (by positivity) (half_pos (tol_pos _))
  obtain ⟨N,le,window⟩ := window_cutoff L hd hη
  refine ⟨d/2,half_pos hd,N+H+1,by omega,fun b hb => (fit b hb).trans (by omega),?_⟩
  intro n hn k hk near
  have hn' : 0 < n := by omega
  have fn' (b) (hb : b ∈ I) : t+r*b ≤ n := (fit b hb).trans (by omega)
  refine ⟨fun b hb => realized (fn' b hb),uniform_sharp hi.1 fn' ?_⟩
  intro F cross hf best
  obtain ⟨large,huge⟩ := window n (by omega)
  obtain ⟨low,high,ranks⟩ := window_bounds hd du hn' large near
  have big {v : ℝ} {m : ℕ} (hv : η ≤ v) (hm : n-L ≤ m) :
      1 ≤ v*d^2*m :=
    huge.trans (mul_le_mul (mul_le_mul_of_nonneg_right hv (sq_nonneg _))
      (by exact_mod_cast hm) (by positivity) (mul_nonneg (hη.le.trans hv) (sq_nonneg _)))
  have lower := candidate_lower hd du approx hn' hk
    (big (min_le_left _ _) (Nat.sub_le _ _)) low high (fn' a ha) hf
    ((Finset.le_sup ha).trans best)
  have close : |1/2+2*d-1/2| < δ := by rw [add_sub_cancel_left,abs_of_pos (by positivity)]; exact dδ
  obtain ⟨b,hb,C,hC,dist⟩ := stab n (by omega) _ close _ (closure_up F)
    (closure_cross cross) lower
  have hcl : C.card ≤ L := hC.le.trans (fit b hb)
  obtain ⟨e,fr⟩ := frame_exists C
  obtain ⟨hc,wide,near',left,right,np,gap⟩ := ranks C.card hcl
  have htol : η ≤ tolerance C.card / 2 := (min_le_right _ _).trans
    (div_le_div_of_nonneg_right (tol_le hcl) (by norm_num))
  refine ⟨b,hb,C,hC,repair_from_mass fr rfl hr ht hC hf cross hc wide near' left right
    ?_ (by linarith : 9/20 ≤ 1/2+2*d) (by linarith) hd gap np
    (big htol (by omega)) (dist.trans_le (budget_le hcl))⟩
  rw [count_layer C hC]
  exact (Finset.le_sup hb).trans best

theorem general_uniform : GeneralUniform := by
  intro r t hr ht
  obtain ⟨I,hi⟩ := peaks_exist hr t
  exact ⟨I,hi,local_of_peaks hr ht hi⟩

theorem conjecture1 : Conjecture1 := conjecture1_of_general general_uniform

end NearHalf
