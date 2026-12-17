module

public import Inducibility.Transfer

@[expose] public section
noncomputable section
namespace Inducibility
open Filter Topology Scalar
open scoped Classical

/-- Data of a slope violation after penalized maximization. -/
structure Violation (K : ℝ) (i : ℕ) where
  t : ℕ
  large : i ≤ t
  q : ℕ
  x : ℝ
  win : Window t K x q
  α : Type
  [finite : Fintype α]
  M : Model α
  pos : 0 < M.p
  close : |1/M.p-q| ≤ 1/2
  near : F t x - M.S t ≤ Window.C K / (t:ℝ)^4
  fail : F t (1/(q:ℝ)) - |M.p-1/q| < M.S t
  opt : ∀ v, 0 < M.w v → (t:ℝ) * (M.S t - (M.h t v).2) ≤ 2*Real.sqrt t

theorem no_violations {K : ℝ} (V : ∀ i, Violation K i) : False := by
  let t := fun i => (V i).t
  let q := fun i => (V i).q
  let x := fun i => (V i).x
  let β := fun i => (V i).α
  let : ∀ i, Fintype (β i) := fun i => (V i).finite
  let M : ∀ i, Model (β i) := fun i => (V i).M
  have ht : Tendsto t atTop atTop := tendsto_atTop_mono (fun i => (V i).large) tendsto_id
  have hw : ∀ i, Window (t i) K (x i) (q i) := fun i => (V i).win
  have hp := Window.mean_limit (p := fun i => (M i).p) ht hw
    (fun i => (V i).pos) (fun i => (V i).close)
  have hs : Tendsto (fun i => (M i).S (t i)) atTop (𝓝 (Real.exp (-1))) := by
    have hu := opt_F_limit (p := x) ht (Eventually.of_forall fun i => (hw i).opt)
    have hz := ((inv_n ht).pow 4).const_mul (Window.C K)
    simp only [inv_pow, ← div_eq_mul_inv, zero_pow (by decide : 4 ≠ 0),mul_zero] at hz
    have hl := hu.sub hz
    rw [sub_zero] at hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
      (fun i => sub_le_comm.mp (V i).near)
      (fun i => unrestricted (M i) (hw i).large (hw i).opt)
  obtain ⟨Δ,hΔ,hd,hl⟩ := Cutoff.exists_degree_bound M ht hp hs (B_upper M ht hs)
    (Eventually.of_forall fun i => (V i).opt)
  let N := fun i => (M i).trim
  have hdeg : ∀ i v, (N i).d v ≤ Δ i := fun i => (M i).trim_d_le (hΔ i) (hd i)
  have hp' : Tendsto (fun i => (t i:ℝ)^2*(N i).p) atTop (𝓝 2) := by simpa [N] using hp
  have hloss := Model.eventual_loss N ht hp' (Eventually.of_forall hdeg) hl
  have hsmall := hl.const_mul (7200*(4*K+1))
  rw [mul_zero] at hsmall
  obtain ⟨i,hi,h1,h2⟩ := (hloss.and ((hp'.eventually_const_lt (by norm_num : (1:ℝ)<2)).and
    (hsmall.eventually_lt_const zero_lt_one))).exists
  have hpos : 0 < (N i).p := by simpa [N,M] using (V i).pos
  have hclose : |1/(N i).p-q i| ≤ 1/2 := by simpa [N,M,q] using (V i).close
  have h := (hw i).absorb (N i) hpos hclose (hdeg i) h1.le h2.le hi
  apply (V i).fail.not_ge
  simpa only [N, Model.trim_p, Model.trim_S] using h

theorem eventually_slope (K : ℝ) :
    ∀ᶠ t in atTop, ∀ x q, Window t K x q → Slope t q := by
  by_contra hn
  have h : ∀ i, Nonempty (Violation K i) := by
    intro i
    have hf : ∃ᶠ t in atTop, ¬ ∀ x q, Window t K x q → Slope t q := by
      exact not_eventually.mp hn
    have ht : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    obtain ⟨t,hh,hi,hk,ha⟩ := (hf.and_eventually ((eventually_ge_atTop i).and
      ((ht.eventually (eventually_ge_atTop K)).and
      ((Real.tendsto_sqrt_atTop.comp ht).eventually (eventually_ge_atTop (16*Window.C K)))))).exists
    unfold Slope at hh
    push Not at hh
    obtain ⟨x,q,hw,α,inst,M,hp,hn,hv⟩ := hh
    obtain ⟨N,hp',hn',hu,hv',ho⟩ := hw.improve hk ha M hp hn hv
    exact ⟨⟨t,hi,q,x,hw,α,N,hp',hn',hu,hv',ho⟩⟩
  exact no_violations (fun i => Classical.choice (h i))

theorem consecutive (k : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ x : ℝ, Opt t x ∧ ∀ i : Fin k,
      peak (profile t) (1-1/(((⌈1/x⌉₊ + i.val : ℕ) : ℝ)+1)) := by
  filter_upwards [eventually_slope ((k:ℝ)+2), eventually_ge_atTop 8] with t hs ht
  obtain ⟨x,ho⟩ := exists_opt (show 3 ≤ t by omega)
  refine ⟨x,ho,fun i => ?_⟩
  have hlo := Nat.le_ceil (1/x)
  have hhi := Nat.ceil_lt_add_one (one_div_pos.mpr ho.mem.1).le
  have hi : (i.val:ℝ) < k := by exact_mod_cast i.isLt
  have hq : 1/x ≤ ((⌈1/x⌉₊ + i.val : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i.val]
  apply peak_of_slope (by omega) ho hq
  rw [← Nat.cast_add_one]
  exact hs x _ ⟨ht,ho,by push_cast at *; linarith,by push_cast; linarith⟩

end Inducibility
