module

public import KSMoment
public import KSStarLaw
public import KSRectSplit

@[expose] public section
open Finset KS KSAttachment Filter Topology KSScalar
namespace KSRandom
noncomputable section
abbrev Board (n : ℕ) := Finset (Fin n × Fin n)

theorem valid {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ) ∧ 0 ≤ c/n ∧ c/n < 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop c)] with n hn
  have pos : 0 < (n:ℝ) := lt_of_le_of_lt hc hn
  exact ⟨pos,div_nonneg hc pos.le,(div_lt_one pos).mpr hn⟩

theorem vacancy_tail {c ε : ℝ} (hc : 0 ≤ c) (he : 0 < ε) :
    Tendsto (fun n : ℕ => mass (c/n) (fun s : Board n =>
      ε ≤ |(cols s : ℝ)/n - (1-c/n)^rows s|)) atTop (𝓝 0) := by
  refine resampling_concentration hc he (fun _ i s => ind (i ∈ D (rev (net s))))
    (fun _ => cols) (fun n k => (1-c/n)^k) ?_
  filter_upwards [valid hc] with n hn
  obtain ⟨pos,hp,hp'⟩ := hn
  refine ⟨fun _ _ => ind_bounds _, fun s => by simpa [cols] using card_le_univ (D (rev (net s))),
    fun s => sum_ind _, Or.inr cols_down,KSApprox.zero_range hp hp'.le,
    KSApprox.zero_lip hp hp'.le,?_⟩
  simp only [predictionError,star_zero,sub_self,abs_zero,avg_const,sum_const_zero]
  have a : 0 ≤ changeSum (c/n) (rows (U := Fin n)) := by
    apply sum_nonneg
    intro i _
    exact (avg_const (V := Fin n × Fin n) (c/n) 0).symm.le.trans
      (avg_mono hp hp'.le fun _ => abs_nonneg _)
  have := sub_nonneg.mpr hp'.le
  positivity

theorem touch_tail {c ε : ℝ} (hc : 0 ≤ c) (he : 0 < ε) :
    Tendsto (fun n : ℕ => mass (c/n) (fun s : Board n =>
      ε ≤ |(touched s : ℝ)/n - probTwo (c/n) (rows s)|)) atTop (𝓝 0) := by
  refine resampling_concentration hc he (fun _ i s => ind (touch i s))
    (fun _ => touched) (fun n => probTwo (c/n)) ?_
  filter_upwards [valid hc] with n hn
  obtain ⟨_,hp,hp'⟩ := hn
  refine ⟨fun _ _ => ind_bounds _, fun s => by
    simpa [touched] using card_le_univ (nbr (net s) (D (net s))),
    fun s => sum_ind (nbr (net s) (D (net s))), Or.inl touched_up,
    KSApprox.two_range hp hp'.le, KSApprox.two_lip hp hp'.le,?_⟩
  simpa only [predictionError,Fintype.card_fin] using sum_error (U := Fin n) hp hp'

theorem approx_tail {c ε δ : ℝ} (hc : 0 ≤ c) (_he : 0 < ε) (hd : 0 < δ)
    (f : ∀ n, Board n → ℕ) (g' : ℕ → ℕ → ℝ) (h : ℝ → ℝ)
    (tail : Tendsto (fun n : ℕ => mass (c/n) (fun s : Board n =>
      ε/2 ≤ |(f n s : ℝ)/n - g' n (rows s)|)) atTop (𝓝 0))
    (close : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k ≤ n → |g' n k - h (k/n)| ≤ ε/2) :
    ∀ᶠ n : ℕ in atTop, mass (c/n) (fun s : Board n =>
      ε < |(f n s : ℝ)/n - h (rows s/n)|) ≤ δ := by
  filter_upwards [valid hc,close,tail.eventually (ge_mem_nhds hd)] with n hn eq b
  refine le_trans (mass_mono hn.2.1 hn.2.2.le ?_) b
  intro s hs
  have h1 := eq (rows s) (by simpa [rows] using card_le_univ (D (net s)))
  linarith [abs_sub_le ((f n s:ℝ)/n) (g' n (rows s)) (h (rows s/n))]

theorem cols_tail {c ε δ : ℝ} (hc : 0 ≤ c) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, mass (c/n) (fun s : Board n =>
      ε < |(cols s : ℝ)/n - g c (rows s/n)|) ≤ δ :=
  approx_tail hc he hd (fun _ => cols) (fun n k => (1-c/n)^k) (g c)
    (vacancy_tail hc (half_pos he)) (KSApprox.zero_approx hc (half_pos he))

theorem touched_tail {c ε δ : ℝ} (hc : 0 ≤ c) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, mass (c/n) (fun s : Board n =>
      ε < |(touched s : ℝ)/n - (1-(1+c*(rows s/n))*g c (rows s/n))|) ≤ δ :=
  approx_tail hc he hd (fun _ => touched) (fun n => probTwo (c/n))
    (fun x => 1-(1+c*x)*g c x) (touch_tail hc (half_pos he))
    (KSApprox.two_approx hc (half_pos he))

/-- Transposing the Bernoulli array preserves its law. -/
theorem transpose {n : ℕ} (p : ℝ) (P : (Fin n → Fin n → Prop) → Prop) :
    mass p (fun s => P (rev (net s))) = mass p (fun s => P (net s)) := by
  let e := (Equiv.prodComm (Fin n) (Fin n)).toEmbedding
  have h (s : Board n) : rev (net s) = net (KSRect.proj e s) := by
    funext i j
    simp only [net,rev,KSRect.proj,mem_filter,mem_univ,true_and]
    rfl
  simp_rw [h]
  rw [← avg_ind, ← avg_ind]
  exact KSRect.proj_avg p e (fun s => ind (P (net s)))

#print axioms cols_tail
#print axioms touched_tail
#print axioms transpose
end
end KSRandom
