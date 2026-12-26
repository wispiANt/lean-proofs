module
public import KSUrectRoles
public import KSUlocalMoment
public import KSUlocalDense
@[expose] public section
namespace URect
open Finset KS KSWarning KSLocal KSRandom KSScalar KSAttachment U ULocal Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [LinearOrder V]
variable {c z w δ ε : ℝ}

def Usually (c z : ℝ) (P : ∀ n, Board n → Prop) :=
  ∀ᶠ n : ℕ in atTop, mass (c/n) (fun s : Board n => ¬P n s) ≤ z

theorem Usually.and (hc : 0 ≤ c) {P Q : ∀ n, Board n → Prop} (p : Usually c z P)
    (q : Usually c w Q) : Usually c (z+w) (fun n s => P n s ∧ Q n s) := by
  unfold Usually at *
  filter_upwards [p,q,valid hc] with n hp hq h
  refine (cover h.2.1 h.2.2.le (B := fun s => ¬ P n s) ({()} : Finset Unit)
    (fun _ s => ¬ Q n s) ?_).trans ?_
  · intro s hs
    by_cases m : P n s
    · exact .inr ⟨(),by simp,fun n => hs ⟨m,n⟩⟩
    exact .inl m
  rw [sum_singleton]
  exact add_le_add hp hq

theorem Usually.imp (hc : 0 ≤ c) {P Q : ∀ n, Board n → Prop} (p : Usually c z P)
    (f : ∀ n : ℕ, 0 < (n:ℝ) → ∀ s, P n s → Q n s) : Usually c z Q := by
  unfold Usually at *
  filter_upwards [p,valid hc] with n hp h
  exact (mass_mono h.2.1 h.2.2.le (fun s => mt (f n h.1 s))).trans hp

theorem Usually.not_event {P : ∀ n, Board n → Prop}
    (p : Tendsto (fun n : ℕ => mass (c/n) (P n)) atTop (𝓝 0)) (hz : 0 < z) :
    Usually c z (fun n s => ¬ P n s) := by
  unfold Usually
  simp only [not_not]
  exact p.eventually (ge_mem_nhds hz)

open scoped Classical in
def dirty (E : V → V → Prop) (K d : ℕ) := univ.filter fun v => ¬clean K d E v

omit [LinearOrder V] in
@[simp] theorem mem_dirty {E : V → V → Prop} {K d : ℕ} {x : V} :
    x ∈ dirty E K d ↔ ¬clean K d E x := by classical simp [dirty]

theorem clean_law (hc : 0 ≤ c) (hz : 0 < z) (hd : 0 < δ) (r : ℕ) :
    ∀ᶠ K : ℕ in atTop, Usually c z (fun n s => ((dirty (U.net s) K r).card:ℝ) ≤ δ*n) := by
  classical
  filter_upwards [eventually_clean hc r (mul_pos hd hz)] with K hk
  unfold Usually
  filter_upwards [hk,KSApprox.eventually_valid c] with n hh hn
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn.1
  refine tail_from_error hn.1 (by positivity) ((div_le_one pn).mpr hn.2)
    hd _ (fun s => ∑ i, bad K r (KSRandom.net s) i)
    (fun _ => sum_nonneg (fun _ _ => (ind_bounds _).1)) ?_ ?_
  · intro s h
    rw [mul_comm]
    refine (le_of_not_ge h).trans ?_
    rw [show ((dirty (U.net s) K r).card:ℝ) = ∑ _ ∈ dirty (U.net s) K r, (1:ℝ) by simp]
    refine (sum_le_sum ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (ind_bounds _).1))
    intro i hi
    exact (ind_yes (show ¬clean K r (KSRandom.net s) i from
      fun g => mem_dirty.mp hi (clean_adj (adj_sub s) g))).symm.le
  rw [avg_sum]
  simpa using (sum_le_sum (s := univ) (fun i _ => hh i))

theorem root_law (hc : 0 ≤ c) (hz : 0 < z) (hd : 0 < δ) (r : ℕ) :
    Usually c z (fun n s =>
      |((active (root r) (U.net s)).card:ℝ) - n*rate c r| ≤ δ*n) := by
  unfold Usually
  filter_upwards [KSApprox.eventually_valid c,ulaw_root hc r _ (mul_pos hd hz)] with n hn h
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn.1
  exact tail_from_error hn.1 (by positivity) ((div_le_one pn).mpr hn.2)
    hd _ _ (fun _ => abs_nonneg _) (fun _ a => by rw [mul_comm]; exact le_of_not_ge a) h

def Stats (c δ : ℝ) (K u t : ℕ) (n : ℕ) (E : V → V → Prop) :=
  ((dirty E K (radius t)).card:ℝ) ≤ δ*n ∧
  (alpha c - δ)*n ≤ (active (root (2*u+1)) E).card ∧
  ((active (root (2*u+1+1)) E).card:ℝ) ≤ (beta c + δ)*n ∧
  (beta c - δ)*n ≤ (active (root (2*u+1+1)) E).card ∧
  (beta c - δ)*n ≤ (active (root (2*t+1+1)) E).card

theorem rate_choice (hc : 0 < c) (hd : 0 < δ) :
    ∀ᶠ u : ℕ in atTop,
      |rate c (2*u+1) - alpha c| ≤ δ ∧ |rate c (2*u+1+1) - beta c| ≤ δ := by
  have a := (tendsto_seq hc).comp (tendsto_add_atTop_nat 1)
  have g : Continuous (g c) := by unfold KSScalar.g; fun_prop
  have b := (g.tendsto (alpha c)).comp a
  filter_upwards [(Metric.tendsto_nhds.mp a) _ hd,(Metric.tendsto_nhds.mp b) _ hd] with u au bu
  rw [rate_seq,rate,rate_seq]
  exact ⟨by simpa only [Real.dist_eq,Function.comp_apply] using au.le,
    by simpa only [Real.dist_eq,Function.comp_apply,beta] using bu.le⟩

theorem stats_law (hc : 0 < c) (hz : 0 < z) (hd : 0 < δ) (R : ℕ) :
    ∃ u K : ℕ, Usually c z (fun n s => Stats c δ K u (u+R) n (U.net s)) := by
  obtain ⟨u,h,g⟩ := ((rate_choice hc (half_pos hd)).and
    ((tendsto_add_atTop_nat R).eventually (rate_choice hc (half_pos hd)))).exists
  have x : 0 < z/4 := by positivity
  obtain ⟨K,k⟩ := (clean_law hc.le x hd (radius (u+R))).exists
  have b (r) := root_law hc.le x (half_pos hd) r
  have f := Usually.and hc.le (Usually.and hc.le k (b (2*u+1)))
    (Usually.and hc.le (b (2*u+1+1)) (b (2*(u+R)+1+1)))
  rw [show z/4+z/4+(z/4+z/4)=z by ring] at f
  refine ⟨u,K,Usually.imp hc.le f ?_⟩
  rintro n hn s ⟨⟨a,m⟩,l,t⟩
  have left := mul_le_mul_of_nonneg_right (abs_le.mp h.1).1 hn.le
  have lo := mul_le_mul_of_nonneg_right (abs_le.mp h.2).1 hn.le
  have hi := mul_le_mul_of_nonneg_right (abs_le.mp h.2).2 hn.le
  have right := mul_le_mul_of_nonneg_right (abs_le.mp g.2).1 hn.le
  obtain ⟨m,_⟩ := abs_le.mp m
  obtain ⟨l,b⟩ := abs_le.mp l
  obtain ⟨t,_⟩ := abs_le.mp t
  exact ⟨a,by linarith,by linarith,by linarith,by linarith⟩
end
end URect
