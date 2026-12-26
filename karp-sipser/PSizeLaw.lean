module
public import PSizeMoment

@[expose] public section

namespace PSize
open KS KSWarning KSExposure KSRandom Finset KSLocal KSScalar KSApprox Topology Filter ULocal
noncomputable section
variable {V : Type} [Fintype V] [LinearOrder V] {K d : ℕ} {p c ε δ : ℝ}

theorem count_diff (t : ℕ) (s : Finset (V × V)) :
    (count (liftTest (extra (2*t+1))) s : ℝ) =
    count (liftTest (root (2*t+1+1))) s - (count (liftTest (root (2*t+1))) s : ℝ) := by
  rw [eq_sub_iff_add_eq,← Nat.cast_add]
  congr 1
  let E := U.net s
  have eq : active (extra (2*t+1)) E =
      active (root (2*t+1+1)) E \ active (root (2*t+1)) E := by
    ext v
    simp [extra]
  change (active (extra _) E).card + (active _ E).card = (active _ E).card
  rw [eq]
  exact card_sdiff_add_card_eq_card (fun i h => mem_active.mpr (odd_root t E i (mem_active.mp h)))

theorem ulaw_extra (hc : 0 ≤ c) (t : ℕ) :
    uLaw c (fun {_} => extra (2*t+1)) (rate c (2*t+1+1) - rate c (2*t+1)) := by
  intro ε he
  filter_upwards [valid hc,ulaw_root hc (2*t+1+1) _ (half_pos he),
    ulaw_root hc (2*t+1) _ (half_pos he)] with n hn a b
  refine le_trans ?_ ((add_le_add a b).trans (le_of_eq (by ring)))
  rw [← avg_add]
  apply avg_mono hn.2.1 hn.2.2.le
  intro s
  rw [count_diff,mul_sub,sub_sub_sub_comm]
  exact abs_sub _ _

theorem rate_gap (hc : 0 < c) (t : ℕ) : 0 ≤ rate c (2*t+1+1) - rate c (2*t+1) := by
  rw [rate,rate_seq]
  have h : seq c (t+1) ≤ alpha c :=
    ge_of_tendsto (tendsto_seq hc) ((eventually_ge_atTop (t+1)).mono fun _ h => seq_mono hc h)
  exact sub_nonneg.mpr (h.trans ((alpha_le_beta hc).trans ((g_anti hc).antitone h)))

def vol (c : ℝ) (t : ℕ) :=
  value false c (rate c (2*t+1)) * value true c (rate c (2*t+1+1) - rate c (2*t+1))

theorem ulaw_mixed (hc : 0 < c) (t : ℕ) :
    uLaw c (fun {_} => mixed (2*t+1)) (vol c t) := by
  intro ε he
  let d := 2*t+1
  let η := ε^2 / (5+2*c)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨K,hK,hK'⟩ := ((eventually_clean hc.le (d+1) hη).and
    (eventually_clean hc.le (d+1+1) hη)).exists
  have c1 := eventually_vary hc.le d hη (fun {_} => root d) (fun _ _ _ a => root_local a)
  have c2 := eventually_vary hc.le (d+1) hη (fun {_} => extra d) (fun _ _ _ a => extra_local a)
  have c3 := eventually_vary hc.le (d+1+1) hη (fun {_} => mixed d) (fun _ _ _ a => mixed_local a)
  have hx := (rate_pos c d).le
  have hy := rate_gap hc t
  have rx := value_range hc.le false hx
  have ry := value_range hc.le true hy
  have hv : 0 ≤ vol c t ∧ vol c t ≤ 1 :=
    ⟨mul_nonneg rx.1 ry.1,(mul_le_of_le_one_left ry.1 rx.2).trans ry.2⟩
  filter_upwards [valid hc.le,hK,hK',c1,c2,c3,ulaw_chance hc.le hx false (ulaw_root hc.le d) hη,
    ulaw_chance hc.le hy true (ulaw_extra hc.le t) hη] with n hn hk hg v1 v2 v3 lh rh
  obtain ⟨pos,hp,hq⟩ := hn
  have pred (i : Fin n) :
      avg (c/n) (fun s => |avg (c/n) (fun u => ind (mixed d (U.net (mix (star i) s u)) i)) -
        vol c t|) ≤ (η+η) + ((c*η+η)+(c*η+η)) := by
    refine (key_product hp hq.le ry K d i).trans ?_
    refine add_le_add (add_le_add (hk i) (hg i))
      (add_le_add (add_le_add ?_ lh) (add_le_add ?_ rh))
    · exact (mul_le_mul_of_nonneg_left (v1 i) hp).trans (le_of_eq (by field_simp))
    · exact (mul_le_mul_of_nonneg_left (v2 i) hp).trans (le_of_eq (by field_simp))
  have hm := local_moment hp hq.le (liftTest (V:=Fin n) (mixed d)) hv
    (δ := η) (by simpa only [Fintype.card_fin] using v3) pred
  rw [Fintype.card_fin] at hm
  refine le_of_sq_le_sq (hm.trans (le_of_eq ?_)) (by positivity)
  unfold η
  field_simp
  ring

def limit (c : ℝ) := beta c * value true c (beta c - alpha c)

theorem vol_limit (hc : 0 < c) : Tendsto (vol c) atTop (𝓝 (limit c)) := by
  have a := (tendsto_seq hc).comp (tendsto_add_atTop_nat 1)
  have b := ((g_cont c).tendsto (alpha c)).comp a
  have H := b.mul (((value_cts true c).tendsto _).comp (b.sub a))
  refine H.congr' (Eventually.of_forall fun t => ?_)
  rw [vol,rate_seq,rate,rate_seq]
  rfl

theorem limit_pos (he : Real.exp 1 < c) : 0 < limit c := by
  have hc := (Real.exp_pos _).trans he
  have ab : alpha c < beta c := by
    rcases (alpha_le_beta hc).eq_or_lt with eq|h
    · have st := stable hc he.ne'
      rw [← eq] at st
      have ca : c*alpha c < 1 := by nlinarith [sq_nonneg (c*alpha c-1)]
      have lo : 1 < c * beta c := by
        rw [beta,g,neg_mul,Real.exp_neg,← div_eq_mul_inv,one_lt_div (Real.exp_pos _)]
        exact (Real.exp_lt_exp.mpr ca).trans he
      rw [← eq] at lo
      exact False.elim (lt_asymm ca lo)
    exact h
  have pos := mul_pos hc (sub_pos.mpr ab)
  unfold limit
  apply mul_pos (beta_pos _)
  change 0 < 1 - (1+c*(beta c-alpha c))*g c (beta c-alpha c)
  rw [sub_pos,g,neg_mul,Real.exp_neg,← div_eq_mul_inv,div_lt_one (Real.exp_pos _),add_comm]
  exact Real.add_one_lt_exp pos.ne'

end
end PSize
