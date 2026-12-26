module
public import KSUlocal

@[expose] public section
namespace ULocal
open KS KSWarning KSExposure KSRandom Finset KSLocal KSScalar KSApprox Topology
noncomputable section
variable {V : Type} [Fintype V] [LinearOrder V] {K d : ℕ} {p c ε δ : ℝ}
local notation "Graph" => Finset (V × V)

theorem prediction (hp : 0 ≤ p) (hq : p ≤ 1)
    (q : Bool) (i : V) (a : ℝ) (K d : ℕ) :
    avg p (fun s => |avg p (fun t => ind (test q d (U.net (mix (star i) s t)) i)) - a|) ≤
      avg p (fun s => bad K (d+1) (net s) i) +
      p*avg p (fun s => |(count (liftTest (root d)) s : ℝ) -
        count (liftTest (root d)) (s \ star i)|) +
      avg p (fun s : Graph => |chance q p (count (liftTest (root d)) s) - a|) := by
  refine le_trans ?_ (add_le_add (add_le_add (key_error hp hq K d q i) le_rfl) le_rfl)
  rw [← avg_mul,← avg_add,← avg_add]
  apply avg_mono hp hq
  intro s
  rw [keys_card]
  let A := count (liftTest (root d)) (s \ star i)
  let B := count (liftTest (root d)) s
  refine (abs_sub_le _ (chance q p B) _).trans (add_le_add ?_ le_rfl)
  refine (abs_sub_le _ (chance q p A) _).trans (add_le_add le_rfl ?_)
  rw [abs_sub_comm]
  exact chance_lip q hp hq B A

open Filter
def uLaw (c : ℝ) (f : ∀ {V : Type}, (V → V → Prop) → V → Prop) (a : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    avg (c/n) (fun s : Finset (Fin n × Fin n) => |(count (liftTest f) s : ℝ) - n*a|) ≤ n*ε

theorem eventually_vary (hc : 0 ≤ c) (d : ℕ) (he : 0 < ε)
    (f : ∀ {V : Type}, (V → V → Prop) → V → Prop)
    (h : ∀ {V : Type} (E : V → V → Prop) i k, ¬near E d i k → (f E i ↔ f (drop E k) i)) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin n, avg (c/n) (fun s =>
      |(count (liftTest f) s : ℝ) - count (liftTest f) (s \ star i)|) ≤ n*ε := by
  obtain ⟨K,hK⟩ := (eventually_clean hc d (half_pos he)).exists
  filter_upwards [hK,eventually_valid c,(tendsto_rate (volume K d)).eventually
    (gt_mem_nhds (half_pos he))] with n hk hn hvol
  intro i
  have pos : (0:ℝ) < n := by exact_mod_cast hn.1
  have h' := change_avg (div_nonneg hc pos.le) ((div_le_one pos).mpr hn.2) hk
    (liftTest f) (lift_local f h) i
  rw [Fintype.card_fin] at h'
  change (volume K d : ℝ)/n < ε/2 at hvol
  exact h'.trans (by linarith [(div_lt_iff₀ pos).mp hvol])

theorem ulaw_chance {f : ∀ {V : Type}, (V → V → Prop) → V → Prop} {x : ℝ}
    (hc : 0 ≤ c) (hx : 0 ≤ x) (q : Bool) (hl : uLaw c @f x) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, avg (c/n) (fun s : Finset (Fin n × Fin n) =>
      |chance q (c/n) (count (liftTest f) s) - value q c x|) ≤ ε := by
  obtain ⟨r,hr,cont⟩ := Metric.continuousAt_iff.mp ((value_cts q c).continuousAt (x := x))
    (ε/2/2) (half_pos (half_pos he))
  filter_upwards [eventually_valid c, chance_approx hc (half_pos (half_pos he)) q,
    hl (ε/2*r) (mul_pos (half_pos he) hr)] with n hn hc' h
  have pos : (0:ℝ) < n := by exact_mod_cast hn.1
  have hp := div_nonneg hc pos.le
  have hq := (div_le_one pos).mpr hn.2
  have est (k : ℕ) (hk : k ≤ n) :
      |chance q (c/n) k - value q c x| ≤ ε/2 + |(k:ℝ) - n*x| *(1/(n*r)) := by
    by_cases small : dist ((k:ℝ)/n) x < r
    · have a := cont small
      rw [Real.dist_eq] at a
      refine (abs_sub_le _ (value q c (k/n)) _).trans ?_
      have nn : 0 ≤ |(k:ℝ) - n*x| *(1/((n:ℝ)*r)) := by positivity
      linarith [hc' k hk]
    rw [Real.dist_eq,div_sub' (by positivity),abs_div,abs_of_pos pos] at small
    have low := (le_div_iff₀ pos).mp (le_of_not_gt small)
    rw [mul_one_div]
    have l := (one_le_div (mul_pos pos hr)).mpr (by linarith : (n:ℝ)*r ≤ |(k:ℝ) - n*x|)
    exact (unit_abs (chance_range q hp hq k) (value_range hc q hx)).trans
      (l.trans (le_add_of_nonneg_left (half_pos he).le))
  refine (avg_mono hp hq (fun s => est (count (liftTest f) s) (by simpa using count_le (liftTest f) s))).trans ?_
  rw [avg_add,avg_const,avg_mul_right]
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (by positivity)))
  exact le_of_eq (by field_simp;ring)

theorem ulaw_step (hc : 0 ≤ c) (q : Bool) (d : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (ih : uLaw c (fun {_} => root d) x) :
    uLaw c (fun {_} => test q d) (value q c x) := by
  intro ε he
  let η := ε^2 / (4+c)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨K,hK⟩ := (eventually_clean hc (d+1) hη).exists
  have c1 := eventually_vary hc d hη (fun {_} => root d)
    (fun _ _ _ a => root_local a)
  have c2 := eventually_vary hc (d+1) hη (fun {_} => test q d)
    (fun _ _ _ a => test_local q a)
  filter_upwards [eventually_valid c,hK,c1,c2,ulaw_chance hc hx q ih hη] with n hn hk v1 v2 lh
  have pos : (0:ℝ) < n := by exact_mod_cast hn.1
  have hp := div_nonneg hc pos.le
  have hq := (div_le_one pos).mpr hn.2
  have pred (i : Fin n) :
      avg (c/n) (fun s => |avg (c/n) (fun t => ind (test q d (U.net (mix (star i) s t)) i)) -
        value q c x|) ≤ η+c*η+η := by
    refine (prediction hp hq q i _ K d).trans ?_
    refine add_le_add (add_le_add (hk i) ?_) lh
    exact (mul_le_mul_of_nonneg_left (v1 i) hp).trans (le_of_eq (by field_simp))
  have hm := local_moment hp hq (liftTest (V:=Fin n) (test q d)) (value_range hc q hx)
    (δ := η) (by simpa only [Fintype.card_fin] using v2) pred
  rw [Fintype.card_fin] at hm
  have eq : (n:ℝ)^2 * (η + (η+c*η+η)) ≤ (n*ε)^2 := by
    have nn : 0 ≤ (n:ℝ)^2 * η := by positivity
    have e : (n:ℝ)^2 * (4+c)*η = (n*ε)^2 := by
      unfold η
      field_simp
    linarith
  exact le_of_sq_le_sq (hm.trans eq) (by positivity)

theorem ulaw_root (hc : 0 ≤ c) (d : ℕ) :
    uLaw c (fun {_} => root d) (rate c d) := by
  induction d with
  | zero =>
    intro ε he
    apply Eventually.of_forall
    intro n
    have e (s : Finset (Fin n × Fin n)) : count (liftTest (root 0)) s = n := by
      rw [count,show active (liftTest (root 0)) (net s) = univ from
        eq_univ_of_forall fun _ => mem_active.mpr trivial,card_univ,Fintype.card_fin]
    simp_rw [e,rate,mul_one,sub_self,abs_zero]
    rw [avg_const]
    positivity
  | succ d ih =>
    exact ulaw_step hc false d (rate_pos c d).le ih

theorem ulaw_senders (hc : 0 ≤ c) (t : ℕ) :
    uLaw c (fun {_} E => KSWarning.full E t) (seq c (t+1)) := by
  have eq {W : Type} : (fun E : W → W → Prop => KSWarning.full E t) =
      root (2*t+1) := by
    funext E i
    exact propext (full_root E t i)
  intro ε he
  filter_upwards [ulaw_root hc (2*t+1) ε he] with n hn
  rw [rate_seq] at hn
  simpa only [eq] using hn

theorem ulaw_double (hc : 0 ≤ c) (t : ℕ) :
    uLaw c (fun {_} => test true (2*t+1))
      (1-(1+c*seq c (t+1))*g c (seq c (t+1))) := by
  have h := ulaw_step hc true (2*t+1) (rate_pos c _).le (ulaw_root hc (2*t+1))
  rw [rate_seq] at h
  exact h

theorem active_double {W : Type} [Fintype W] [DecidableEq W] (E : W → W → Prop) (t : ℕ) :
    active (test true (2*t+1)) (rev E) = doubleHits E (t+1) := by
  classical
  ext i
  rw [mem_active,doubleHits,mem_filter]
  simp only [mem_univ,true_and,test,↓reduceIte,msg_signal]
  rfl

theorem ucount_double (s : Graph) (t : ℕ) :
    count (liftTest (test true (2*t+1))) s = (doubleHits (U.net s) (t+1)).card := by
  rw [← active_double,U.rev_net]
  rfl

open KSAttachment

theorem double_tail (hc : 0 ≤ c) (t : ℕ) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, mass (c/n) (fun s : Finset (Fin n × Fin n) =>
      (doubleHits (U.net s) (t+1)).card / (n:ℝ) >
        1-(1+c*seq c (t+1))*g c (seq c (t+1))+ε) ≤ δ := by
  filter_upwards [eventually_valid c, ulaw_double hc t (ε*δ) (mul_pos he hd)] with n hn hl
  have pos : (0:ℝ) < n := by exact_mod_cast hn.1
  refine tail_from_error hn.1 (div_nonneg hc pos.le) ((div_le_one pos).mpr hn.2)
    he _ _ (fun _ => abs_nonneg _) ?_ hl
  intro s h
  rw [ucount_double]
  exact le_trans (by linarith [(lt_div_iff₀ pos).mp h]) (le_abs_self _)

theorem ugood_lost (s : Graph) (K t : ℕ) :
    (count (liftTest (fun E => full E t)) s : ℝ) - (good (U.net s) K t).card ≤
      ∑ i, bad K (2*t+1) (net s) i := by
  classical
  have eq : ((good (U.net s) K t).card : ℝ) =
      ∑ i, ind (full (U.net s) t i ∧ clean K (2*t+1) (U.net s) i) := by
    let f : (V → V → Prop) → V → Prop := fun E i => full E t i ∧ clean K (2*t+1) E i
    have g : good (U.net s) K t = active (liftTest f) (net s) := by
      ext i
      rw [mem_good,mem_active]
      rfl
    rw [g]
    exact count_sum (liftTest f) s
  rw [count_sum,eq,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  change ind (full (U.net s) t i) - _ ≤ _
  by_cases h : clean K (2*t+1) (net s) i
  · simp [bad,ind,h,clean_adj (adj_sub s) h]
  exact (sub_le_self _ (ind_bounds _).1).trans ((ind_bounds _).2.trans (by rw [bad,ind_yes h]))

theorem good_tail (hc : 0 ≤ c) (t : ℕ) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop, mass (c/n) (fun s : Finset (Fin n × Fin n) =>
      (good (U.net s) K t).card / (n:ℝ) < seq c (t+1) - ε) ≤ δ := by
  have small := half_pos (mul_pos he hd)
  filter_upwards [eventually_clean hc (2*t+1) small] with K hK
  filter_upwards [eventually_valid c, ulaw_senders hc t _ small,hK] with n hn hl hk
  have pos : (0:ℝ) < n := by exact_mod_cast hn.1
  have hp := div_nonneg hc pos.le
  have hq := (div_le_one pos).mpr hn.2
  let err := fun s : Finset (Fin n × Fin n) =>
    |(count (liftTest (fun E => full E t)) s : ℝ) - n*seq c (t+1)| + ∑ i, bad K (2*t+1) (net s) i
  refine tail_from_error hn.1 hp hq he _ err ?_ ?_ ?_
  · intro s
    exact add_nonneg (abs_nonneg _) (sum_nonneg (fun _ _ => (ind_bounds _).1))
  · intro s h
    unfold err
    linarith [ugood_lost s K t,(div_lt_iff₀ pos).mp h,
      neg_le_abs ((count (liftTest (fun E => full E t)) s : ℝ) - n*seq c (t+1))]
  · unfold err
    rw [avg_add,avg_sum]
    refine (add_le_add hl (sum_le_sum (fun i _ => hk i))).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    exact le_of_eq (by ring)

#print axioms good_tail
#print axioms double_tail
end
end ULocal
