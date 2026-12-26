module

public import KSLocalTest

@[expose] public section
namespace KSLocal
noncomputable section
open KS KSWarning KSExposure Finset KSRandom KSScalar KSApprox Topology
variable {V : Type} [Fintype V] [DecidableEq V] {K d : ℕ} {p c ε δ : ℝ}
local notation "Graph" => Finset (V × V)
local notation "N" => (Fintype.card V : ℝ)

def count (f : (V → V → Prop) → V → Prop) (s : Graph) :=
  (active f (net s)).card

omit [DecidableEq V] in
theorem count_sum (f : (V → V → Prop) → V → Prop) (s : Graph) :
    (count f s : ℝ) = ∑ i, ind (f (net s) i) := by
  classical simp [count,active,ind]

omit [DecidableEq V] in
theorem count_le (f : (V → V → Prop) → V → Prop) (s : Graph) :
    count f s ≤ Fintype.card V := card_le_univ _

theorem change (f : (V → V → Prop) → V → Prop)
    (h : ∀ E i k, ¬near E d i k → (f E i ↔ f (drop E k) i))
    (K : ℕ) (s : Graph) (i : V) :
    |(count f s : ℝ) - count f (s \ star i)| ≤
      (∑ j, bad K d (net s) j) + volume K d := by
  rw [count_sum,count_sum,← sum_sub_distrib,drop_star]
  let Z := ball (cap (net s) (K+d)) d i
  have z : (∑ j, ind (j ∈ Z)) ≤ (volume K d : ℝ) := by
    have eq : (∑ j, ind (j ∈ Z)) = (Z.card : ℝ) := by
      classical
      let A : (V → V → Prop) → V → Prop := fun _ j => j ∈ Z
      have ez : active A (net s) = Z := by ext; simp [A]
      have eq := count_sum A s
      rw [count,ez] at eq
      exact eq.symm
    rw [eq]
    exact Nat.cast_le.mpr (cap_card _ _ _ _)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (add_le_add le_rfl z))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have nn := (ind_bounds (j ∈ Z)).1
  have nn' := (ind_bounds (¬ clean K d (net s) j)).1
  have le : |ind (f (net s) j) - ind (f (drop (net s) i) j)| ≤ 1 := by
    rw [abs_le]
    have a := ind_bounds (f (net s) j)
    have b := ind_bounds (f (drop (net s) i) j)
    constructor <;> linarith
  unfold bad
  by_cases good : clean K d (net s) j
  · by_cases near' : near (net s) d j i
    · have hZ : j ∈ Z := mem_ball.mpr (near_symm (near_cap (clean_bounded good) near'))
      rw [ind_yes hZ]
      exact le.trans (le_add_of_nonneg_left nn')
    rw [h _ _ _ near',sub_self,abs_zero]
    exact add_nonneg nn' nn
  rw [ind_yes good]
  exact le.trans (le_add_of_nonneg_right nn)

theorem change_avg (hp : 0 ≤ p) (hq : p ≤ 1)
    (hbad : ∀ j : V, avg p (fun s => bad K d (net s) j) ≤ δ)
    (f : (V → V → Prop) → V → Prop)
    (h : ∀ E i k, ¬near E d i k → (f E i ↔ f (drop E k) i))
    (i : V) :
    avg p (fun s => |(count f s : ℝ) - count f (s \ star i)|) ≤
      N * δ + volume K d := by
  refine (avg_mono hp hq (fun s => change f h K s i)).trans ?_
  rw [avg_add,avg_const,avg_sum]
  refine add_le_add ?_ le_rfl
  refine (sum_le_sum (fun j _ => hbad j)).trans ?_
  simp

def value (q : Bool) (c x : ℝ) :=
  if q then 1-(1+c*x)*g c x else g c x

theorem value_cts (q : Bool) (c : ℝ) : Continuous (value q c) := by
  cases q <;> unfold value <;> simp only [↓reduceIte,Bool.false_eq_true] <;> fun_prop

theorem chance_range (q : Bool) (hp : 0 ≤ p) (hq : p ≤ 1) (k : ℕ) :
    0 ≤ chance q p k ∧ chance q p k ≤ 1 := by
  cases q
  · exact zero_range hp hq _
  · exact two_range hp hq _

theorem chance_lip (q : Bool) (hp : 0 ≤ p) (hq : p ≤ 1) (k l : ℕ) :
    |chance q p k - chance q p l| ≤ p * |(k:ℝ)-l| := by
  cases q
  · exact zero_lip hp hq _ _
  · exact two_lip hp hq _ _

theorem unit_abs {x y : ℝ} (a : 0 ≤ x ∧ x ≤ 1) (b : 0 ≤ y ∧ y ≤ 1) : |x-y| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith

theorem local_product (hp : 0 ≤ p) (hq : p ≤ 1) (i : V)
    (b : Graph → ℝ) (f : Graph → ℝ) (a : ℝ)
    (hb : ∀ s, 0 ≤ b s ∧ b s ≤ 1) (hf : ∀ s, 0 ≤ f s ∧ f s ≤ N)
    (ha : 0 ≤ a ∧ a ≤ 1) :
    avg p (fun s => (b s - a) * (f s - N*a)) ≤
      avg p (fun s => |f s - f (s \ star i)|) +
      N * avg p (fun s => |avg p (fun t => b (mix (star i) s t)) - a|) := by
  have err :
      avg p (fun s => (b s-a)*(f (s \ star i)-N*a)) ≤
        N * avg p (fun s => |avg p (fun t => b (mix (star i) s t)) - a|) := by
    rw [← resample p (star i),← avg_mul]
    apply avg_mono hp hq
    intro s
    have eq (t : Graph) : mix (star i) s t \ star i = s \ star i := by
      ext x
      by_cases hx : x ∈ star i <;> simp only [mem_sdiff,mem_mix,hx] <;> simp
    simp_rw [eq]
    rw [avg_mul_right,avg_sub,avg_const,mul_comm N (abs _)]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have pn := Nat.cast_nonneg (α := ℝ) (Fintype.card V)
    rw [abs_le]
    constructor <;> linarith [hf (s \ star i),mul_nonneg pn ha.1,
      mul_le_mul_of_nonneg_left ha.2 pn]
  refine le_trans ?_ (add_le_add le_rfl err)
  rw [← avg_add]
  apply avg_mono hp hq
  intro s
  have h := mul_le_mul_of_nonneg_right (unit_abs (hb s) ha) (abs_nonneg (f s - f (s \ star i)))
  rw [← abs_mul,one_mul] at h
  linarith [(le_abs_self _).trans h]

theorem local_moment (hp : 0 ≤ p) (hq : p ≤ 1)
    (f : (V → V → Prop) → V → Prop) {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 1)
    (vary : ∀ i : V, avg p (fun s =>
      |(count f s : ℝ) - count f (s \ star i)|) ≤ N * δ)
    (pred : ∀ i : V, avg p (fun s =>
      |avg p (fun t => ind (f (net (mix (star i) s t)) i)) - a|) ≤ ε) :
    (avg p (fun s => |(count f s : ℝ) - N*a|))^2 ≤ N^2 * (δ+ε) := by
  have eq (s : Graph) : |(count f s : ℝ) - N*a|^2 =
      ∑ i, (ind (f (net s) i) - a)*((count f s : ℝ) - N*a) := by
    rw [sq_abs,← sum_mul,sum_sub_distrib,← count_sum,sum_const,card_univ,nsmul_eq_mul,sq]
  refine (avg_sq hp hq _).trans ?_
  simp_rw [eq]
  rw [avg_sum]
  have b (i : V) := local_product hp hq i (fun s => ind (f (net s) i))
    (fun s => (count f s : ℝ)) a (fun _ => ind_bounds _)
    (fun s => ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (count_le _ _)⟩) ha
  refine (sum_le_sum (fun i _ => (b i).trans (add_le_add (vary i)
    (mul_le_mul_of_nonneg_left (pred i) (Nat.cast_nonneg _))))).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

def oriented (f : (V → V → Prop) → V → Prop) (b : Bool) (E : V → V → Prop) :=
  f (orient b E)

theorem inputs_card (b : Bool) (d : ℕ) (s : Graph) (i : V) :
    (inputs b d s i).card = count (oriented (root d) (!b)) (s \ star i) := by
  rw [inputs,card_image_of_injective _ (port_inj b i),count,drop_star]
  rfl

theorem local_prediction (hp : 0 ≤ p) (hq : p ≤ 1)
    (q b : Bool) (i : V) (a : ℝ) (K d : ℕ) :
    avg p (fun s => |avg p (fun t => flags q b d (mix (star i) s t) i) - a|) ≤
      avg p (fun s => bad K (d+1) (net s) i) +
      p*avg p (fun s => |(count (oriented (root d) (!b)) s : ℝ) -
        count (oriented (root d) (!b)) (s \ star i)|) +
      avg p (fun s : Graph => |chance q p (count (oriented (root d) (!b)) s) - a|) := by
  refine le_trans ?_ (add_le_add (add_le_add (prediction_error hp hq K d q b i) le_rfl) le_rfl)
  rw [← avg_mul,← avg_add,← avg_add]
  apply avg_mono hp hq
  intro s
  rw [inputs_card]
  let A := count (oriented (root d) (!b)) (s \ star i)
  let B := count (oriented (root d) (!b)) s
  refine (abs_sub_le _ (chance q p B) _).trans (add_le_add ?_ le_rfl)
  refine (abs_sub_le _ (chance q p A) _).trans (add_le_add le_rfl ?_)
  rw [abs_sub_comm]
  exact chance_lip q hp hq B A

open Filter
def Law (c : ℝ) (f : ∀ {V : Type}, (V → V → Prop) → V → Prop) (a : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    avg (c/n) (fun s : Finset (Fin n × Fin n) => |(count f s : ℝ) - n*a|) ≤ n*ε

theorem eventually_change (hc : 0 ≤ c) (d : ℕ) (he : 0 < ε)
    (f : ∀ {V : Type}, (V → V → Prop) → V → Prop)
    (h : ∀ {V : Type} (E : V → V → Prop) i k, ¬near E d i k → (f E i ↔ f (drop E k) i)) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin n, avg (c/n) (fun s =>
      |(count f s : ℝ) - count f (s \ star i)|) ≤ n*ε := by
  obtain ⟨K,hK⟩ := (eventually_clean hc d (half_pos he)).exists
  filter_upwards [hK,eventually_valid c,(tendsto_rate (volume K d)).eventually
    (gt_mem_nhds (half_pos he))] with n hk hn hvol
  intro i
  have pos : (0:ℝ) < n := by exact_mod_cast hn.1
  have h' := change_avg (div_nonneg hc pos.le) ((div_le_one pos).mpr hn.2) hk f h i
  rw [Fintype.card_fin] at h'
  change (volume K d : ℝ)/n < ε/2 at hvol
  exact h'.trans (by linarith [(div_lt_iff₀ pos).mp hvol])

theorem value_range (hc : 0 ≤ c) (q : Bool) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ value q c x ∧ value q c x ≤ 1 := by
  have h0 := mul_nonneg hc hx
  have hg : (1+c*x)*g c x ≤ 1 := by
    rw [g,neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul,add_comm]
    exact Real.add_one_le_exp _
  cases q
  · exact ⟨(g_pos c x).le,Real.exp_le_one_iff.mpr (by rw [neg_mul];linarith)⟩
  · exact ⟨sub_nonneg.mpr hg,sub_le_self _ (mul_nonneg (by linarith) (g_pos _ _).le)⟩

theorem chance_approx (hc : 0 ≤ c) (he : 0 < ε) (q : Bool) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k ≤ n →
      |chance q (c/n) k - value q c (k/n)| ≤ ε := by
  cases q
  · exact zero_approx hc he
  · exact two_approx hc he

theorem law_chance {f : ∀ {V : Type}, (V → V → Prop) → V → Prop} {x : ℝ}
    (hc : 0 ≤ c) (hx : 0 ≤ x) (q : Bool) (hl : Law c @f x) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, avg (c/n) (fun s : Finset (Fin n × Fin n) =>
      |chance q (c/n) (count f s) - value q c x|) ≤ ε := by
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
  refine (avg_mono hp hq (fun s => est (count f s) (by simpa using count_le f s))).trans ?_
  rw [avg_add,avg_const,avg_mul_right]
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (by positivity)))
  exact le_of_eq (by field_simp;ring)

theorem law_step (hc : 0 ≤ c) (q b : Bool) (d : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (ih : Law c (fun {_} => oriented (root d) (!b)) x) :
    Law c (fun {_} => oriented (test q d) b) (value q c x) := by
  intro ε he
  let η := ε^2 / (4+c)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨K,hK⟩ := (eventually_clean hc (d+1) hη).exists
  have c1 := eventually_change hc d hη (fun {_} => oriented (root d) (!b))
    (fun _ _ _ a => orient_local (f := root d) (fun _ _ _ h => root_local h) (!b) a)
  have c2 := eventually_change hc (d+1) hη (fun {_} => oriented (test q d) b)
    (fun _ _ _ a => orient_local (f := test q d) (fun _ _ _ h => test_local _ h) b a)
  filter_upwards [eventually_valid c,hK,c1,c2,law_chance hc hx q ih hη] with n hn hk v1 v2 lh
  have pos : (0:ℝ) < n := by exact_mod_cast hn.1
  have hp := div_nonneg hc pos.le
  have hq := (div_le_one pos).mpr hn.2
  have pred (i : Fin n) :
      avg (c/n) (fun s => |avg (c/n) (fun t => flags q b d (mix (star i) s t) i) -
        value q c x|) ≤ η+c*η+η := by
    refine (local_prediction hp hq q b i _ K d).trans ?_
    refine add_le_add (add_le_add (hk i) ?_) lh
    exact (mul_le_mul_of_nonneg_left (v1 i) hp).trans (le_of_eq (by field_simp))
  have hm := local_moment hp hq (oriented (V:=Fin n) (test q d) b) (value_range hc q hx)
    (δ := η) (by simpa only [Fintype.card_fin] using v2) pred
  rw [Fintype.card_fin] at hm
  have eq : (n:ℝ)^2 * (η + (η+c*η+η)) ≤ (n*ε)^2 := by
    have nn : 0 ≤ (n:ℝ)^2 * η := by positivity
    have e : (n:ℝ)^2 * (4+c)*η = (n*ε)^2 := by
      unfold η
      field_simp
    linarith
  exact le_of_sq_le_sq (hm.trans eq) (by positivity)

def rate (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | t+1 => g c (rate c t)

theorem rate_pos (c : ℝ) (d : ℕ) : 0 < rate c d := by
  cases d with
  | zero => exact one_pos
  | succ d => exact g_pos _ _

theorem law_root (hc : 0 ≤ c) (b : Bool) (d : ℕ) :
    Law c (fun {_} => oriented (root d) b) (rate c d) := by
  induction d generalizing b with
  | zero =>
    intro ε he
    apply Eventually.of_forall
    intro n
    have e (s : Finset (Fin n × Fin n)) : count (oriented (root 0) b) s = n := by
      rw [count,show active (oriented (root 0) b) (net s) = univ from
        eq_univ_of_forall fun _ => mem_active.mpr trivial,card_univ,Fintype.card_fin]
    simp_rw [e,rate,mul_one,sub_self,abs_zero]
    rw [avg_const]
    positivity
  | succ d ih =>
    exact law_step hc false b d (rate_pos c d).le (ih (!b))

theorem rate_seq (c : ℝ) (t : ℕ) : rate c (2*t+1) = seq c (t+1) := by
  induction t with
  | zero => simp [rate,KSScalar.seq,g]
  | succ t ih =>
    rw [Nat.mul_succ,rate,rate,ih]
    rfl

theorem law_senders (hc : 0 ≤ c) (t : ℕ) :
    Law c (fun {_} E => KSWarning.full E t) (seq c (t+1)) := by
  have eq {W : Type} : (fun E : W → W → Prop => KSWarning.full E t) =
      oriented (root (2*t+1)) false := by
    funext E i
    exact propext (full_root E t i)
  intro ε he
  filter_upwards [law_root hc false (2*t+1) ε he] with n hn
  rw [rate_seq] at hn
  simpa only [eq] using hn

theorem law_double (hc : 0 ≤ c) (t : ℕ) :
    Law c (fun {_} => oriented (test true (2*t+1)) true)
      (1-(1+c*seq c (t+1))*g c (seq c (t+1))) := by
  have h := law_step hc true true (2*t+1) (rate_pos c _).le (law_root hc false (2*t+1))
  rw [rate_seq] at h
  exact h

theorem count_double (s : Graph) (t : ℕ) :
    count (oriented (test true (2*t+1)) true) s = (doubleHits (net s) (t+1)).card := by
  classical
  unfold count
  generalize net s = E
  congr 1
  ext i
  rw [mem_active,doubleHits,mem_filter]
  simp only [mem_univ,true_and,oriented,test,↓reduceIte,msg_signal]
  rfl

open KSAttachment

theorem tail_from_error {n : ℕ} (hn : 0 < n) (hp : 0 ≤ p) (hq : p ≤ 1)
    (he : 0 < ε) (P : Finset (Fin n × Fin n) → Prop)
    (f : Finset (Fin n × Fin n) → ℝ)
    (nn : ∀ s, 0 ≤ f s)
    (on : ∀ s, P s → (n:ℝ)*ε ≤ f s)
    (lim : avg p f ≤ n*(ε*δ)) : mass p P ≤ δ := by
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  rw [← avg_ind,← mul_le_mul_iff_right₀ (mul_pos pos he),← avg_mul]
  refine le_trans ?_ (lim.trans (le_of_eq (by ring)))
  apply avg_mono hp hq
  intro s
  by_cases h : P s
  · rw [ind_yes h,mul_one]
    exact on s h
  rw [ind_no h,mul_zero]
  exact nn _

theorem double_tail (hc : 0 ≤ c) (t : ℕ) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, mass (c/n) (fun s : Finset (Fin n × Fin n) =>
      (doubleHits (net s) (t+1)).card / (n:ℝ) >
        1-(1+c*seq c (t+1))*g c (seq c (t+1))+ε) ≤ δ := by
  filter_upwards [eventually_valid c, law_double hc t (ε*δ) (mul_pos he hd)] with n hn hl
  have pos : (0:ℝ) < n := by exact_mod_cast hn.1
  refine tail_from_error hn.1 (div_nonneg hc pos.le) ((div_le_one pos).mpr hn.2)
    he _ _ (fun _ => abs_nonneg _) ?_ hl
  intro s h
  rw [count_double]
  exact le_trans (by linarith [(lt_div_iff₀ pos).mp h]) (le_abs_self _)

omit [DecidableEq V] in
theorem good_lost (s : Graph) (K t : ℕ) :
    (count (fun E => full E t) s : ℝ) - (good (net s) K t).card ≤
      ∑ i, bad K (2*t+1) (net s) i := by
  classical
  have eq : ((good (net s) K t).card : ℝ) =
      ∑ i, ind (full (net s) t i ∧ clean K (2*t+1) (net s) i) := by
    let f : (V → V → Prop) → V → Prop := fun E i => full E t i ∧ clean K (2*t+1) E i
    have g : good (net s) K t = active f (net s) := by ext; simp [f]
    rw [g]
    exact count_sum f s
  rw [count_sum,eq,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : clean K (2*t+1) (net s) i
  · simp [bad,ind,h]
  simp [bad,ind,h]
  split <;> simp

theorem good_tail (hc : 0 ≤ c) (t : ℕ) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop, mass (c/n) (fun s : Finset (Fin n × Fin n) =>
      (good (net s) K t).card / (n:ℝ) < seq c (t+1) - ε) ≤ δ := by
  have small := half_pos (mul_pos he hd)
  filter_upwards [eventually_clean hc (2*t+1) small] with K hK
  filter_upwards [eventually_valid c, law_senders hc t _ small,hK] with n hn hl hk
  have pos : (0:ℝ) < n := by exact_mod_cast hn.1
  have hp := div_nonneg hc pos.le
  have hq := (div_le_one pos).mpr hn.2
  let err := fun s : Finset (Fin n × Fin n) =>
    |(count (fun E => full E t) s : ℝ) - n*seq c (t+1)| + ∑ i, bad K (2*t+1) (net s) i
  refine tail_from_error hn.1 hp hq he _ err ?_ ?_ ?_
  · intro s
    exact add_nonneg (abs_nonneg _) (sum_nonneg (fun _ _ => (ind_bounds _).1))
  · intro s h
    unfold err
    linarith [good_lost s K t,(div_lt_iff₀ pos).mp h,
      neg_le_abs ((count (fun E => full E t) s : ℝ) - n*seq c (t+1))]
  · unfold err
    rw [avg_add,avg_sum]
    refine (add_le_add hl (sum_le_sum (fun i _ => hk i))).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    exact le_of_eq (by ring)

#print axioms law_root
#print axioms good_tail
#print axioms double_tail
end
end KSLocal
