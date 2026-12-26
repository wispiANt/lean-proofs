module
public import KSUMoment
public import KSUPins
public import KSUPick
@[expose] public section
namespace Pin
open Finset KS KSRandom KSLocal KSApprox KSAttachment KSScalar Filter Topology
noncomputable section
variable {n K : ℕ} {p c q ε η : ℝ}

def Predict (X Z : Stat n) :=
  ∀ (F H : Net (Fin n)) i t, Test F H i t → (i ∈ Z F ↔ miss i t (X H))

def vacancy (hp : 0 ≤ p) (hq : p ≤ 1) {X Z : Stat n} (a : smooth X) (b : smooth Z)
    (h : Predict X Z) (r : ℝ) (hr : |r| = 1) : Model n p where
  X := X
  Y := Z
  g k := (1-p)^k
  b i E := ind (i ∈ Z E)
  sx := a
  sy := b
  bound := zero_range hp hq
  lip := zero_lip hp hq
  bb i E := ind_bounds _
  dir := r
  unit := hr
  total E := sum_ind _
  pred A B i s := by
    let H := cut A B i s
    have e := avg_zero p ((X H).map (key i))
    rw [card_map] at e
    rw [← e,← avg_sub,← avg_mul]
    refine le_trans (avg_mono hp hq ?_) (bad_bound hp hq A B i H)
    intro t
    by_cases g : ok A B i t H
    · rw [h _ _ _ _ (test g),miss,sub_self,mul_zero]; exact (ind_bounds _).1
    rw [ind_yes g]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,hr,one_mul]
    generalize Disjoint ((X H).map (key i)) t = P
    generalize (i ∈ Z _) = Q
    rw [abs_le]
    constructor <;> linarith [(ind_bounds P).1,(ind_bounds P).2,(ind_bounds Q).1,(ind_bounds Q).2]

def two (n : ℕ) (hp : 0 ≤ p) (hq : p ≤ 1) : Model n p where
  X := D
  Y := touched
  g k := 1 - (1-p)^k - k*p*(1-p)^(k-1)
  b i E := ind (i ∈ touched E)
  sx := sx
  sy := st
  bound := two_range hp hq
  lip := two_lip hp hq
  bb i E := ind_bounds _
  dir := 1
  unit := abs_one
  total E := sum_ind _
  pred A B i s := by
    let H := cut A B i s
    have e := avg_two p ((D H).map (key i))
    rw [card_map] at e
    rw [one_mul,← e,← avg_sub]
    refine le_trans (avg_mono hp hq ?_) (bad_bound hp hq A B i H)
    intro t
    generalize hy : (i ∈ touched _) = Q
    generalize hz : (2 ≤ _) = P
    by_cases g : ok A B i t H
    · have a : P → Q := by rw [← hy,← hz]; exact (test g).touch
      by_cases b : P
      · rw [ind_yes b,ind_yes (a b),sub_self]; exact (ind_bounds _).1
      rw [ind_no b]
      linarith [(ind_bounds Q).1,(ind_bounds (¬ ok A B i t H)).1]
    rw [ind_yes g]
    linarith [(ind_bounds Q).1,(ind_bounds P).2]

def Nice (p η : ℝ) (A B : Finset (Fin n)) : Prop :=
  ∀ M : Model n p, avg p (fun s => (M.pos (graph A B s))^2) ≤ η*n^2

private def costRate (c q K t : ℝ) :=
  4*K*t + (4*K+1)*c*t + c^2*((30*t+30/K)/q) + (6+12*c)*(30*t+30/K)

private theorem rate_bound {a b : ℝ} (hc : 0 ≤ c) (hn : 0 < (n:ℝ)) (hk : 0 < (K:ℝ))
    (hq : 0 < q) (ha : a ≤ 2*K) (hb : b ≤ 2*K) :
    Model.budget (c/n) q (30*n+30*(n:ℝ)^2/K) a b n ≤ costRate c q K (1/n) * n^2 := by
  have e : Model.budget (c/n) q (30*n+30*(n:ℝ)^2/K) (2*K) (2*K) n =
      costRate c q K (1/n) * n^2 := by
    unfold Model.budget costRate
    field_simp
    ring
  rw [← e]
  unfold Model.budget
  gcongr

theorem choose (hc : 0 < c) (he : 0 < η) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∃ A B : Finset (Fin n),
      A.card ≤ 2*K ∧ B.card ≤ 2*K ∧ Nice (c/n) η A B := by
  let q := (Real.exp (-c)/2)^2
  have hq : 0 < q := by unfold q; positivity
  have h : Tendsto (fun K : ℕ => costRate c q K 0) atTop (𝓝 0) := by
    have t := tendsto_rate 30
    simpa [costRate] using ((t.div_const q).const_mul (c^2)).add (t.const_mul (6+12*c))
  obtain ⟨K,hk,low⟩ := ((eventually_gt_atTop (0:ℕ)).and (h.eventually (gt_mem_nhds he))).exists
  have cont : Continuous (costRate c q K) := by unfold costRate; fun_prop
  refine ⟨K,?_⟩
  filter_upwards [valid hc.le,vacancy_lower hc.le,((cont.tendsto 0).comp
    (tendsto_rate 1)).eventually (gt_mem_nhds low)] with n hv hpow hη
  have pn := hv.1
  obtain ⟨A,B,a,b,m⟩ := select (Nat.cast_pos.mp pn) hk hv.2.1 hv.2.2.le
  have pw : q ≤ (1-c/n)^(2*n) := by
    rw [mul_comm 2,pow_mul]
    unfold q
    gcongr
  refine ⟨A,B,a,b,fun M => (M.moment hv.2.1 hv.2.2.le hq pw A B m).trans ?_⟩
  exact (rate_bound hc.le pn (Nat.cast_pos.mpr hk) hq (by exact_mod_cast a)
    (by exact_mod_cast b)).trans (mul_le_mul_of_nonneg_right hη.le (sq_nonneg _))

variable {A B : Finset (Fin n)}

theorem Nice.tail (nice : Nice p η A B) (hp : 0 ≤ p) (hq : p ≤ 1)
    (hn : 0 < (n:ℝ)) (he : 0 < ε) (M : Model n p) :
    mass p (fun s => ε*n < M.res (graph A B s)) ≤ η/ε^2 := by
  have k : mass p (fun s => ε*n < M.res (graph A B s)) * (ε*n)^2 ≤ η*n^2 := by
    rw [← avg_ind,← avg_mul_right]
    refine le_trans (avg_mono hp hq ?_) (nice M)
    intro s
    by_cases h : ε*n < M.res (graph A B s)
    · rw [ind_yes h,one_mul]
      exact pow_le_pow_left₀ (by positivity) (h.le.trans (le_max_left _ _)) _
    rw [ind_no h,zero_mul]; positivity
  rw [mul_pow,← mul_assoc] at k
  exact (le_div_iff₀ (by positivity)).mpr (le_of_mul_le_mul_right k (by positivity))

theorem Nice.vac (nice : Nice p η A B) (hp : 0 ≤ p) (hq : p ≤ 1)
    (hn : 0 < (n:ℝ)) (he : 0 < ε) {X Z : Stat n} (a : smooth X) (b : smooth Z)
    (h : Predict X Z) :
    mass p (fun s => ε < |((Z (graph A B s)).card:ℝ)/n - (1-p)^(X (graph A B s)).card|) ≤
      2*(η/ε^2) := by
  have u := nice.tail hp hq hn he (vacancy hp hq a b h 1 abs_one)
  have v := nice.tail hp hq hn he (vacancy hp hq a b h (-1) (by simp))
  rw [two_mul]
  have union (P Q : Board n → Prop) : mass p (fun s => P s ∨ Q s) ≤ mass p P + mass p Q := by
    simpa using cover hp hq (A := fun s => P s ∨ Q s) (B := P)
      ({()} : Finset Unit) (fun _ => Q) (fun s h => h.imp_right fun g => ⟨(),by simp,g⟩)
  refine (mass_mono hp hq ?_).trans ((union _ _).trans (add_le_add u v))
  intro s bad
  simp only [Model.res,vacancy]
  rw [lt_abs] at bad
  rcases bad with bad|bad
  · right
    linarith [(lt_div_iff₀ hn).mp (lt_sub_iff_add_lt.mp bad)]
  · left
    have z := (div_lt_iff₀ hn).mp (sub_lt_iff_lt_add.mp (neg_lt_neg_iff.mp
      (by simpa using bad : -(-ε) < -(_ - _))))
    linarith

def Fit (p ε : ℝ) (E : Net (Fin n)) :=
  |((free (rev E)).card:ℝ)/n - (1-p)^(D E).card| ≤ ε ∧
  |((free E).card:ℝ)/n - (1-p)^(Y E).card| ≤ ε ∧
  |((joint E).card:ℝ)/n - (1-p)^(either E).card| ≤ ε ∧
  |((both E).card:ℝ)/n - (1-p)^(wide E).card| ≤ ε ∧
  1 - (1-p)^(D E).card - (D E).card*p*(1-p)^((D E).card-1) ≤
    (touched E).card/(n:ℝ)+ε

theorem Nice.fit (nice : Nice (c/n) η A B) (hp : 0 ≤ c/n) (hq : c/n ≤ 1)
    (hn : 0 < (n:ℝ)) (he : 0 < ε) :
    mass (c/n) (fun s => ¬ Fit (c/n) ε (graph A B s)) ≤ 9*(η/ε^2) := by
  have x := nice.vac hp hq hn he sx sg (fun _ _ _ _ h => h.g)
  have y := nice.vac hp hq hn he sy sf (fun _ _ _ _ h => h.f)
  have u := nice.vac hp hq hn he su sj (fun _ _ _ _ h => h.u)
  have w := nice.vac hp hq hn he sw sb (fun _ _ _ _ h => h.b)
  have t := nice.tail hp hq hn he (two n hp hq)
  have f {P Q : Board n → Prop} {a b : ℝ} (l : mass (c/n) P ≤ a) (r : mass (c/n) Q ≤ b) :=
    (U.union hp hq P Q).trans (add_le_add l r)
  refine (mass_mono hp hq ?_).trans ((f x (f y (f u (f w t)))).trans (by linarith))
  intro s
  apply Not.imp_symm
  simp only [not_or,not_lt,Fit,Model.res,two,one_mul]
  rintro ⟨a,b,d,e,h⟩
  refine ⟨a,b,d,e,?_⟩
  rw [← sub_le_iff_le_add, le_div_iff₀ hn]
  linarith
end
end Pin
