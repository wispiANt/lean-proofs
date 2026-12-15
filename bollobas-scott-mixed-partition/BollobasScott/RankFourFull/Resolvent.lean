module

public import BollobasScott.RankFourFull.Law

@[expose] public section

namespace BollobasScott.RankFour.Full
noncomputable section
open Finset FiniteSchedule
set_option maxHeartbeats 1600000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {l B : ι → ℝ} {u μ : State ι → ℝ} {i j k : ι}

def Solves (l B : ι → ℝ) (u : State ι → ℝ) (z : ℝ) (f : State ι → ℝ) :=
  ∀ s, z * f s - gen l B u f s = u s

/-- Take the pointwise supremum of bounded subsolutions. This step needs
no topological fixed point theorem, reversibility or full support. -/
theorem exists_solution (pos : ∀ i s, 0 < jump l B u i s)
    (small : ∀ s, |u s| ≤ 237/500) {z : ℝ} (hz : 0 < z) :
    ∃ f, Solves l B u z f := by
  let M := 1/z
  have mp : 0 < M := one_div_pos.mpr hz
  have mz : M*z = 1 := one_div_mul_cancel hz.ne'
  let a := jump l B u
  let T := fun (g : State ι → ℝ) (s : State ι) =>
    (u s + ∑ i, a i s * g (flip i s)) / (z + ∑ i, a i s)
  have den (s) : 0 < z + ∑ i, a i s :=
    add_pos_of_pos_of_nonneg hz (sum_nonneg fun i _ => (pos i s).le)
  have mono : Monotone T := by
    intro f g h s
    exact div_le_div_of_nonneg_right (add_le_add le_rfl
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (pos i s).le)) (den s).le
  have low (s) : -M ≤ T (fun _ => -M) s := by
    apply (le_div_iff₀ (den s)).mpr
    rw [← sum_mul]
    linarith only [mz,(abs_le.mp (small s)).1]
  have high (s) : T (fun _ => M) s ≤ M := by
    apply (div_le_iff₀ (den s)).mpr
    rw [← sum_mul]
    linarith only [mz,(abs_le.mp (small s)).2]
  let S := fun s => {y : ℝ | ∃ g, g ≤ (fun _ => M) ∧ g ≤ T g ∧ g s = y}
  have ne (s) : (S s).Nonempty :=
    ⟨-M,fun _ => -M,fun _ => by dsimp; linarith,low,rfl⟩
  have cap (s) : ∀ y ∈ S s, y ≤ M := by
    rintro _ ⟨g,h,_,rfl⟩
    exact h s
  let f := fun s => sSup (S s)
  have hi : f ≤ (fun _ => M) := fun s => csSup_le (ne s) (cap s)
  have below (g) (h : g ≤ (fun _ => M)) (e : g ≤ T g) : g ≤ f :=
    fun s => le_csSup ⟨M,fun {y} hy => cap s y hy⟩ ⟨g,h,e,rfl⟩
  have sub : f ≤ T f := by
    intro s
    refine csSup_le (ne s) ?_
    rintro _ ⟨g,h,e,rfl⟩
    exact (e s).trans (mono (below g h e) s)
  have eq : f = T f := le_antisymm sub
    (below (T f) (le_trans (mono hi) high) (mono sub))
  refine ⟨f,fun s => ?_⟩
  have m := (eq_div_iff (den s).ne').mp (congrFun eq s : f s = T f s)
  change z*f s - ∑ i, a i s * (f (flip i s) - f s) = u s
  simp only [mul_sub,sum_sub_distrib,← sum_mul]
  linarith only [m]

omit [Fintype ι] in
theorem flip_twice (i : ι) (s : State ι) : flip i (flip i s) = s := by
  funext j
  by_cases e : j = i
  · subst j; simp [flip]
  simp [flip,e]

omit [Fintype ι] in
theorem commute (i j : ι) (s : State ι) : flip i (flip j s) = flip j (flip i s) := by
  by_cases e : i = j
  · rw [e]
  funext k
  by_cases a : k = i
  · subst k; simp [flip,e]
  simp [flip,a]

def remainder (l B : ι → ℝ) (f : State ι → ℝ) (s : State ι) :=
  1 - ∑ j, l j * B j * deriv j f s

theorem gen_deriv (l B : ι → ℝ) (u f : State ι → ℝ) (i : ι) (s : State ι) :
    deriv i (gen l B u f) s =
    gen l B u (deriv i f) s - l i * deriv i f s -
      deriv i u s * ∑ j, l j * B j * deriv j f (flip i s) := by
  have each (j : ι) :
      spin i s * (jump l B u j s * (f (flip j s) - f s) -
        jump l B u j (flip i s) * (f (flip j (flip i s)) - f (flip i s))) / 2 =
      jump l B u j s * (deriv i f (flip j s) - deriv i f s) -
        (if j = i then l i * deriv i f s else 0) -
        deriv i u s * (l j * B j * deriv j f (flip i s)) := by
    by_cases e : j = i
    · subst j
      simp only [deriv,jump,flip_spin,flip_twice,ite_true]
      ring
    simp only [deriv,jump,other e,other (Ne.symm e),ite_eq_right e,commute i j]
    ring
  have eq := sum_congr (s₁ := univ) rfl (fun j _ => each j)
  simp only [div_eq_mul_inv,← sum_mul,← mul_sum,sum_sub_distrib,sum_ite_eq',mem_univ,
    ite_true] at eq
  unfold gen
  rw [deriv]
  simpa only [div_eq_mul_inv] using eq

theorem Solves.diff {f : State ι → ℝ} {z : ℝ} (h : Solves l B u z f)
    (i : ι) (s : State ι) :
    z * deriv i f s = gen l B u (deriv i f) s - l i * deriv i f s +
      deriv i u s * remainder l B f (flip i s) := by
  have a : deriv i (gen l B u f) s = z * deriv i f s - deriv i u s := by
    unfold deriv
    linarith only [congrArg (fun x => spin i s * x) (h s),
      congrArg (fun x => spin i s * x) (h (flip i s))]
  rw [gen_deriv] at a
  unfold remainder
  linarith only [a]

theorem gen_sum (l B : ι → ℝ) (u : State ι → ℝ)
    (b : ι → ℝ) (P : ι → State ι → ℝ) (s) :
    gen l B u (fun t => ∑ i, b i * P i t) s = ∑ i, b i * gen l B u (P i) s := by
  simp only [gen,← sum_sub_distrib,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem Solves.rem {f : State ι → ℝ} {z : ℝ} (h : Solves l B u z f) (s : State ι) :
    z * remainder l B f s = z + gen l B u (remainder l B f) s +
      ∑ i, l i * B i * (l i * deriv i f s - deriv i u s * remainder l B f (flip i s)) := by
  have gh : gen l B u (remainder l B f) s =
      -(∑ i, l i * B i * gen l B u (deriv i f) s) := by
    rw [← gen_sum l B u (fun i => l i * B i) (fun i => deriv i f) s]
    unfold gen remainder
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have eq : z * (∑ i, l i * B i * deriv i f s) =
      (∑ i, l i * B i * gen l B u (deriv i f) s) -
      ∑ i, l i * B i * (l i * deriv i f s - deriv i u s * remainder l B f (flip i s)) := by
    rw [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    linarith only [congrArg (fun t => l i * B i * t) (h.diff i s)]
  rw [gh]
  unfold remainder at eq ⊢
  linarith only [eq]

end
end BollobasScott.RankFour.Full
