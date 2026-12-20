module
public import Multipartite.Sample
public import Multipartite.InnerGreedy
@[expose] public section
namespace Gap.Law
open Finset Real
open scoped Classical
noncomputable section
variable {X I B : Type} [Fintype X] [DecidableEq X]

def coin (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) : Law Bool where
  mass a := if a then p else 1-p
  nonneg a := by cases a <;> simp [hp,hq]
  total := by simp

def mark (w : X → ℕ) (U : Finset X) (t : ℝ) (x : X) : Law Bool :=
  coin (if x ∈ U ∨ t ≤ w x then 1 else min 1 ((w x : ℝ)/max t 0))
    (by split <;> positivity) (by split; exact le_rfl; exact min_le_left _ _)

def Good (w : X → ℕ) (L T : ℕ) (S : Finset X) : Prop :=
  ∀ J ⊆ S, J.Nonempty → ∃ x ∈ J, w x + J.card + L ≤ T

omit [Fintype X] [DecidableEq X] in
theorem forbid {F : Type} [Fintype F] [Nonempty F] {w : X → ℕ} {L : ℕ} {S : Finset X}
    (h : Good w L (Fintype.card F) S) (blocked : X → Finset F)
    (hb : ∀ x ∈ S, (blocked x).card ≤ w x) (D : Finset F) (hd : D.card ≤ L) :
    ∃ f : X → F, Set.InjOn f ↑S ∧ ∀ x ∈ S, f x ∉ blocked x ∧ f x ∉ D := by
  simp only [← not_or, ← mem_union]
  apply Inner.greedy
  intro J hj hn
  obtain ⟨x,hx,h⟩ := h J hj hn
  have := hb x (hj hx)
  have := card_union_le (blocked x) D
  exact ⟨x,hx,by omega⟩

def survives (w : X → ℕ) (U : Finset X) (t : ℝ) (x : X) (a : Bool) :=
  x ∉ U ∧ (w x : ℝ) < t ∧ a = false

omit [Fintype X] in
theorem survive_prob (w : X → ℕ) (U : Finset X) {t : ℝ} (ht : 0 < t) (x : X) :
    (mark w U t x).prob (survives w U t x) =
    if x ∈ U ∨ t ≤ w x then 0 else 1 - (w x : ℝ)/t := by
  by_cases h : x ∈ U
  · simp [prob,survives,h]
  by_cases g : t ≤ w x
  · simp [prob,survives,g,not_lt.mpr g]
  have a := lt_of_not_ge g
  have b := (div_lt_one ht).mpr a
  simp [mark,prob,coin,survives,h,g,a,max_eq_left ht.le,min_eq_right b.le]

def heavy (w : X → ℕ) (U S : Finset X) (t : ℝ) (L T j : ℕ) (x : X) (a : Bool) :=
  x ∈ S ∧ T < w x + j + L ∧ survives w U t x a

theorem heavy_mean (w : X → ℕ) (U S : Finset X) {t : ℝ} (ht : 0 < t)
    (L T j : ℕ) (ht' : t ≤ T) :
    mean (mark w U t) (heavy w U S t L T j) ≤ S.card * (((j : ℝ)+L)/t) := by
  have hs : S = univ.filter (fun x => x ∈ S) := by ext; simp
  calc
    _ ≤ ∑ x, if x ∈ S then ((j : ℝ)+L)/t else 0 := by
      apply sum_le_sum
      intro x _
      by_cases hx : x ∈ S
      · rw [ite_eq_left hx]
        by_cases h : T < w x + j + L
        · rw [show heavy w U S t L T j x = survives w U t x by funext a; simp [heavy,hx,h]]
          rw [survive_prob w U ht]
          split
          · positivity
          · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ ht]
            have : (T : ℝ) < w x + (j : ℝ) + L := by exact_mod_cast h
            linarith
        · simp [heavy,h,prob]; positivity
      · simp [heavy,hx,prob]
    _ = _ := by rw [← sum_filter, ← hs]; simp

theorem bucket_tail (w : X → ℕ) (U S : Finset X) {t u a : ℝ} (ht : 0 < t)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (L T : ℕ) (ht' : t ≤ T)
    (ha : a + t + L ≤ T) (hs : S.card ≤ T)
    (hm : ∀ j : ℕ, a < j → S.card * (((j : ℝ)+L)/t) ≤ (1-u)*j) :
    (independent (mark w U t)).prob (fun f =>
      ¬Good w L T (S.filter fun x => survives w U t x (f x))) ≤
        ((T : ℝ)+1) * exp (-(u^2*a)/2) := by
  let P (j : Fin (T+1)) (f : X → Bool) :=
    a < j.val ∧ (j.val : ℝ) ≤ hits (heavy w U S t L T j.val) f
  have b (j : Fin (T+1)) : (independent (mark w U t)).prob (P j) ≤ exp (-(u^2*a)/2) := by
    by_cases g : a < j.val
    · refine (prob_mono _ (Q := fun f => (j.val : ℝ) ≤ hits (heavy w U S t L T j.val) f)
        (fun f h => h.2) (P := P j)).trans ?_
      refine (quadratic (mark w U t) (heavy w U S t L T j.val)
        (Nat.cast_nonneg j.val) hu hu' ((heavy_mean w U S ht L T j.val ht').trans (hm _ g))).trans ?_
      exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left g.le (sq_nonneg u)])
    · simp [P,g,prob, (exp_pos _).le]
  refine le_trans (prob_mono _ (Q := fun f => ∃ j, P j f) ?_) ?_
  · intro f h
    unfold Good at h
    push Not at h
    obtain ⟨J,hJ,hn,hbad⟩ := h
    have sub := hJ.trans (filter_subset _ _)
    refine ⟨⟨J.card, Nat.lt_succ_of_le ((card_le_card sub).trans hs)⟩,?_,?_⟩
    · obtain ⟨x,hx⟩ := hn
      have h₁ := (mem_filter.mp (hJ hx)).2.2.1
      have h₂ : (T : ℝ) < w x + (J.card : ℝ) + L := by exact_mod_cast hbad x hx
      change a < (J.card : ℝ)
      linarith
    · change (J.card : ℝ) ≤ hits (heavy w U S t L T J.card) f
      unfold hits
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ J)
        (fun _ _ _ => by split <;> norm_num))
      have hsum : (J.card : ℝ) = ∑ _ ∈ J, (1 : ℝ) := by simp
      apply le_trans hsum.le
      apply sum_le_sum
      intro x hx
      have hh : heavy w U S t L T J.card x (f x) :=
        ⟨sub hx,hbad x hx,(mem_filter.mp (hJ hx)).2⟩
      simp [hh]
  · simpa using union_bound _ P b

theorem marginal {A Y : Type} [Fintype A] [Fintype Y] [DecidableEq A]
    (d : A → Law Y) (i : A) (P : Y → Prop) :
    (independent d).prob (fun f => P (f i)) = (d i).prob P := by
  have eq : (fun f : A → Y => P (f i)) = (fun f => ∀ j, j = i → P (f j)) := by
    funext f; simp
  rw [eq, prob_all d (fun j a => j = i → P a), prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj,prob,(d j).total]
  · simp

def removed (w : X → ℕ) (U : Finset X) (t : ℝ) (b : X → B) (f : B → X → Bool) :=
  univ.filter fun x => ¬survives w U t x (f (b x) x)

variable [Fintype B] [DecidableEq B]
theorem size_bound (w : X → ℕ) (U : Finset X) {t : ℝ} (ht : 0 < t)
    (b : X → B) (m : ℕ) (hm : 0 < m) :
    (independent (fun _ : B => independent (mark w U t))).prob
      (fun f => m < (removed w U t b f).card) ≤
        ((U.card : ℝ) + (∑ x, (w x : ℝ))/t)/m := by
  let d := independent (fun _ : B => independent (mark w U t))
  let M := removed w U t b
  rw [le_div_iff₀ (by positivity), prob, sum_mul]
  calc
    _ ≤ ∑ f, ∑ x, if x ∈ M f then d.mass f else 0 := by
      apply sum_le_sum
      intro f _
      rw [← sum_filter, show (univ.filter fun x => x ∈ M f) = M f by ext; simp,
        sum_const,nsmul_eq_mul,mul_comm]
      split
      · rename_i h
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.le) (d.nonneg f)
      · rw [mul_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (d.nonneg _)
    _ = ∑ x, d.prob (fun f => x ∈ M f) := by
      rw [sum_comm]; unfold prob; refine sum_congr rfl fun x _ => sum_congr rfl fun f _ => ?_; by_cases h : x ∈ M f <;> simp [h]
    _ ≤ ∑ x, ((if x ∈ U then (1 : ℝ) else 0) + w x / t) := by
      apply sum_le_sum
      intro x _
      have eq : (fun f => x ∈ M f) =
          (fun f => ¬ survives w U t x (f (b x) x)) := by funext f; simp [M,removed]
      rw [eq, prob_not d (fun f => survives w U t x (f (b x) x))]
      unfold d
      rw [marginal (fun _ : B => independent (mark w U t)) (b x) (fun g : X → Bool => survives w U t x (g x)),
        marginal (mark w U t) x (survives w U t x), survive_prob w U ht]
      by_cases h : x ∈ U
      · simp [h]; positivity
      · simp only [h, false_or, ite_false,zero_add]
        split
        · rename_i h'
          simpa using (one_le_div ht).mpr h'
        · linarith
    _ = _ := by simp only [div_eq_mul_inv, sum_add_distrib, ← sum_filter, ← sum_mul]; simp
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → Type} [∀ i, Fintype (β i)]
theorem many_subsets (d : ∀ i, Law (β i)) (P : ∀ i, β i → Prop)
    (L : ℕ) {p : ℝ} (hp : 0 ≤ p) (h : ∀ i, (d i).prob (P i) ≤ p) :
    (independent d).prob (fun f => L ≤ (univ.filter fun i => P i (f i)).card) ≤
      (2 : ℝ)^Fintype.card ι * p^L := by
  let S := ↥(univ.powersetCard L : Finset (Finset ι))
  let A (s : S) (i : ι) (a : β i) := i ∈ s.val → P i a
  have ha (s : S) : (independent d).prob (fun f => ∀ i, A s i (f i)) ≤ p^L := by
    rw [prob_all d (A s)]
    have hs := (mem_powersetCard.mp s.property).2
    have he : (∏ i, if i ∈ s.val then p else 1) = p^L := by
      rw [← prod_filter]
      simp [hs]
    rw [← he]
    refine prod_le_prod₀ (fun _ _ => prob_nonneg _ _) fun i _ => ?_
    by_cases hi : i ∈ s.val
    · simpa [A,hi] using h i
    · simp [A,hi,prob,(d i).total]
  refine le_trans (prob_mono _ (Q := fun f => ∃ s : S, ∀ i, A s i (f i)) ?_)
    ((union_bound _ _ ha).trans ?_)
  · intro f hf
    obtain ⟨s,hs,hc⟩ := exists_subset_card_eq hf
    exact ⟨⟨s,mem_powersetCard.mpr ⟨subset_univ _,hc⟩⟩, fun i hi => (mem_filter.mp (hs hi)).2⟩
  · apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp L)
    simp [S]
    exact_mod_cast Nat.choose_le_two_pow (Fintype.card ι) L
end
