module

public import Shen.Structure.Sampling.Column
public import Shen.Structure.Sampling.Concentration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

namespace BrualdiShen.Sampling
open Finset Equiv
open scoped Classical

namespace Law
variable {Ω : Type*} [Fintype Ω] (μ : Law Ω)

theorem pr_exists {ι : Type*} [Fintype ι] (bad : ι → Ω → Prop) :
    μ.pr (fun ω => ∃ i, bad i ω) ≤ ∑ i, μ.pr (bad i) := by
  unfold pr
  rw [← E_sum]
  refine μ.E_mono fun ω => ?_
  split
  · rename_i h
    obtain ⟨i,hi⟩ := h
    have : (1:ℝ) = if bad i ω then 1 else 0 := by simp [hi]
    refine this.le.trans ?_
    exact single_le_sum (f := fun i => if bad i ω then (1:ℝ) else 0)
      (fun j _ => by split <;> norm_num) (mem_univ i)
  · exact sum_nonneg fun j _ => by split <;> norm_num

theorem pr_ind (s : Ω → Prop) : μ.pr s = μ.E fun ω => ind (s ω) := by
  rfl

theorem pr_not (s : Ω → Prop) : μ.pr (fun ω => ¬ s ω) = 1 - μ.pr s := by
  have e : μ.E (fun ω => 1 - ind (s ω)) = 1 - μ.E fun ω => ind (s ω) := by
    rw [E_sub,E_const]
  rw [pr_ind,pr_ind,← e]
  congr 1
  funext ω
  by_cases h : s ω <;> simp [h]

theorem pr_and (s t : Ω → Prop) : μ.pr s + μ.pr t - 1 ≤ μ.pr fun ω => s ω ∧ t ω := by
  simp only [pr_ind]
  have e : μ.E (fun ω => ind (s ω) + ind (t ω) - 1) =
      μ.E (fun ω => ind (s ω)) + μ.E (fun ω => ind (t ω)) - 1 := by
    rw [E_sub μ (fun ω => ind (s ω) + ind (t ω)) (fun _ => 1),E_add,E_const]
  rw [← e]
  refine μ.E_mono fun ω => ?_
  by_cases h : s ω <;> by_cases k : t ω <;> simp [ind,h,k]

variable {α : Type*} [Fintype α]

theorem perm_avg (b : α) (φ : α → ℝ) :
    (unif (Perm α)).E (fun σ => φ (σ b)) = (∑ i, φ i) / Fintype.card α := by
  have h (σ : Perm α) : φ (σ b) = ∑ i, ind (σ b = i) * φ i := by simp [ind]
  simp only [h,E_sum,E_mul_right,perm_one,sum_div]
  exact sum_congr rfl fun _ _ => by ring

/-- Bounded scores of an ordered sample without replacement. -/
theorem sub_sample {n : ℕ} (s : Fin n ↪ α) (ψ : Fin n → α → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ a x, 0 ≤ ψ a x ∧ ψ a x ≤ B) :
    (unif (Perm α)).Sub (fun σ => ∑ a, ψ a (σ (s a))) (n * (4*B)^2) := by
  have hc : (univ.map s).card = n := by rw [card_map,card_univ,Fintype.card_fin]
  have key := sub_perm (univ.map s) (fun σ => ∑ a, ψ a (σ (s a))) (b := 2*B) (by positivity) ?_ ?_
  · refine key.mono (le_of_eq ?_)
    rw [hc]; ring
  · intro σ x y
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have one (z : α) : ∑ a, ind (σ (s a) = z) ≤ 1 := by
      by_cases k : ∃ a, σ (s a) = z
      · obtain ⟨a,rfl⟩ := k
        rw [sum_eq_single a]
        · exact ind_le_one _
        · intro b _ hb
          exact ind_false fun e => hb (s.injective (σ.injective e))
        · simp
      · push Not at k
        rw [sum_eq_zero fun a _ => ind_false (k a)]
        norm_num
    calc
      _ ≤ ∑ a, B * (ind (σ (s a) = x) + ind (σ (s a) = y)) := by
        refine sum_le_sum fun a _ => ?_
        rw [Perm.mul_apply]
        by_cases hx : σ (s a) = x
        · rw [ind_true hx]
          have := h a (swap x y (σ (s a)))
          have := h a (σ (s a))
          have := mul_nonneg hB (ind_nonneg (σ (s a) = y))
          rw [abs_le]
          constructor <;> linarith
        · by_cases hy : σ (s a) = y
          · rw [ind_false hx,ind_true hy]
            have := h a (swap x y (σ (s a)))
            have := h a (σ (s a))
            rw [abs_le]
            constructor <;> linarith
          · rw [swap_apply_of_ne_of_ne hx hy,ind_false hx,ind_false hy]
            simp
      _ ≤ B * (1 + 1) := by
        rw [← mul_sum,sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (add_le_add (one x) (one y)) hB
      _ = _ := by ring
  · intro σ τ hστ
    exact sum_congr rfl fun a _ => by rw [hστ (s a) (mem_map_of_mem _ (mem_univ a))]

/-- Two independent ordered samples, zipped. -/
theorem sub_zip {β : Type*} [Fintype β] {n : ℕ} (s : Fin n ↪ α) (t : Fin n ↪ β)
    (φ : α → β → ℝ) {B : ℝ} (hB : 0 ≤ B) (h : ∀ x y, 0 ≤ φ x y ∧ φ x y ≤ B) :
    ((unif (Perm α)).bind fun _ => unif (Perm β)).Sub
      (fun z => ∑ a, φ (z.1 (s a)) (z.2 (t a))) (32 * n * B^2) := by
  refine Sub.mono (Sub.bind (v := n * (4*B)^2) (w := n * (4*B)^2) ?_ ?_) (le_of_eq (by ring))
  · intro σ
    exact sub_sample t (fun a y => φ (σ (s a)) y) hB fun a y => h _ _
  · dsimp only
    simp only [E_sum]
    refine sub_sample s (fun a x => (unif (Perm β)).E fun τ => φ x (τ (t a))) hB fun a x => ⟨?_,?_⟩
    · exact E_nonneg _ fun τ => (h _ _).1
    · rw [← (unif (Perm β)).E_const B]
      exact E_mono _ fun τ => (h _ _).2

theorem mean_zip {β : Type*} [Fintype β] {n : ℕ} (s : Fin n ↪ α) (t : Fin n ↪ β)
    (φ : α → β → ℝ) :
    ((unif (Perm α)).bind fun _ => unif (Perm β)).E
      (fun z => ∑ a, φ (z.1 (s a)) (z.2 (t a))) =
      n * (∑ x, ∑ y, φ x y) / ((Fintype.card α : ℝ) * Fintype.card β) := by
  rw [E_bind]
  dsimp only
  simp only [E_sum]
  have e (a : Fin n) : (unif (Perm α)).E (fun σ => (unif (Perm β)).E fun τ =>
      φ (σ (s a)) (τ (t a))) = (∑ x, ∑ y, φ x y) / ((Fintype.card α : ℝ) * Fintype.card β) := by
    simp only [fun σ : Perm α => perm_avg (t a) (φ (σ (s a)))]
    rw [perm_avg (s a) (fun x => (∑ y, φ x y) / (Fintype.card β : ℝ)),← sum_div,div_div,
      mul_comm (Fintype.card β : ℝ)]
  simp only [e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end Law

namespace Slots
variable {H H' : Type} [Fintype H] [Fintype H'] {α : H → Type} {β : H' → Type}
  [∀ U, Fintype (α U)] [∀ V, Fintype (β V)] {near : H → H' → Prop} {n : ℕ}
variable {D : Slots α β near n} {w : (Σ U, α U) → (Σ V, β V) → ℝ}

theorem base_two (U : H) (V : H') (F : Perm (α U) → Perm (β V) → ℝ) :
    (base α β).E (fun z => F (z.1 U) (z.2 V)) =
      ((Law.unif (Perm (α U))).bind fun _ => Law.unif (Perm (β V))).E fun z => F z.1 z.2 := by
  rw [base_E,Law.E_bind]
  dsimp only
  have h (σ : Left α) : (Law.pi fun V => Law.unif (Perm (β V))).E (fun τ => F (σ U) (τ V)) =
      (Law.unif (Perm (β V))).E (F (σ U)) :=
    Law.E_pi_one (fun V => Law.unif (Perm (β V))) V (F (σ U))
  simp only [h]
  exact Law.E_pi_one (fun U => Law.unif (Perm (α U))) U
    (fun σ => (Law.unif (Perm (β V))).E (F σ))

/-- The slot sequence of one nearby cell. -/
def lane (D : Slots α β near n) {U : H} {V : H'} (h : near U V) : Fin n ↪ α U :=
  ⟨fun a => D.f U (⟨V,h⟩,a),fun a b e => by simpa using (D.f U).injective e⟩

def score (D : Slots α β near n) {U : H} {V : H'} (h : near U V) (φ : α U → β V → ℝ)
    (z : Left α × Left β) : ℝ :=
  ∑ a, φ (z.1 U (D.lane h a)) (z.2 V (D.flip.lane (U := V) (V := U) h a))

theorem score_mean {U : H} {V : H'} (h : near U V) (φ : α U → β V → ℝ) :
    (base α β).E (D.score h φ) =
      n * (∑ x, ∑ y, φ x y) / ((Fintype.card (α U) : ℝ) * Fintype.card (β V)) := by
  rw [← Law.mean_zip (D.lane h) (D.flip.lane (U := V) (V := U) h) φ]
  exact base_two U V fun σ τ =>
    ∑ a, φ (σ (D.lane h a)) (τ (D.flip.lane (U := V) (V := U) h a))

theorem score_sub {U : H} {V : H'} (h : near U V) (φ : α U → β V → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hφ : ∀ x y, 0 ≤ φ x y ∧ φ x y ≤ B) : (base α β).Sub (D.score h φ) (32 * n * B^2) := by
  intro t
  have key := Law.sub_zip (D.lane h) (D.flip.lane (U := V) (V := U) h) φ hB hφ t
  rw [score_mean,← Law.mean_zip (D.lane h) (D.flip.lane (U := V) (V := U) h) φ]
  refine le_trans (le_of_eq ?_) key
  exact base_two U V fun σ τ => Real.exp (t *
    ∑ a, φ (σ (D.lane h a)) (τ (D.flip.lane (U := V) (V := U) h a)))

theorem nice_lane {U : H} {V : H'} (h : near U V) (σ : Left α) (τ : Left β) (x : α U) (y : β V) :
    D.nice σ τ ⟨U,x⟩ ⟨V,y⟩ = ∑ a, ind (σ U (D.lane h a) = x) *
      ind (τ V (D.flip.lane (U := V) (V := U) h a) = y) := by
  unfold nice
  simp only [h,↓reduceDIte]
  rfl

theorem nice_cases (σ : Left α) (τ : Left β) (i j) :
    D.nice σ τ i j = 0 ∨ 1 ≤ D.nice σ τ i j := by
  obtain ⟨U,x⟩ := i
  obtain ⟨V,y⟩ := j
  by_cases h : near U V
  · rw [nice_lane h]
    by_cases k : ∃ a, σ U (D.lane h a) = x ∧ τ V (D.flip.lane (U := V) (V := U) h a) = y
    · obtain ⟨a,ha,hb⟩ := k
      right
      have := single_le_sum (f := fun a => ind (σ U (D.lane h a) = x) *
        ind (τ V (D.flip.lane (U := V) (V := U) h a) = y))
        (fun b _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)) (mem_univ a)
      simpa [ha,hb] using this
    · left
      push Not at k
      refine sum_eq_zero fun a _ => ?_
      by_cases q : σ U (D.lane h a) = x
      · rw [ind_false (k a q),mul_zero]
      · rw [ind_false q,zero_mul]
  · left; simp [nice,h]

/-- Fixed slot pairs are always kept by the correcting draw. -/
def Zipped (D : Slots α β near n)
    (z : (Left α × Left β) × ((Σ U, α U) ≃ Σ V, β V)) : Prop :=
  ∀ U V, ∀ h : near U V, ∀ a, z.2 ⟨U,z.1.1 U (D.lane h a)⟩ =
    ⟨V,z.1.2 V (D.flip.lane (U := V) (V := U) h a)⟩

theorem pair_prob {U U' : H} {s i : α U} {s' i' : α U'}
    (hs : (⟨U,s⟩ : Σ U, α U) ≠ ⟨U',s'⟩) (hi : (⟨U,i⟩ : Σ U, α U) ≠ ⟨U',i'⟩) :
    1 / ((Fintype.card (α U) : ℝ) * Fintype.card (α U')) ≤
      (Law.pi fun U => Law.unif (Perm (α U))).E
        (fun σ => ind (σ U s = i) * ind (σ U' s' = i')) := by
  by_cases h : U = U'
  · subst h
    have h1 : s ≠ s' := fun e => hs (by rw [e])
    have h2 : i ≠ i' := fun e => hi (by rw [e])
    rw [Law.E_pi_one (fun U => Law.unif (Perm (α U))) U
      (fun σ => ind (σ s = i) * ind (σ s' = i'))]
    exact Law.perm_two_le h1 h2
  · rw [Law.E_pi_two (fun U => Law.unif (Perm (α U))) h
      (fun σ => ind (σ s = i)) (fun σ => ind (σ s' = i')),Law.perm_one,Law.perm_one,
      one_div_mul_one_div]

theorem nice_two {i i' : Σ U, α U} {j j' : Σ V, β V} (hi : i ≠ i') (hj : j ≠ j')
    (h : near i.1 j.1) (h' : near i'.1 j'.1) :
    (n:ℝ) * (n - 1) / (((Fintype.card (α i.1) : ℝ) * Fintype.card (α i'.1)) *
      ((Fintype.card (β j.1) : ℝ) * Fintype.card (β j'.1))) ≤
      (base α β).E (fun z => D.nice z.1 z.2 i j * D.nice z.1 z.2 i' j') := by
  obtain ⟨U,x⟩ := i
  obtain ⟨U',x'⟩ := i'
  obtain ⟨V,y⟩ := j
  obtain ⟨V',y'⟩ := j'
  dsimp only at h h' ⊢
  simp only [nice_lane h,nice_lane h',sum_mul_sum,Law.E_sum]
  set q := 1 / ((Fintype.card (α U) : ℝ) * Fintype.card (α U')) *
    (1 / ((Fintype.card (β V) : ℝ) * Fintype.card (β V'))) with hq
  have q0 : 0 ≤ q := by positivity
  have step (a b : Fin n) (hab : a ≠ b) : q ≤ (base α β).E (fun z =>
      ind (z.1 U (D.lane h a) = x) * ind (z.2 V (D.flip.lane (U := V) (V := U) h a) = y) *
      (ind (z.1 U' (D.lane h' b) = x') *
        ind (z.2 V' (D.flip.lane (U := V') (V := U') h' b) = y'))) := by
    have e : (fun z : Left α × Left β =>
      ind (z.1 U (D.lane h a) = x) * ind (z.2 V (D.flip.lane (U := V) (V := U) h a) = y) *
      (ind (z.1 U' (D.lane h' b) = x') *
        ind (z.2 V' (D.flip.lane (U := V') (V := U') h' b) = y'))) = fun z =>
      (ind (z.1 U (D.lane h a) = x) * ind (z.1 U' (D.lane h' b) = x')) *
      (ind (z.2 V (D.flip.lane (U := V) (V := U) h a) = y) *
        ind (z.2 V' (D.flip.lane (U := V') (V := U') h' b) = y')) := by
      funext z; ring
    rw [e,base_mul (fun σ : Left α => ind (σ U (D.lane h a) = x) * ind (σ U' (D.lane h' b) = x'))
      (fun τ : Left β => ind (τ V (D.flip.lane (U := V) (V := U) h a) = y) *
        ind (τ V' (D.flip.lane (U := V') (V := U') h' b) = y'))]
    have s1 : (⟨U,D.lane h a⟩ : Σ U, α U) ≠ ⟨U',D.lane h' b⟩ := by
      intro e
      obtain ⟨rfl,e⟩ := Sigma.mk.inj_iff.mp e
      have := (D.f U).injective (eq_of_heq e)
      simp only [Prod.mk.injEq] at this
      exact hab this.2
    have s2 : (⟨V,D.flip.lane (U := V) (V := U) h a⟩ : Σ V, β V) ≠
        ⟨V',D.flip.lane (U := V') (V := U') h' b⟩ := by
      intro e
      obtain ⟨rfl,e⟩ := Sigma.mk.inj_iff.mp e
      have := (D.g V).injective (eq_of_heq e)
      simp only [Prod.mk.injEq] at this
      exact hab this.2
    exact mul_le_mul (pair_prob s1 hi) (pair_prob s2 hj) (by positivity)
      (Law.E_nonneg _ fun _ => mul_nonneg (ind_nonneg _) (ind_nonneg _))
  calc
    _ = ∑ a : Fin n, ∑ b ∈ univ.erase a, q := by
      simp only [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,nsmul_eq_mul]
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · simp [h0]
      · rw [Nat.cast_sub h0,Nat.cast_one,hq,one_div_mul_one_div,mul_one_div,mul_div_assoc]
    _ ≤ _ := by
      refine sum_le_sum fun a _ => ?_
      refine le_trans (sum_le_sum fun b hb => step a b (ne_of_mem_erase hb).symm) ?_
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => ?_
      exact Law.E_nonneg _ fun _ => mul_nonneg (mul_nonneg (ind_nonneg _) (ind_nonneg _))
        (mul_nonneg (ind_nonneg _) (ind_nonneg _))

/-- The law of one column. The base permutations are kept in the outcome. -/
theorem column (T : D.Target w) :
    ∃ ν : Law ((Left α × Left β) × ((Σ U, α U) ≃ Σ V, β V)),
      (∀ i j, ν.E (fun z => ind (z.2 i = j)) = w i j) ∧
      ν.pr (fun z => ¬ D.Zipped z) ≤ 0 ∧
      (∀ F : Left α × Left β → ℝ, ν.E (fun z => F z.1) = (base α β).E F) ∧
      ∀ i i' j j', i ≠ i' → j ≠ j' → near i.1 j.1 → near i'.1 j'.1 →
        (n:ℝ) * (n - 1) / (((Fintype.card (α i.1) : ℝ) * Fintype.card (α i'.1)) *
          ((Fintype.card (β j.1) : ℝ) * Fintype.card (β j'.1))) ≤
          ν.pr (fun z => z.2 i = j ∧ z.2 i' = j') := by
  choose κ hκ using fun z : Left α × Left β =>
    birkhoff (D.matrix w z.1 z.2) (matrix_nonneg T z.1 z.2) (matrix_row T z.1 z.2)
      (matrix_col T z.1 z.2)
  have sure (z : Left α × Left β) (i j) (h : 1 ≤ D.nice z.1 z.2 i j) :
      1 ≤ (κ z).pr (fun e => e i = j) := by
    rw [Law.pr_ind,hκ]
    exact h.trans (le_add_of_nonneg_right (extra_nonneg T _ _ _ _))
  refine ⟨(base α β).bind κ,?_,?_,?_,?_⟩
  · intro i j
    rw [Law.E_bind]
    simp only [hκ]
    exact matrix_mean T i j
  · rw [Law.pr_ind,Law.E_bind,← (base α β).E_const 0]
    refine Law.E_mono _ fun z => ?_
    rw [← Law.pr_ind]
    let ι := Σ q : H × H', {_a : Fin n // near q.1 q.2}
    let bad : ι → ((Σ U, α U) ≃ Σ V, β V) → Prop := fun q e =>
      ¬ e ⟨q.1.1,z.1 q.1.1 (D.lane q.2.2 q.2.1)⟩ =
        ⟨q.1.2,z.2 q.1.2 (D.flip.lane (U := q.1.2) (V := q.1.1) q.2.2 q.2.1)⟩
    refine ((κ z).pr_mono (t := fun e => ∃ q, bad q e) ?_).trans (((κ z).pr_exists bad).trans ?_)
    · intro e he
      unfold Zipped at he
      push Not at he
      obtain ⟨U,V,h,a,he⟩ := he
      exact ⟨⟨(U,V),a,h⟩,he⟩
    · refine sum_nonpos fun q _ => ?_
      rw [Law.pr_not]
      have := sure z ⟨q.1.1,z.1 q.1.1 (D.lane q.2.2 q.2.1)⟩
        ⟨q.1.2,z.2 q.1.2 (D.flip.lane (U := q.1.2) (V := q.1.1) q.2.2 q.2.1)⟩ (by
          rw [nice_lane q.2.2]
          have := single_le_sum (f := fun a => ind (z.1 q.1.1 (D.lane q.2.2 a) =
              z.1 q.1.1 (D.lane q.2.2 q.2.1)) *
            ind (z.2 q.1.2 (D.flip.lane (U := q.1.2) (V := q.1.1) q.2.2 a) =
              z.2 q.1.2 (D.flip.lane (U := q.1.2) (V := q.1.1) q.2.2 q.2.1)))
            (fun b _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)) (mem_univ q.2.1)
          simpa using this)
      linarith
  · intro F
    rw [Law.E_bind]
    simp only [Law.E_const]
  · intro i i' j j' hi hj h h'
    refine (nice_two (D := D) hi hj h h').trans ?_
    rw [Law.pr_ind,Law.E_bind]
    refine Law.E_mono _ fun z => ?_
    rw [← Law.pr_ind]
    have le1 (i j) : D.nice z.1 z.2 i j ≤ 1 := by
      have h := single_le_sum (f := fun j => D.nice z.1 z.2 i j)
        (fun j _ => nice_nonneg z.1 z.2 i j) (mem_univ j)
      rw [nice_row] at h
      exact h.trans (sub_le_self _ (ind_nonneg _))
    rcases nice_cases (D := D) z.1 z.2 i j with a | a
    · rw [a,zero_mul]; exact Law.pr_nonneg _ _
    rcases nice_cases (D := D) z.1 z.2 i' j' with b | b
    · rw [b,mul_zero]; exact Law.pr_nonneg _ _
    have := (κ z).pr_and (fun e => e i = j) (fun e => e i' = j')
    have := sure z i j a
    have := sure z i' j' b
    rw [le_antisymm (le1 i j) a,le_antisymm (le1 i' j') b]
    linarith

end Slots
end BrualdiShen.Sampling
