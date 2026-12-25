module

public import Shen.Structure.Sampling.Board
public import Shen.Structure.Sampling.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

namespace BrualdiShen.Sampling
open Finset Equiv Staircase Separation Crossing
open scoped Classical

/-- Second marginal. -/
def Law.snd {Ω Λ : Type*} [Fintype Ω] [Fintype Λ] (μ : Law (Ω × Λ)) : Law Λ where
  p l := ∑ ω, μ.p (ω,l)
  nonneg _ := sum_nonneg fun _ _ => μ.nonneg _
  total := by rw [sum_comm,← Fintype.sum_prod_type]; exact μ.total

theorem Law.E_snd {Ω Λ : Type*} [Fintype Ω] [Fintype Λ] (μ : Law (Ω × Λ)) (f : Λ → ℝ) :
    μ.snd.E f = μ.E fun z => f z.2 := by
  simp only [Law.E,Law.snd,sum_mul]
  rw [sum_comm,← Fintype.sum_prod_type (fun z : Ω × Λ => μ.p z * f z.2)]

variable {r c s d : ℕ} {A : Board r c} {cell : Fin r → Word s d} {x : Fin c}

/-- The partner conclusion for one block and one tested row. -/
def Partnered (γ : ℝ) (n : ℕ) (e : Pairing A cell x) (U V : Word s d) (i : Fin r) : Prop :=
  n ≤ (edges e U V).card ∧ (edges e U V).card ≤ 2*n ∧
    delta γ/2 * n ≤ ((edges e U V).filter fun p => 3 * eta γ < rho A i p ∧
      3 * eta γ < rho A i (mate e p) ∧ eta γ ≤ rho A p (mate e p)).card ∧
    ((edges e U V).filter fun p => rho A i p ≤ 3 * eta γ).card +
      ((edges e U V).filter fun p => rho A i (mate e p) ≤ 3 * eta γ).card < (edges e U V).card

theorem side_sum (z : ℤ) (U : Word s d) (f : Fin r → ℝ) :
    ∑ p : Side A cell x z U, f p.1 = ∑ p ∈ signed A cell U x z, f p :=
  (sum_subtype _ (fun i => by simp [signed]) f).symm

theorem side_pairs (U V : Word s d) (Q : Fin r → Fin r → Prop) :
    ∑ p : Side A cell x 1 U, ∑ q : Side A cell x (-1) V, ind (Q p.1 q.1) =
      (((signed A cell U x 1 ×ˢ signed A cell V x (-1)).filter fun z => Q z.1 z.2).card : ℝ) := by
  have h (p : Fin r) := side_sum (A := A) (cell := cell) (x := x) (-1) V (fun q => ind (Q p q))
  simp only [h]
  rw [side_sum 1 U (fun p => ∑ q ∈ signed A cell V x (-1), ind (Q p q)),← sum_product'
    (f := fun p q => ind (Q p q)),← ind_card]

/-- The instance chosen for abstract families in Column. -/
@[reducible] def leftFintype {H : Type} [Fintype H] {α : H → Type} [∀ U, Fintype (α U)] :
    Fintype (Slots.Left α) :=
  @Pi.instFintype H (fun U => Perm (α U)) (fun a b => Classical.propDecidable (a = b)) _
    (fun U => @Equiv.instFintype (α U) (α U) (fun a b => Classical.propDecidable (a = b))
      (fun a b => Classical.propDecidable (a = b)) _ _)

attribute [local instance 10000] leftFintype

/-- Slots of the prescribed size exist, with admissible target weights. -/
theorem column_slots {k L : ℕ} {g : ℝ} (S : Sizes (d:ℝ) k L g)
    (hL : ∀ U : Word s d, Fintype.card {V // Near U V} = L)
    (half : ∀ U z, IsSign z → |((signed A cell U x z).card : ℝ) - k/2| ≤ k/(d:ℝ)^25)
    (w : Fin r → Fin r → ℝ)
    (support : ∀ i j, ¬(A i x = 1 ∧ A j x = -1 ∧ Near (cell i) (cell j)) → w i j = 0)
    (close : ∀ i j, A i x = 1 → A j x = -1 → Near (cell i) (cell j) →
      |w i j - 2/((k*L : ℕ):ℝ)| ≤ 2/((k*L : ℕ):ℝ)/(d:ℝ)^10)
    (row : ∀ i, A i x = 1 → ∑ j, w i j = 1) (col : ∀ j, A j x = -1 → ∑ i, w i j = 1) :
    ∃ D : Slots (Side A cell x 1) (Side A cell x (-1)) Near (slots (d:ℝ) k L),
      D.Target (fun i j => w (Row.val i) (Row.val j)) ∧
      ∀ U, ((D.rest U).card : ℝ) = Fintype.card (Side A cell x 1 U) - L * slots (d:ℝ) k L := by
  have s1 : IsSign 1 := Or.inl rfl
  have s2 : IsSign (-1) := Or.inr rfl
  have halfS (U z) (hz : IsSign z) :
      |(Fintype.card (Side A cell x z U) : ℝ) - k/2| ≤ k/(d:ℝ)^25 := by
    rw [side_card]; exact half U z hz
  set n := slots d k L with hn
  have fit (U z) (hz : IsSign z) :
      Fintype.card ({V // Near U V} × Fin n) ≤ Fintype.card (Side A cell x z U) := by
    rw [Fintype.card_prod,hL,Fintype.card_fin]
    have := S.rest_lower (halfS U z hz)
    have : (L:ℝ) * n ≤ Fintype.card (Side A cell x z U) := by linarith
    exact_mod_cast this
  have swapN (V : Word s d) : {U // Near U V} ≃ {U // Near V U} :=
    Equiv.subtypeEquivRight fun U => ⟨near_symm,near_symm⟩
  have hL' (V : Word s d) : Fintype.card {U // Near U V} = L := by
    rw [Fintype.card_congr (swapN V)]; exact hL V
  have fit' (V : Word s d) :
      Fintype.card ({U // Near U V} × Fin n) ≤ Fintype.card (Side A cell x (-1) V) := by
    have := fit V (-1) s2
    rw [Fintype.card_prod,hL] at this
    rw [Fintype.card_prod,hL']
    exact this
  let D : Slots (Side A cell x 1) (Side A cell x (-1)) Near n :=
    ⟨fun U => Classical.choice (Function.Embedding.nonempty_of_card_le (fit U 1 s1)),
      fun V => Classical.choice (Function.Embedding.nonempty_of_card_le (fit' V))⟩
  have rL (U) : ((D.rest U).card : ℝ) = Fintype.card (Side A cell x 1 U) - L * n := by
    rw [Slots.rest_card,hL]
  have rR (V) : ((D.flip.rest V).card : ℝ) = Fintype.card (Side A cell x (-1) V) - L * n := by
    rw [Slots.rest_card,hL']
  have T : D.Target (fun i j => w (Row.val i) (Row.val j)) := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro (i : Row A cell x 1)
      rw [← row i.val i.sign]
      exact sum_row (fun j => w i.val j) fun j hj => support _ _ fun q => hj q.2.1
    · intro (j : Row A cell x (-1))
      rw [← col j.val j.sign]
      exact sum_row (fun i => w i j.val) fun i hi => support _ _ fun q => hi q.1
    · intro (i : Row A cell x 1) (j : Row A cell x (-1)) hij
      apply support
      rintro ⟨-,-,q⟩
      rw [i.cell_eq,j.cell_eq] at q
      exact hij q
    · intro U
      have := S.rest_lower (halfS U 1 s1)
      have : (2:ℝ) ≤ (D.rest U).card := by rw [rL]; exact this
      exact_mod_cast this
    · intro V
      have := S.rest_lower (halfS V (-1) s2)
      have : (2:ℝ) ≤ (D.flip.rest V).card := by rw [rR]; exact this
      exact_mod_cast this
    · intro U V hUV
      refine ⟨2/((k:ℝ)*L) - n / ((Fintype.card (Side A cell x 1 U) : ℝ) *
        Fintype.card (Side A cell x (-1) V)),2/((k:ℝ)*L)/(d:ℝ)^10,
        S.density (halfS U 1 s1) (halfS V (-1) s2),?_⟩
      intro i j
      have q := close i.1 j.1 i.2.2 j.2.2 (by rw [i.2.1,j.2.1]; exact hUV)
      unfold Slots.residual
      simp only [hUV,↓reduceIte]
      rw [Nat.cast_mul] at q
      change |w i.1 j.1 - _ - _| ≤ _
      convert q using 2
      ring
  exact ⟨D,T,rL⟩

/-- The sampled slots give enough good partners, except with small probability. -/
theorem column_partners {k L : ℕ} {g : ℝ} (S : Sizes (d:ℝ) k L g)
    (half : ∀ U z, IsSign z → |((signed A cell U x z).card : ℝ) - k/2| ≤ k/(d:ℝ)^25)
    (one : ∀ U V i, fraction (signed A cell U x 1) (ball A i (3 * eta g)) +
      fraction (signed A cell V x (-1)) (ball A i (3 * eta g)) ≤ 1 - g^2/2)
    (two : ∀ U V i p, let S := ball A i (3 * eta g) ∪ ball A p (2 * eta g)
      fraction (signed A cell U x 1) S + fraction (signed A cell V x (-1)) S ≤ 2 - g^2)
    {n : ℕ} (hn : n = slots (d:ℝ) k L) (D : Slots (Side A cell x 1) (Side A cell x (-1)) Near n)
    {w' : Row A cell x 1 → Row A cell x (-1) → ℝ} (T : D.Target w')
    (rL : ∀ U, ((D.rest U).card : ℝ) = Fintype.card (Side A cell x 1 U) - L * n)
    (μ : Law ((Slots.Left (Side A cell x 1) × Slots.Left (Side A cell x (-1))) ×
      Pairing A cell x)) (m2 : μ.pr (fun z => ¬ D.Zipped z) ≤ 0)
    (m3 : ∀ F, μ.E (fun z => F z.1) = (Slots.base (Side A cell x 1) (Side A cell x (-1))).E F)
    {U V : Word s d} (hUV : Near U V) (i : Fin r) :
    μ.pr (fun z => ¬ Partnered g n z.2 U V i) ≤ 2 * Real.exp (-(d:ℝ)) := by
  have s1 : IsSign 1 := Or.inl rfl
  have s2 : IsSign (-1) := Or.inr rfl
  have halfS (U z) (hz : IsSign z) :
      |(Fintype.card (Side A cell x z U) : ℝ) - k/2| ≤ k/(d:ℝ)^25 := by
    rw [side_card]; exact half U z hz
  have npos : 1 ≤ n := by rw [hn]; exact S.slot_pos
  have nr : (1:ℝ) ≤ n := by exact_mod_cast npos
  have Kp : (0:ℝ) < Fintype.card (Side A cell x 1 U) := T.pos U
  have Kq : (0:ℝ) < Fintype.card (Side A cell x (-1) V) := T.flip.pos V
  have g4 : g^4 ≤ g^2 := pow_le_pow_of_le_one S.g0.le S.g1 (by norm_num)
  have g40 : 0 < g^4 := pow_pos S.g0 4
  have g41 : g^4 ≤ 1 := pow_le_one₀ S.g0.le S.g1
  let Q : Fin r → Fin r → Prop := fun p q => 3 * eta g < rho A i p ∧
    3 * eta g < rho A i q ∧ eta g ≤ rho A p q
  let φ : Side A cell x 1 U → Side A cell x (-1) V → ℝ := fun p q => ind (Q p.1 q.1)
  let ψ : Side A cell x 1 U → Side A cell x (-1) V → ℝ := fun p q =>
    ind (rho A i p.1 ≤ 3 * eta g) + ind (rho A i q.1 ≤ 3 * eta g)
  set a := g^4/1000 * n / 4 with ha
  have a0 : 0 ≤ a := by positivity
  have mφ : delta g * n ≤ (Slots.base (Side A cell x 1) (Side A cell x (-1))).E (D.score hUV φ) := by
    rw [Slots.score_mean,le_div_iff₀ (mul_pos Kp Kq)]
    have neU : (signed A cell U x 1).Nonempty := by
      rw [← card_pos,← side_card]; exact_mod_cast Kp
    have neV : (signed A cell V x (-1)).Nonempty := by
      rw [← card_pos,← side_card]; exact_mod_cast Kq
    have := partner_bound neU neV (one U V i) (two U V i)
    rw [partnerCount_eq] at this
    rw [side_pairs U V Q]
    rw [← side_card,← side_card] at this
    have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    calc
      _ = (n:ℝ) * (delta g * Fintype.card (Side A cell x 1 U) *
        Fintype.card (Side A cell x (-1) V)) := by ring
      _ ≤ _ := by simp only [Q]; convert this
  have mψ : (Slots.base (Side A cell x 1) (Side A cell x (-1))).E (D.score hUV ψ) ≤ n * (1 - g^2/2) := by
    rw [Slots.score_mean,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    refine le_trans (le_of_eq ?_) (one U V i)
    have b (z : ℤ) (W) : ∑ p : Side A cell x z W, ind (rho A i p.1 ≤ 3 * eta g) =
        ((signed A cell W x z ∩ ball A i (3 * eta g)).card : ℝ) := by
      rw [side_sum z W (fun p => ind (rho A i p ≤ 3 * eta g))]
      rw [ind_card]
      congr 2
      ext j; simp
    simp only [ψ,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,b]
    unfold fraction
    rw [← side_card,← side_card]
    field_simp
  have tφ := (Slots.score_sub (D := D) hUV φ zero_le_one fun _ _ =>
    ⟨ind_nonneg _,ind_le_one _⟩).lower (a := a) (by positivity) a0
  have tψ := (Slots.score_sub (D := D) hUV ψ (B := 2) (by norm_num) fun _ _ =>
    ⟨add_nonneg (ind_nonneg _) (ind_nonneg _),
      (add_le_add (ind_le_one _) (ind_le_one _)).trans (by norm_num)⟩).upper (a := a)
      (by positivity) a0
  have eφ := S.tail (n := n) (congrArg Nat.cast hn) (B := 1) (by norm_num) (by norm_num)
  have eψ := S.tail (n := n) (congrArg Nat.cast hn) (B := 2) (by norm_num) (by norm_num)
  replace tφ := tφ.trans (Real.exp_le_exp.mpr (neg_le_neg eφ))
  replace tψ := tψ.trans (Real.exp_le_exp.mpr (neg_le_neg eψ))
  set Eφ := (Slots.base (Side A cell x 1) (Side A cell x (-1))).E (D.score hUV φ) with hEφ
  set Eψ := (Slots.base (Side A cell x 1) (Side A cell x (-1))).E (D.score hUV ψ) with hEψ
  have lift (R : (Slots.Left (Side A cell x 1) × Slots.Left (Side A cell x (-1))) → Prop) :
      μ.pr (fun z => R z.1) = (Slots.base (Side A cell x 1) (Side A cell x (-1))).pr R := by
    unfold Law.pr
    exact m3 fun z => if R z then 1 else 0
  have main (z) (hz : D.Zipped z) (z1 : ¬ D.score hUV φ z.1 ≤ Eφ - a)
      (z2 : ¬ Eψ + a ≤ D.score hUV ψ z.1) : Partnered g n z.2 U V i := by
    obtain ⟨m,h1,h2,-,h4⟩ := edges_count D hz hUV Q
    obtain ⟨m',-,-,h7,h8⟩ := edges_count D hz hUV (fun p _ => rho A i p ≤ 3 * eta g)
    obtain ⟨m'',-,-,h9,h10⟩ := edges_count D hz hUV (fun _ q => rho A i q ≤ 3 * eta g)
    have hm : (m:ℝ) ≤ g^4/1000 * n / 100 := by
      have := S.rest_upper (halfS U 1 s1)
      rw [← hn,← rL] at this
      exact le_trans (by exact_mod_cast h1) this
    have split : D.score hUV ψ z.1 = D.score hUV (fun p q => ind (rho A i p.1 ≤ 3 * eta g)) z.1 +
        D.score hUV (fun p q => ind (rho A i q.1 ≤ 3 * eta g)) z.1 := by
      unfold Slots.score; rw [← sum_add_distrib]
    rw [split] at z2
    push Not at z1 z2
    have dn : delta g * n = g^4/1000 * n := rfl
    have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
    have p1 : g^4 * n ≤ n := mul_le_of_le_one_left (by linarith) g41
    have p2 : g^4 * n ≤ g^2 * n := mul_le_mul_of_nonneg_right g4 (by linarith)
    have p3 : 0 < g^4 * n := mul_pos g40 (by linarith)
    refine ⟨?_,?_,?_,?_⟩
    · have : (n:ℝ) ≤ (edges z.2 U V).card := by linarith
      exact_mod_cast this
    · have : ((edges z.2 U V).card : ℝ) ≤ 2*n := by linarith
      exact_mod_cast this
    · refine le_trans ?_ (h2.trans (le_of_eq (by simp only [Q] <;> congr!)))
      change _ ≤ D.score hUV φ z.1
      rw [ha] at z1
      have : delta g / 2 * n = g^4/1000 * n / 2 := by unfold delta; ring
      rw [this]
      linarith
    · have : (((edges z.2 U V).filter fun p => rho A i p ≤ 3 * eta g).card : ℝ) +
          ((edges z.2 U V).filter fun p => rho A i (mate z.2 p) ≤ 3 * eta g).card <
          (edges z.2 U V).card := by
        rw [ha] at z2
        linarith
      exact_mod_cast this
  calc
    μ.pr (fun z => ¬ Partnered g n z.2 U V i) ≤
        μ.pr (fun z => ¬ D.Zipped z) + (μ.pr (fun z => D.score hUV φ z.1 ≤ Eφ - a) +
          μ.pr (fun z => Eψ + a ≤ D.score hUV ψ z.1)) := by
      simp only [Law.pr_ind]
      rw [← Law.E_add,← Law.E_add]
      refine Law.E_mono _ fun z => ?_
      by_cases q : Partnered g n z.2 U V i
      · rw [ind_false (not_not.mpr q)]
        exact add_nonneg (ind_nonneg _) (add_nonneg (ind_nonneg _) (ind_nonneg _))
      · rw [ind_true q]
        by_cases z0 : D.Zipped z
        · by_cases z1 : D.score hUV φ z.1 ≤ Eφ - a
          · rw [ind_true z1]
            linarith [ind_nonneg (¬ D.Zipped z),ind_nonneg (Eψ + a ≤ D.score hUV ψ z.1)]
          · by_cases z2 : Eψ + a ≤ D.score hUV ψ z.1
            · rw [ind_true z2]
              linarith [ind_nonneg (¬ D.Zipped z),ind_nonneg (D.score hUV φ z.1 ≤ Eφ - a)]
            · exact absurd (main z z0 z1 z2) q
        · rw [ind_true z0]
          linarith [ind_nonneg (D.score hUV φ z.1 ≤ Eφ - a),
            ind_nonneg (Eψ + a ≤ D.score hUV ψ z.1)]
    _ ≤ 0 + (Real.exp (-(d:ℝ)) + Real.exp (-(d:ℝ))) := by
      rw [lift (fun z => D.score hUV φ z ≤ Eφ - a),lift (fun z => Eψ + a ≤ D.score hUV ψ z)]
      exact add_le_add m2 (add_le_add tφ tψ)
    _ = _ := by ring

/-- All statements about one column, with an explicit exponential error. -/
theorem column_board {k L : ℕ} {g : ℝ} (S : Sizes (d:ℝ) k L g)
    (hL : ∀ U : Word s d, Fintype.card {V // Near U V} = L)
    (half : ∀ U z, IsSign z → |((signed A cell U x z).card : ℝ) - k/2| ≤ k/(d:ℝ)^25)
    (one : ∀ U V i, fraction (signed A cell U x 1) (ball A i (3 * eta g)) +
      fraction (signed A cell V x (-1)) (ball A i (3 * eta g)) ≤ 1 - g^2/2)
    (two : ∀ U V i p, let S := ball A i (3 * eta g) ∪ ball A p (2 * eta g)
      fraction (signed A cell U x 1) S + fraction (signed A cell V x (-1)) S ≤ 2 - g^2)
    (w : Fin r → Fin r → ℝ)
    (support : ∀ i j, ¬(A i x = 1 ∧ A j x = -1 ∧ Near (cell i) (cell j)) → w i j = 0)
    (close : ∀ i j, A i x = 1 → A j x = -1 → Near (cell i) (cell j) →
      |w i j - 2/((k*L : ℕ):ℝ)| ≤ 2/((k*L : ℕ):ℝ)/(d:ℝ)^10)
    (row : ∀ i, A i x = 1 → ∑ j, w i j = 1) (col : ∀ j, A j x = -1 → ∑ i, w i j = 1) :
    ∃ ν : Law (Pairing A cell x),
      (∀ i j, ν.E (fun e => ind (e i = j)) = w i.val j.val) ∧
      ν.pr (fun e => ¬ ∀ i, A i x = 1 → Near (cell i) (cell (mate e i))) ≤ 0 ∧
      (∀ i i' j j', i ≠ i' → j ≠ j' → Near i.1 j.1 → Near i'.1 j'.1 →
        1/(((k*L : ℕ):ℝ))^2 ≤ ν.pr (fun e => e i = j ∧ e i' = j')) ∧
      ∀ U V, Near U V → ∀ i,
        ν.pr (fun e => ¬ Partnered g (slots d k L) e U V i) ≤ 2 * Real.exp (-(d:ℝ)) := by
  have s1 : IsSign 1 := Or.inl rfl
  have s2 : IsSign (-1) := Or.inr rfl
  have halfS (U z) (hz : IsSign z) :
      |(Fintype.card (Side A cell x z U) : ℝ) - k/2| ≤ k/(d:ℝ)^25 := by
    rw [side_card]; exact half U z hz
  obtain ⟨D,T,rL⟩ := column_slots (x := x) S hL half w support close row col
  obtain ⟨μ,m1,m2,m3,m4⟩ := Slots.column T
  have prS (Q : Pairing A cell x → Prop) : μ.snd.pr Q = μ.pr fun z => Q z.2 := by
    unfold Law.pr; rw [Law.E_snd]
  refine ⟨μ.snd,?_,?_,?_,?_⟩
  · intro i j
    rw [Law.E_snd]
    exact m1 i j
  · let bad : Row A cell x 1 × Row A cell x (-1) → Pairing A cell x → Prop := fun q e =>
      e q.1 = q.2 ∧ ¬ Near q.1.1 q.2.1
    refine (μ.snd.pr_mono (t := fun e => ∃ q, bad q e) ?_).trans ((μ.snd.pr_exists bad).trans ?_)
    · intro e he
      push Not at he
      obtain ⟨i,hi,hn⟩ := he
      refine ⟨(Row.mk cell i hi,e (Row.mk cell i hi)),rfl,?_⟩
      intro q
      apply hn
      have : mate e i = Row.val (e (Row.mk cell i hi)) := mate_pos e (Row.mk cell i hi)
      rw [this,Row.cell_eq (e (Row.mk cell i hi))]
      exact q
    · refine sum_nonpos fun q _ => ?_
      by_cases hq : Near q.1.1 q.2.1
      · simp only [bad,hq,not_true_eq_false,and_false]
        rw [Law.pr_ind]
        simp [Law.E_const]
      · refine (μ.snd.pr_mono (t := fun e => e q.1 = q.2) fun e he => he.1).trans ?_
        rw [Law.pr_ind,Law.E_snd,m1]
        exact (T.far _ _ hq).le
  · intro i i' j j' hi hj hn hn'
    rw [prS]
    refine le_trans ?_ (m4 i i' j j' hi hj hn hn')
    rw [Nat.cast_mul]
    exact S.pair_lower (halfS _ 1 s1) (halfS _ 1 s1) (halfS _ (-1) s2) (halfS _ (-1) s2)
  · intro U V hUV i
    rw [prS]
    exact column_partners S half one two rfl D T rL μ m2 m3 hUV i

end BrualdiShen.Sampling
