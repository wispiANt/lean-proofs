module

public import Shen.Structure.Sampling.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

namespace BrualdiShen.Sampling
open Finset Equiv
open scoped Classical

/-! One column. The populations α U and β V carry n slots for each nearby
cell. Uniform permutations zip the slots. One Birkhoff draw matches the
rest and restores the prescribed mean exactly. -/

universe u
variable {H H' : Type} [Fintype H] [Fintype H'] {α : H → Type} {β : H' → Type}
  [∀ U, Fintype (α U)] [∀ V, Fintype (β V)] {near : H → H' → Prop} {n : ℕ}

theorem sum_near (R : H' → Prop) (F : ∀ V, R V → ℝ) :
    ∑ V, (if h : R V then F V h else 0) = ∑ v : {V // R V}, F v.1 v.2 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (p := R) (fun V => if h : R V then F V h else 0)]
  have z : ∑ v : {V // ¬ R V}, (if h : R v.1 then F v.1 h else 0) = 0 :=
    sum_eq_zero fun v _ => by simp [v.2]
  rw [z,add_zero]
  exact sum_congr rfl fun v _ => by simp [v.2]

theorem sum_pick {α : Type*} [Fintype α] (x : α) : ∑ j, ind (x = j) = 1 := by
  rw [sum_eq_single x (fun j _ h => ind_false (Ne.symm h)) (fun h => absurd (mem_univ x) h)]
  exact ind_true rfl

structure Slots (α : H → Type) (β : H' → Type) [∀ U, Fintype (α U)] [∀ V, Fintype (β V)]
    (near : H → H' → Prop) (n : ℕ) where
  f : ∀ U, ({V // near U V} × Fin n) ↪ α U
  g : ∀ V, ({U // near U V} × Fin n) ↪ β V

namespace Slots
variable (D : Slots α β near n)

def flip : Slots β α (fun V U => near U V) n := ⟨D.g,D.f⟩

/-- Positions left for the correcting draw. -/
def rest (U : H) : Finset (α U) := (univ.map (D.f U))ᶜ

theorem rest_card (U : H) :
    ((D.rest U).card : ℝ) = Fintype.card (α U) - Fintype.card {V // near U V} * n := by
  rw [rest,card_compl,Nat.cast_sub (card_le_univ _),card_map,card_univ,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_mul]

abbrev Left (α : H → Type) := ∀ U, Perm (α U)

def nice (σ : Left α) (τ : Left β) (i : Σ U, α U) (j : Σ V, β V) : ℝ :=
  if h : near i.1 j.1 then ∑ a, ind (σ i.1 (D.f i.1 (⟨j.1,h⟩,a)) = i.2) *
    ind (τ j.1 (D.g j.1 (⟨i.1,h⟩,a)) = j.2) else 0

variable (α β near n) in
def residual (w : (Σ U, α U) → (Σ V, β V) → ℝ) (i : Σ U, α U) (j : Σ V, β V) : ℝ :=
  w i j - if near i.1 j.1 then
    (n:ℝ) / ((Fintype.card (α i.1) : ℝ) * Fintype.card (β j.1)) else 0

variable (w : (Σ U, α U) → (Σ V, β V) → ℝ)

def extra (σ : Left α) (τ : Left β) (i : Σ U, α U) (j : Σ V, β V) : ℝ :=
  ∑ i' : α i.1, ∑ j' : β j.1, ker (shift (D.rest i.1) (σ i.1)) i.2 i' *
    ker (shift (D.flip.rest j.1) (τ j.1)) j.2 j' * residual α β near n w ⟨i.1,i'⟩ ⟨j.1,j'⟩

def matrix (σ : Left α) (τ : Left β) (i : Σ U, α U) (j : Σ V, β V) : ℝ :=
  D.nice σ τ i j + D.extra w σ τ i j

theorem flip_matrix (σ : Left α) (τ : Left β) (i : Σ U, α U) (j : Σ V, β V) :
    D.flip.matrix (fun j i => w i j) τ σ j i = D.matrix w σ τ i j := by
  unfold matrix nice extra residual
  congr 1
  · by_cases h : near i.1 j.1
    · simp only [h,↓reduceDIte,flip]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    · simp only [h,↓reduceDIte]
  · rw [sum_comm]
    refine sum_congr rfl fun i' _ => sum_congr rfl fun j' _ => ?_
    dsimp only
    rw [mul_comm (Fintype.card (β j.1) : ℝ),mul_comm (ker _ j.2 j')]
    rfl

/-- Hypotheses on the target weights for one column. -/
structure Target (w : (Σ U, α U) → (Σ V, β V) → ℝ) : Prop where
  row : ∀ i, ∑ j, w i j = 1
  col : ∀ j, ∑ i, w i j = 1
  far : ∀ i j, ¬ near i.1 j.1 → w i j = 0
  left : ∀ U, 2 ≤ (D.rest U).card
  right : ∀ V, 2 ≤ (D.flip.rest V).card
  close : ∀ U V, near U V → ∃ c b : ℝ, 25 * b ≤ c ∧
    ∀ i j, |residual α β near n w ⟨U,i⟩ ⟨V,j⟩ - c| ≤ b

variable {D w}

theorem Target.flip (T : D.Target w) : D.flip.Target (fun j i => w i j) where
  row := T.col
  col := T.row
  far _ _ h := T.far _ _ h
  left := T.right
  right := T.left
  close V U h := by
    obtain ⟨c,b,hb,hc⟩ := T.close U V h
    refine ⟨c,b,hb,fun j i => ?_⟩
    have := hc i j
    unfold residual at *
    dsimp only at *
    rwa [mul_comm (Fintype.card (β V) : ℝ)]

theorem Target.pos (T : D.Target w) (U : H) : (0:ℝ) < Fintype.card (α U) := by
  have := T.left U
  have h := card_le_univ (D.rest U)
  exact_mod_cast (show 0 < Fintype.card (α U) by omega)

theorem nice_nonneg (σ : Left α) (τ : Left β) (i j) : 0 ≤ D.nice σ τ i j := by
  unfold nice
  split
  · exact sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)
  · exact le_rfl

theorem nice_row (σ : Left α) (τ : Left β) (i) :
    ∑ j, D.nice σ τ i j = 1 - ind (i.2 ∈ shift (D.rest i.1) (σ i.1)) := by
  rw [Fintype.sum_sigma]
  have h1 (V : H') : ∑ j : β V, D.nice σ τ i ⟨V,j⟩ =
      if h : near i.1 V then ∑ a, ind (σ i.1 (D.f i.1 (⟨V,h⟩,a)) = i.2) else 0 := by
    by_cases h : near i.1 V
    · have e (j : β V) : D.nice σ τ i ⟨V,j⟩ = ∑ a, ind (σ i.1 (D.f i.1 (⟨V,h⟩,a)) = i.2) *
          ind (τ V (D.g V (⟨i.1,h⟩,a)) = j) := dif_pos h
      rw [dif_pos h,sum_congr rfl fun j _ => e j,sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [← mul_sum,sum_pick,mul_one]
    · have e (j : β V) : D.nice σ τ i ⟨V,j⟩ = 0 := dif_neg h
      rw [dif_neg h]
      exact sum_eq_zero fun j _ => e j
  simp only [h1]
  rw [sum_near (fun V => near i.1 V) (fun V h => ∑ a, ind (σ i.1 (D.f i.1 (⟨V,h⟩,a)) = i.2)),
    ← Fintype.sum_prod_type (fun z : {V // near i.1 V} × Fin n => ind (σ i.1 (D.f i.1 z) = i.2))]
  have h2 : ∑ z, ind (σ i.1 (D.f i.1 z) = i.2) =
      ind (i.2 ∈ shift (univ.map (D.f i.1)) (σ i.1)) := by
    rw [ind_shift,sum_map]
  rw [h2]
  have h3 : i.2 ∈ shift (D.rest i.1) (σ i.1) ↔ ¬ i.2 ∈ shift (univ.map (D.f i.1)) (σ i.1) := by
    simp only [shift,rest,mem_map_equiv,mem_compl]
  by_cases h : i.2 ∈ shift (univ.map (D.f i.1)) (σ i.1)
  · rw [ind_true h,ind_false (by rw [h3]; exact not_not.mpr h),sub_zero]
  · rw [ind_false h,ind_true (h3.mpr h),sub_self]

theorem residual_row (T : D.Target w) (i) :
    ∑ j, residual α β near n w i j = ((D.rest i.1).card : ℝ) / Fintype.card (α i.1) := by
  have hp := T.pos i.1
  unfold residual
  rw [sum_sub_distrib,T.row,Fintype.sum_sigma]
  have h (V : H') : ∑ _j : β V, (if near i.1 V then
      (n:ℝ) / ((Fintype.card (α i.1) : ℝ) * Fintype.card (β V)) else 0) =
      if _h : near i.1 V then (n:ℝ) / Fintype.card (α i.1) else 0 := by
    have hq := T.flip.pos V
    rw [sum_const,card_univ,nsmul_eq_mul]
    split
    · field_simp
    · simp
  simp only [h]
  rw [sum_near (fun V => near i.1 V) (fun _ _ => (n:ℝ) / Fintype.card (α i.1)),sum_const,
    card_univ,nsmul_eq_mul,rest_card]
  field_simp

theorem extra_row (T : D.Target w) (σ : Left α) (τ : Left β) (i) :
    ∑ j, D.extra w σ τ i j = ind (i.2 ∈ shift (D.rest i.1) (σ i.1)) := by
  have hp := T.pos i.1
  rw [Fintype.sum_sigma]
  have h1 (V : H') : ∑ j : β V, D.extra w σ τ i ⟨V,j⟩ =
      ∑ i' : α i.1, ker (shift (D.rest i.1) (σ i.1)) i.2 i' *
        ∑ j' : β V, residual α β near n w ⟨i.1,i'⟩ ⟨V,j'⟩ := by
    unfold extra
    dsimp only
    rw [sum_comm]
    refine sum_congr rfl fun i' _ => ?_
    change ∑ x : β V, ∑ j' : β V, ker (shift (D.rest i.1) (σ i.1)) i.2 i' *
      ker (shift (D.flip.rest V) (τ V)) x j' * residual α β near n w ⟨i.1,i'⟩ ⟨V,j'⟩ = _
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun j' _ => ?_
    have := ker_col (shift (D.flip.rest V) (τ V))
      (by rw [shift_card]; have := T.right V; omega) j'
    rw [← sum_mul,← mul_sum,this,mul_one]
  simp only [h1]
  rw [sum_comm]
  have h2 (i' : α i.1) : ∑ V, ker (shift (D.rest i.1) (σ i.1)) i.2 i' *
        ∑ j' : β V, residual α β near n w ⟨i.1,i'⟩ ⟨V,j'⟩ =
      ker (shift (D.rest i.1) (σ i.1)) i.2 i' *
        (((D.rest i.1).card : ℝ) / Fintype.card (α i.1)) := by
    rw [← mul_sum,← Fintype.sum_sigma (fun j : Σ V, β V => residual α β near n w ⟨i.1,i'⟩ j),
      residual_row T ⟨i.1,i'⟩]
  simp only [h2]
  have hs := T.left i.1
  have hs' : ((D.rest i.1).card : ℝ) ≠ 0 := by exact_mod_cast (show (D.rest i.1).card ≠ 0 by omega)
  rw [← sum_mul,ker_row _ _ (by rw [shift_card]; omega),shift_card]
  field_simp

theorem matrix_row (T : D.Target w) (σ : Left α) (τ : Left β) (i) :
    ∑ j, D.matrix w σ τ i j = 1 := by
  simp only [matrix,sum_add_distrib,nice_row,extra_row T]
  ring

theorem matrix_col (T : D.Target w) (σ : Left α) (τ : Left β) (j) :
    ∑ i, D.matrix w σ τ i j = 1 := by
  rw [← matrix_row T.flip τ σ j]
  exact sum_congr rfl fun i _ => (D.flip_matrix w σ τ i j).symm

theorem extra_nonneg (T : D.Target w) (σ : Left α) (τ : Left β) (i j) :
    0 ≤ D.extra w σ τ i j := by
  by_cases h : near i.1 j.1
  · obtain ⟨c,b,hb,hc⟩ := T.close _ _ h
    set S := shift (D.rest i.1) (σ i.1) with hS
    set S' := shift (D.flip.rest j.1) (τ j.1) with hS'
    have s2 : 2 ≤ S.card := by rw [hS,shift_card]; exact T.left _
    have s2' : 2 ≤ S'.card := by rw [hS',shift_card]; exact T.right _
    have hp := T.pos i.1
    have hq := T.flip.pos j.1
    by_cases hi : i.2 ∈ S
    · by_cases hj : j.2 ∈ S'
      · set x := (Fintype.card (α i.1) : ℝ) / S.card with hx
        set y := (Fintype.card (β j.1) : ℝ) / S'.card with hy
        have sp : (0:ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
        have sp' : (0:ℝ) < S'.card := by exact_mod_cast (show 0 < S'.card by omega)
        have hx0 : 0 ≤ x := by positivity
        have hy0 : 0 ≤ y := by positivity
        have split : D.extra w σ τ i j = c * (x * y) + ∑ i', ∑ j', ker S i.2 i' * ker S' j.2 j' *
            (residual α β near n w ⟨i.1,i'⟩ ⟨j.1,j'⟩ - c) := by
          have e : c * (x * y) = ∑ i', ∑ j', ker S i.2 i' * ker S' j.2 j' * c := by
            simp only [← sum_mul,← mul_sum]
            rw [ker_row S _ (by omega),ker_row S' _ (by omega),ind_true hi,ind_true hj]
            ring
          rw [e,← sum_add_distrib]
          refine sum_congr rfl fun i' _ => ?_
          rw [← sum_add_distrib]
          exact sum_congr rfl fun j' _ => by ring
        have hb0 : 0 ≤ b := by
          have : Nonempty (α i.1) := ⟨i.2⟩
          exact (abs_nonneg _).trans (hc i.2 j.2)
        have bound : |∑ i', ∑ j', ker S i.2 i' * ker S' j.2 j' *
            (residual α β near n w ⟨i.1,i'⟩ ⟨j.1,j'⟩ - c)| ≤ (5*x) * (5*y) * b := by
          calc
            _ ≤ ∑ i', ∑ j', |ker S i.2 i'| * |ker S' j.2 j'| * b := by
              refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i' _ =>
                (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j' _ => ?_))
              rw [abs_mul,abs_mul]
              exact mul_le_mul_of_nonneg_left (hc _ _) (by positivity)
            _ = (∑ i', |ker S i.2 i'|) * (∑ j', |ker S' j.2 j'|) * b := by
              simp only [← sum_mul,← mul_sum]
            _ ≤ _ := by
              refine mul_le_mul_of_nonneg_right ?_ hb0
              exact mul_le_mul (ker_abs S s2 _) (ker_abs S' s2' _)
                (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
        rw [split]
        have := (abs_le.mp bound).1
        have := mul_le_mul_of_nonneg_right hb (mul_nonneg hx0 hy0)
        linarith
      · apply le_of_eq
        symm
        unfold extra
        exact sum_eq_zero fun i' _ => sum_eq_zero fun j' _ => by
          have : ker S' j.2 j' = 0 := by unfold ker; rw [ind_false hj,zero_mul]
          rw [← hS',this]; ring
    · apply le_of_eq
      symm
      unfold extra
      exact sum_eq_zero fun i' _ => sum_eq_zero fun j' _ => by
        have : ker S i.2 i' = 0 := by unfold ker; rw [ind_false hi,zero_mul]
        rw [← hS,this]; ring
  · apply le_of_eq
    symm
    unfold extra
    exact sum_eq_zero fun i' _ => sum_eq_zero fun j' _ => by
      have z : residual α β near n w ⟨i.1,i'⟩ ⟨j.1,j'⟩ = 0 := by
        unfold residual
        rw [T.far _ _ (by exact h)]
        simp [h]
      rw [z,mul_zero]

theorem matrix_nonneg (T : D.Target w) (σ : Left α) (τ : Left β) (i j) :
    0 ≤ D.matrix w σ τ i j := add_nonneg (nice_nonneg σ τ i j) (extra_nonneg T σ τ i j)

/-- Independent uniform permutations in every cell and sign. -/
def base (α : H → Type) (β : H' → Type) [∀ U, Fintype (α U)] [∀ V, Fintype (β V)] :
    Law (Left α × Left β) :=
  (Law.pi fun U => Law.unif (Perm (α U))).bind fun _ => Law.pi fun V => Law.unif (Perm (β V))

theorem base_E (F : Left α × Left β → ℝ) : (base α β).E F =
    (Law.pi fun U => Law.unif (Perm (α U))).E fun σ =>
      (Law.pi fun V => Law.unif (Perm (β V))).E fun τ => F (σ,τ) := Law.E_bind _ _ _

theorem base_mul (F : Left α → ℝ) (G : Left β → ℝ) :
    (base α β).E (fun z => F z.1 * G z.2) =
      (Law.pi fun U => Law.unif (Perm (α U))).E F *
      (Law.pi fun V => Law.unif (Perm (β V))).E G := by
  rw [base_E]
  simp only [Law.E_mul,Law.E_mul_right]

theorem matrix_mean (T : D.Target w) (i j) :
    (base α β).E (fun z => D.matrix w z.1 z.2 i j) = w i j := by
  have h1 : (base α β).E (fun z => D.nice z.1 z.2 i j) = if near i.1 j.1 then
      (n:ℝ) / ((Fintype.card (α i.1) : ℝ) * Fintype.card (β j.1)) else 0 := by
    unfold nice
    by_cases h : near i.1 j.1
    · simp only [h,↓reduceDIte,↓reduceIte]
      rw [Law.E_sum]
      have s (a : Fin n) : (base α β).E (fun z => ind (z.1 i.1 (D.f i.1 (⟨j.1,h⟩,a)) = i.2) *
          ind (z.2 j.1 (D.g j.1 (⟨i.1,h⟩,a)) = j.2)) =
          1 / (Fintype.card (α i.1) : ℝ) * (1 / (Fintype.card (β j.1) : ℝ)) := by
        rw [base_mul (fun σ : Left α => ind (σ i.1 (D.f i.1 (⟨j.1,h⟩,a)) = i.2))
          (fun τ : Left β => ind (τ j.1 (D.g j.1 (⟨i.1,h⟩,a)) = j.2)),
          Law.E_pi_one (fun U => Law.unif (Perm (α U))) i.1
            (fun σ => ind (σ (D.f i.1 (⟨j.1,h⟩,a)) = i.2)),
          Law.E_pi_one (fun V => Law.unif (Perm (β V))) j.1
            (fun τ => ind (τ (D.g j.1 (⟨i.1,h⟩,a)) = j.2)),Law.perm_one,Law.perm_one]
      simp only [s,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [one_div_mul_one_div,mul_one_div]
    · simp only [h,↓reduceDIte,↓reduceIte,Law.E_const]
  have h2 : (base α β).E (fun z => D.extra w z.1 z.2 i j) = residual α β near n w i j := by
    unfold extra
    rw [Law.E_sum]
    simp only [Law.E_sum,Law.E_mul_right]
    have s (i' : α i.1) (j' : β j.1) : (base α β).E (fun z =>
        ker (shift (D.rest i.1) (z.1 i.1)) i.2 i' * ker (shift (D.flip.rest j.1) (z.2 j.1)) j.2 j') =
        ind (i.2 = i') * ind (j.2 = j') := by
      rw [base_mul (fun σ : Left α => ker (shift (D.rest i.1) (σ i.1)) i.2 i')
          (fun τ : Left β => ker (shift (D.flip.rest j.1) (τ j.1)) j.2 j'),
          Law.E_pi_one (fun U => Law.unif (Perm (α U))) i.1
            (fun σ => ker (shift (D.rest i.1) σ) i.2 i'),
          Law.E_pi_one (fun V => Law.unif (Perm (β V))) j.1
            (fun τ => ker (shift (D.flip.rest j.1) τ) j.2 j'),
          ker_mean _ (T.left _),ker_mean _ (T.right _)]
    simp only [s]
    rw [sum_eq_single i.2,sum_eq_single j.2]
    · simp
    · intro j' _ h; rw [ind_false h.symm]; ring
    · simp
    · intro i' _ h; rw [ind_false h.symm]; simp
    · simp
  unfold matrix
  rw [Law.E_add,h1,h2]
  unfold residual
  ring

end Slots
end BrualdiShen.Sampling
