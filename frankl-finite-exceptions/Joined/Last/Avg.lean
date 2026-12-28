module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic
public import Joined.Last.Defs

@[expose] public section

/-! Averages over the permutations that keep `[m]`; uniform sets of a given rank; chains. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {n m d : ℕ}

theorem mem_sides {σ : Equiv.Perm (Fin n)} : σ ∈ sides n m ↔ ∀ x, (σ x).val < m ↔ x.val < m := Iff.rfl

@[simp] theorem mem_inside {x : Fin n} : x ∈ inside n m ↔ x.val < m := by simp [inside]

theorem card_inside (h : m ≤ n) : (inside n m).card = m := by
  have : inside n m = (univ : Finset (Fin m)).map (Fin.castLEEmb h) := by
    ext x; simp only [mem_inside, mem_map, mem_univ, true_and, Fin.castLEEmb_apply]
    exact ⟨fun h => ⟨⟨x.val, h⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.2⟩
  rw [this, card_map, card_univ, Fintype.card_fin]

theorem card_outside (h : m ≤ n) : ((inside n m)ᶜ).card = n - m := by
  rw [card_compl, card_inside h, Fintype.card_fin]

/-- the average over the permutations that keep `[m]` -/
noncomputable def avg (n m : ℕ) (f : Equiv.Perm (Fin n) → ℝ) : ℝ := (∑ σ : sides n m, f σ.1) / Fintype.card (sides n m)

theorem avg_eq (f : Equiv.Perm (Fin n) → ℝ) : avg n m f = 𝔼 σ : sides n m, f σ.1 := (Fintype.expect_eq_sum_div_card _).symm

theorem avg_mul_right {π : Equiv.Perm (Fin n)} (hπ : π ∈ sides n m) (f : Equiv.Perm (Fin n) → ℝ) :
    avg n m (fun σ => f (σ * π)) = avg n m f := by
  simp only [avg_eq]; exact Fintype.expect_equiv (Equiv.mulRight (⟨π, hπ⟩ : sides n m)) _ _ fun _ => rfl

theorem avg_mul_left {π : Equiv.Perm (Fin n)} (hπ : π ∈ sides n m) (f : Equiv.Perm (Fin n) → ℝ) :
    avg n m (fun σ => f (π * σ)) = avg n m f := by
  simp only [avg_eq]; exact Fintype.expect_equiv (Equiv.mulLeft (⟨π, hπ⟩ : sides n m)) _ _ fun _ => rfl

theorem avg_mono {f g : Equiv.Perm (Fin n) → ℝ} (h : ∀ σ ∈ sides n m, f σ ≤ g σ) : avg n m f ≤ avg n m g := by
  simp only [avg_eq]; exact expect_le_expect fun σ _ => h _ σ.2

theorem avg_congr {f g : Equiv.Perm (Fin n) → ℝ} (h : ∀ σ ∈ sides n m, f σ = g σ) : avg n m f = avg n m g := by
  simp only [avg_eq]; exact expect_congr rfl fun σ _ => h _ σ.2

@[simp] theorem avg_const (c : ℝ) : avg n m (fun _ => c) = c := by
  simp only [avg_eq]; exact Fintype.expect_const c

theorem avg_nonneg {f : Equiv.Perm (Fin n) → ℝ} (h : ∀ σ ∈ sides n m, 0 ≤ f σ) : 0 ≤ avg n m f := by
  simp only [avg_eq]; exact expect_nonneg fun σ _ => h _ σ.2

theorem avg_add (f g : Equiv.Perm (Fin n) → ℝ) : avg n m (fun σ => f σ + g σ) = avg n m f + avg n m g := by
  simp only [avg_eq]; exact expect_add_distrib _ _ _

theorem avg_sub (f g : Equiv.Perm (Fin n) → ℝ) : avg n m (fun σ => f σ - g σ) = avg n m f - avg n m g := by
  simp only [avg_eq]; exact expect_sub_distrib _ _ _

theorem avg_mul (c : ℝ) (f : Equiv.Perm (Fin n) → ℝ) : avg n m (fun σ => c * f σ) = c * avg n m f := by
  simp only [avg_eq]; exact (mul_expect _ _ _).symm

theorem avg_sum {ι : Type*} (s : Finset ι) (f : ι → Equiv.Perm (Fin n) → ℝ) :
    avg n m (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, avg n m (f i) := by
  simp only [avg_eq]; exact expect_sum_comm _ _ _

theorem avg_comm {κ : Type*} (s : Finset κ) (f : κ → Equiv.Perm (Fin n) → ℝ) :
    avg n m (fun σ => 𝔼 i ∈ s, f i σ) = 𝔼 i ∈ s, avg n m (f i) := by
  simp only [avg_eq]; exact expect_comm _ _ _

theorem avg_avg (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℝ) :
    avg n m (fun σ => avg n m fun π => f σ π) = avg n m (fun π => avg n m fun σ => f σ π) := by
  simp only [avg_eq]; exact expect_comm _ _ _

/-- Cauchy–Schwarz -/
theorem avg_mul_sq_le (f g : Equiv.Perm (Fin n) → ℝ) :
    avg n m (fun σ => f σ * g σ) ^ 2 ≤ avg n m (fun σ => f σ ^ 2) * avg n m (fun σ => g σ ^ 2) := by
  simp only [avg_eq]
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_pow,
    div_mul_div_comm, ← sq]
  gcongr
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem avg_sq_le (f : Equiv.Perm (Fin n) → ℝ) : avg n m f ^ 2 ≤ avg n m (fun σ => f σ ^ 2) := by
  have := avg_mul_sq_le (m := m) f (fun _ => 1)
  simpa using this

/-! ## Orbits -/

/-- a uniform permutation takes a point of an orbit to a uniform point of the orbit -/
theorem avg_orbit {α : Type*} [MulAction (Equiv.Perm (Fin n)) α] {O : Finset α} {a : α}
    (hO : ∀ σ ∈ sides n m, ∀ b ∈ O, σ • b ∈ O) (ha : a ∈ O) (ht : ∀ b ∈ O, ∃ π ∈ sides n m, π • a = b) (f : α → ℝ) :
    avg n m (fun σ => f (σ • a)) = 𝔼 b ∈ O, f b := by
  have h1 : ∀ b ∈ O, avg n m (fun σ => f (σ • b)) = avg n m (fun σ => f (σ • a)) := fun b hb => by
    obtain ⟨π, hπ, rfl⟩ := ht b hb
    rw [← avg_mul_right hπ (fun σ => f (σ • a))]; simp only [mul_smul]
  have h2 : ∀ σ ∈ sides n m, (𝔼 b ∈ O, f (σ • b)) = 𝔼 b ∈ O, f b := fun σ hσ =>
    expect_bij' (fun b _ => σ • b) (fun b _ => σ⁻¹ • b) (fun b hb => hO σ hσ b hb)
      (fun b hb => hO _ ((sides n m).inv_mem hσ) b hb) (fun b _ => inv_smul_smul σ b) (fun b _ => smul_inv_smul σ b)
      (fun _ _ => rfl)
  calc _ = 𝔼 b ∈ O, avg n m (fun σ => f (σ • b)) := by
        rw [expect_congr rfl h1, expect_const ⟨a, ha⟩]
    _ = avg n m (fun σ => 𝔼 b ∈ O, f (σ • b)) := (avg_comm _ _).symm
    _ = avg n m (fun _ => 𝔼 b ∈ O, f b) := avg_congr h2
    _ = _ := avg_const _

/-- two colourings with classes of equal sizes differ by a permutation -/
theorem exists_perm {κ : Type*} [DecidableEq κ] (c c' : Fin n → κ)
    (h : ∀ i, (univ.filter fun x => c x = i).card = (univ.filter fun x => c' x = i).card) :
    ∃ π : Equiv.Perm (Fin n), ∀ x, c' (π x) = c x := by
  have e : ∀ i, Nonempty ({x // c x = i} ≃ {x // c' x = i}) := fun i =>
    Fintype.card_eq.mp (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact h i)
  exact ⟨Equiv.ofFiberEquiv fun i => (e i).some, fun x => Equiv.ofFiberEquiv_map _ x⟩

theorem smul_eq {σ : Equiv.Perm (Fin n)} {X : Finset (Fin n)} : σ • X = X.image σ := rfl

theorem mem_smul' {σ : Equiv.Perm (Fin n)} {X : Finset (Fin n)} {x : Fin n} : σ x ∈ σ • X ↔ x ∈ X := by
  rw [smul_eq, mem_image]; exact ⟨fun ⟨y, h, e⟩ => σ.injective e ▸ h, fun h => ⟨x, h, rfl⟩⟩

theorem mem_smul_iff {σ : Equiv.Perm (Fin n)} {X : Finset (Fin n)} {x : Fin n} : x ∈ σ • X ↔ σ⁻¹ x ∈ X := by
  conv_lhs => rw [← show σ (σ⁻¹ x) = x from σ.apply_symm_apply x]
  exact mem_smul'

theorem card_smul' (σ : Equiv.Perm (Fin n)) (X : Finset (Fin n)) : (σ • X).card = X.card :=
  card_image_of_injective _ σ.injective

theorem smul_inside {σ : Equiv.Perm (Fin n)} (h : σ ∈ sides n m) : σ • inside n m = inside n m := by
  ext x; rw [mem_smul_iff, mem_inside, mem_inside]; exact (sides n m).inv_mem h x

theorem smul_inter' (σ : Equiv.Perm (Fin n)) (X Y : Finset (Fin n)) : σ • (X ∩ Y) = σ • X ∩ σ • Y :=
  image_inter _ _ σ.injective

theorem smul_inter_inside {σ : Equiv.Perm (Fin n)} (h : σ ∈ sides n m) (X : Finset (Fin n)) :
    σ • X ∩ inside n m = σ • (X ∩ inside n m) := by
  rw [smul_inter', smul_inside h]

/-! ## Uniform sets of a given rank -/

/-- the `d`-sets of rank `a` -/
def slice (n m d a : ℕ) : Finset (Finset (Fin n)) := univ.filter fun X => X.card = d ∧ (X ∩ inside n m).card = a

theorem mem_slice {a : ℕ} {X : Finset (Fin n)} : X ∈ slice n m d a ↔ X.card = d ∧ (X ∩ inside n m).card = a := by
  simp [slice]

theorem card_sdiff_inside {a : ℕ} {X : Finset (Fin n)} (h : X ∈ slice n m d a) : (X \ inside n m).card = d - a := by
  obtain ⟨h1, h2⟩ := mem_slice.mp h
  have := card_sdiff_add_card_inter X (inside n m); omega

theorem slice_trans {a : ℕ} {X Y : Finset (Fin n)} (hX : X ∈ slice n m d a) (hY : Y ∈ slice n m d a) :
    ∃ π ∈ sides n m, π • X = Y := by
  classical
  obtain ⟨π, hπ⟩ := exists_perm (κ := Prop × Prop) (fun x => (x.val < m, x ∈ X)) (fun x => (x.val < m, x ∈ Y)) (by
    have key : ∀ (Z : Finset (Fin n)), Z ∈ slice n m d a → ∀ i : Prop × Prop,
        (univ.filter fun x : Fin n => ((x.val < m, x ∈ Z) : Prop × Prop) = i).card =
          if i.1 then (if i.2 then a else (inside n m).card - a) else
            (if i.2 then d - a else ((inside n m)ᶜ).card - (d - a)) := by
      intro Z hZ i
      obtain ⟨p, q⟩ := i
      have h1 := (mem_slice.mp hZ).2
      have h2 := card_sdiff_inside hZ
      have h3 := card_sdiff_add_card_inter (inside n m) Z
      have h4 := card_sdiff_add_card_inter (inside n m)ᶜ Z
      rw [inter_comm] at h3 h4
      have h5 : Z ∩ (inside n m)ᶜ = Z \ inside n m := by ext; simp
      rw [h5] at h4
      by_cases hp : p <;> by_cases hq : q <;> simp only [Prod.mk.injEq, eq_iff_iff, hp, hq, iff_true, iff_false, ite_true,
        ite_false]
      · rw [← h1]; congr 1; ext x; simp [and_comm]
      · rw [← h1, ← h3, Nat.add_sub_cancel]; congr 1; ext x; simp
      · rw [← h2]; congr 1; ext x; simp [and_comm]
      · rw [← h2, ← h4, Nat.add_sub_cancel]; congr 1; ext x; simp
    intro i; rw [key X hX, key Y hY])
  refine ⟨π, fun x => ?_, ?_⟩
  · have := congrArg Prod.fst (hπ x); simpa using this
  · ext x
    obtain ⟨y, rfl⟩ := π.surjective x
    have := congrArg Prod.snd (hπ y)
    rw [mem_smul']; simpa using this.symm

theorem smul_slice {a : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ sides n m) {X : Finset (Fin n)} (hX : X ∈ slice n m d a) :
    σ • X ∈ slice n m d a := by
  rw [mem_slice] at hX ⊢
  rw [smul_inter_inside hσ, card_smul', card_smul']; exact hX

/-- `σ X` is uniform among the sets of the rank of `X` -/
theorem avg_slice {a : ℕ} {X : Finset (Fin n)} (hX : X ∈ slice n m d a) (f : Finset (Fin n) → ℝ) :
    avg n m (fun σ => f (σ • X)) = 𝔼 Y ∈ slice n m d a, f Y :=
  avg_orbit (fun _ hσ _ hb => smul_slice hσ hb) hX (fun _ hb => slice_trans hX hb) f

theorem card_slice (hm : m ≤ n) {a : ℕ} (had : a ≤ d) :
    (slice n m d a).card = m.choose a * (n - m).choose (d - a) := by
  rw [← card_inside hm, ← card_powersetCard a (inside n m), card_inside hm, ← card_outside hm,
    ← card_powersetCard (d - a), ← card_product]
  refine card_bij' (fun X _ => (X ∩ inside n m, X \ inside n m)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro X hX
    rw [mem_product, mem_powersetCard, mem_powersetCard]
    exact ⟨⟨inter_subset_right, (mem_slice.mp hX).2⟩, fun x hx => by
      rw [mem_compl]; exact (mem_sdiff.mp hx).2, card_sdiff_inside hX⟩
  · rintro ⟨A, B⟩ h
    rw [mem_product, mem_powersetCard, mem_powersetCard] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have hd : Disjoint A B := disjoint_left.mpr fun x hx hy => mem_compl.mp (h3 hy) (h1 hx)
    rw [mem_slice]; refine ⟨by rw [card_union_of_disjoint hd]; simp only at h2 h4; omega, ?_⟩
    rw [← h2]; congr 1; ext x; simp only [mem_inter, mem_union]
    exact ⟨fun ⟨h5, h6⟩ => h5.resolve_right fun h7 => mem_compl.mp (h3 h7) h6, fun h5 => ⟨.inl h5, h1 h5⟩⟩
  · intro X _; ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  · rintro ⟨A, B⟩ h
    rw [mem_product, mem_powersetCard, mem_powersetCard] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    simp only [Prod.mk.injEq]
    constructor <;> ext x <;> simp only [mem_inter, mem_union, mem_sdiff]
    · exact ⟨fun ⟨h5, h6⟩ => h5.resolve_right fun h7 => mem_compl.mp (h3 h7) h6, fun h5 => ⟨.inl h5, h1 h5⟩⟩
    · exact ⟨fun ⟨h5, h6⟩ => h5.resolve_left fun h7 => h6 (h1 h7), fun h5 => ⟨.inr h5, mem_compl.mp (h3 h5)⟩⟩

/-! ## Chains -/

theorem chain_eq (σ : Equiv.Perm (Fin n)) (a : ℕ) : chain m d σ a = σ • start n m d a := rfl

theorem mem_start {a : ℕ} {x : Fin n} :
    x ∈ start n m d a ↔ (x.val < m ∧ x.val < a ∧ a ≤ d) ∨ (m ≤ x.val ∧ x.val < m + (d - a)) := by simp [start]

theorem card_seg' {n lo hi : ℕ} (h : hi ≤ n) : (univ.filter fun x : Fin n => lo ≤ x.val ∧ x.val < hi).card = hi - lo := by
  rw [← Nat.card_Ico lo hi]
  refine card_bij (fun x _ => x.val) (fun x hx => by simpa using hx) (fun x _ y _ h => Fin.ext h) fun y hy => ?_
  rw [mem_Ico] at hy
  exact ⟨⟨y, by omega⟩, by simpa using hy, rfl⟩

theorem start_inter (a : ℕ) : start n m d a ∩ inside n m = inside n (if a ≤ d then min a m else 0) := by
  ext x; split <;> rw [mem_inter, mem_start, mem_inside, mem_inside] <;> omega

theorem start_sdiff (a : ℕ) : start n m d a \ inside n m = univ.filter fun x => m ≤ x.val ∧ x.val < m + (d - a) := by
  ext x; rw [mem_sdiff, mem_start, mem_inside]; simp only [mem_filter, mem_univ, true_and]; omega

theorem start_mem_slice {a : ℕ} (hm : m ≤ n) (h1 : a ≤ m) (h2 : a ≤ d) (h3 : d - a ≤ n - m) :
    start n m d a ∈ slice n m d a := by
  have e1 : (start n m d a ∩ inside n m).card = a := by rw [start_inter, ite_eq_left h2, card_inside (by omega)]; omega
  have e2 : (start n m d a \ inside n m).card = d - a := by rw [start_sdiff, card_seg' (by omega)]; omega
  have := card_sdiff_add_card_inter (start n m d a) (inside n m)
  exact mem_slice.mpr ⟨by omega, e1⟩

theorem acc_avg (F : Finset (Finset (Fin n))) (a : ℕ) : acc m d F a = avg n m fun σ => ind F (chain m d σ a) := by unfold acc; rw [avg_eq]

/-- `p_a` is the density of `F` among the sets of rank `a` -/
theorem acc_eq {a : ℕ} (hm : m ≤ n) (h1 : a ≤ m) (h2 : a ≤ d) (h3 : d - a ≤ n - m) (F : Finset (Finset (Fin n))) :
    acc m d F a = 𝔼 X ∈ slice n m d a, ind F X := by
  rw [acc_avg]; exact avg_slice (start_mem_slice hm h1 h2 h3) _

theorem ind_nonneg (F : Finset (Finset (Fin n))) (X : Finset (Fin n)) : 0 ≤ ind F X := by unfold ind; split <;> norm_num
theorem ind_le_one (F : Finset (Finset (Fin n))) (X : Finset (Fin n)) : ind F X ≤ 1 := by unfold ind; split <;> norm_num
theorem acc_nonneg (F : Finset (Finset (Fin n))) (a : ℕ) : 0 ≤ acc m d F a := by
  rw [acc_avg]; exact avg_nonneg fun _ _ => ind_nonneg _ _
theorem acc_le_one (F : Finset (Finset (Fin n))) (a : ℕ) : acc m d F a ≤ 1 := by
  rw [acc_avg]; exact (avg_mono fun _ _ => ind_le_one _ _).trans_eq (avg_const 1)

/-- too many labels inside -/
theorem chain_card_gt {a : ℕ} (σ : Equiv.Perm (Fin n)) {F : Finset (Finset (Fin n))} (hF : Sized d F)
    (h : chain m d σ a ∈ F) (hd : d + m ≤ n) (h0 : 0 < d) : a ≤ m ∧ a ≤ d := by
  have h1 := hF _ h
  rw [chain_eq, card_smul'] at h1
  have e1 : (start n m d a ∩ inside n m).card = if a ≤ d then min a m else 0 := by
    rw [start_inter, card_inside (by split <;> omega)]
  have e2 : (start n m d a \ inside n m).card = d - a := by rw [start_sdiff, card_seg' (by omega)]; omega
  have := card_sdiff_add_card_inter (start n m d a) (inside n m)
  split at e1 <;> omega

/-- along a chain acceptance is monotone: one step down replaces a label inside by a label outside -/
theorem chain_step {F : Finset (Finset (Fin n))} (hF : Sized d F) (hs : Shifted F) (hd : d + m ≤ n) (h0 : 0 < d) {a : ℕ}
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ sides n m) (h : chain m d σ (a + 1) ∈ F) : chain m d σ a ∈ F := by
  obtain ⟨h1, h2⟩ := chain_card_gt σ hF h hd h0
  let x : Fin n := ⟨a, by omega⟩
  let y : Fin n := ⟨m + (d - (a + 1)), by omega⟩
  have hx : (σ x).val < m := (hσ x).mpr (show a < m by omega)
  have hy : ¬ (σ y).val < m := fun h => absurd ((hσ y).mp h) (show ¬ m + (d - (a + 1)) < m by omega)
  have key := hs _ h (σ x) (σ y) (Fin.lt_def.mpr (by omega))
    (by rw [chain_eq, mem_smul', mem_start]; exact .inl ⟨show a < m by omega, show a < a + 1 by omega, h2⟩)
    (by rw [chain_eq, mem_smul', mem_start]
        show ¬ ((m + (d - (a + 1)) < m ∧ _) ∨ (_ ∧ m + (d - (a + 1)) < m + (d - (a + 1)))); omega)
  convert key using 1
  ext z
  obtain ⟨z, rfl⟩ := σ.surjective z
  rw [mem_insert, mem_erase, chain_eq, chain_eq, mem_smul', mem_smul', mem_start, mem_start, σ.injective.ne_iff,
    σ.injective.eq_iff, Fin.ext_iff, Ne, Fin.ext_iff]
  show _ ↔ z.val = m + (d - (a + 1)) ∨ z.val ≠ a ∧ _
  omega

theorem chain_anti {F : Finset (Finset (Fin n))} (hF : Sized d F) (hs : Shifted F) (hd : d + m ≤ n) (h0 : 0 < d) {a a' : ℕ}
    (haa : a ≤ a') {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ sides n m) (h : chain m d σ a' ∈ F) : chain m d σ a ∈ F := by
  induction a', haa using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact ih (chain_step hF hs hd h0 hσ h)

theorem acc_anti {F : Finset (Finset (Fin n))} (hF : Sized d F) (hs : Shifted F) (hd : d + m ≤ n) (h0 : 0 < d) :
    Antitone (acc m d F) := fun a a' haa => by
  rw [acc_avg, acc_avg]
  refine avg_mono fun σ hσ => ?_
  unfold ind
  by_cases h : chain m d σ a' ∈ F
  · rw [ite_eq_left h, ite_eq_left (chain_anti hF hs hd h0 haa hσ h)]
  · rw [ite_eq_right h]; split <;> norm_num

theorem acc_zero {F : Finset (Finset (Fin n))} (hF : Sized d F) (hd : d + m ≤ n) (h0 : 0 < d) {a : ℕ} (h : m < a ∨ d < a) :
    acc m d F a = 0 := by
  rw [acc_avg, ← avg_const (n := n) (m := m) 0]
  refine avg_congr fun σ _ => ?_
  unfold ind; rw [ite_eq_right fun h1 => ?_]
  have := chain_card_gt σ hF h1 hd h0; omega

theorem weight_nonneg (n d m a : ℕ) : 0 ≤ weight n d m a := by unfold weight; split <;> positivity

/-- the members of rank `a` -/
theorem weight_mul_acc (hm : m ≤ n) {a : ℕ} (F : Finset (Finset (Fin n))) (hF : Sized d F) (hd : d + m ≤ n) (h0 : 0 < d) :
    weight n d m a * acc m d F a = ((F.filter fun X => (X ∩ inside n m).card = a).card : ℝ) / n.choose d := by
  by_cases h2 : a ≤ d
  · by_cases h1 : a ≤ m
    · rw [acc_eq hm h1 h2 (by omega), expect_eq_sum_div_card, card_slice hm h2]
      unfold weight; rw [ite_eq_left h2]
      have : (∑ X ∈ slice n m d a, ind F X) = ((F.filter fun X => (X ∩ inside n m).card = a).card : ℝ) := by
        unfold ind; rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext X; rw [mem_filter, mem_filter, mem_slice]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hF _ h.1, h.2⟩, h.1⟩⟩
      rw [this]
      have h3 : ((m.choose a * (n - m).choose (d - a) : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.mul_pos (Nat.choose_pos h1) (Nat.choose_pos (by omega))).ne'
      field_simp
    · rw [acc_zero hF hd h0 (by omega), mul_zero, filter_eq_empty_iff.mpr, card_empty]
      · simp
      · intro X _ h
        have := card_le_card (inter_subset_right : X ∩ inside n m ⊆ _); rw [card_inside hm] at this; omega
  · rw [acc_zero hF hd h0 (by omega), mul_zero, filter_eq_empty_iff.mpr, card_empty]
    · simp
    · intro X hX h
      have := card_le_card (inter_subset_left : X ∩ inside n m ⊆ _); rw [hF X hX] at this; omega

end Last
