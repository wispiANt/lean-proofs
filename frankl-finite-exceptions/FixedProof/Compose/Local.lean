module

public import FixedProof.Compose.Weight
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-! Averages over permutations of a part of the labels, and the averaging of one label over a class of positions. -/
open Finset
open scoped BigOperators Pointwise

namespace Last.Comp
open Greedy Lev
variable {N M : ℕ} {ι : Type*} [Fintype ι]

/-- a permutation of `Fin M` acting on the positions `t i` -/
noncomputable def lif (t : Fin M ↪ Fin N) (g : Equiv.Perm (Fin M)) : Equiv.Perm (Fin N) := g.viaFintypeEmbedding t

theorem lif_app (t : Fin M ↪ Fin N) (g : Equiv.Perm (Fin M)) (i : Fin M) : lif t g (t i) = t (g i) := Equiv.Perm.viaFintypeEmbedding_apply_image _ _ _
theorem lif_out (t : Fin M ↪ Fin N) (g : Equiv.Perm (Fin M)) {q : Fin N} (hq : q ∉ Set.range t) : lif t g q = q :=
  Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hq

theorem avg_cond (t : Fin M ↪ Fin N) (f : Equiv.Perm (Fin N) → ℝ) : avg N 0 f = avg N 0 fun π => avg M 0 fun g => f (π * lif t g) := by
  rw [avg_comm' fun π g => f (π * lif t g), ← avg_const (n := M) (m := 0) (avg N 0 f)]
  exact avg_congr fun g _ => (avg_mul_right (all_mem _) f).symm

/-- a conditional Cauchy–Schwarz bound gives the bound for the full average -/
theorem cond (t : Fin M ↪ Fin N) {F A B : Equiv.Perm (Fin N) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ π, |avg M 0 fun g => F (π * lif t g)| ≤ K * (√(avg M 0 fun g => A (π * lif t g) ^ 2) * √(avg M 0 fun g => B (π * lif t g) ^ 2))) :
    |avg N 0 F| ≤ K * (√(avg N 0 fun π => A π ^ 2) * √(avg N 0 fun π => B π ^ 2)) := by
  rw [avg_cond t F, avg_cond t fun π => A π ^ 2, avg_cond t fun π => B π ^ 2]
  refine (abs_avg_le _).trans ((avg_mono fun π _ => h π).trans ?_)
  rw [avg_mul]
  refine mul_le_mul_of_nonneg_left ((avg_mul_le_sqrt _ _).trans (le_of_eq ?_)) hK
  congr 2 <;> · congr 1; funext π; exact Real.sq_sqrt (avg_nonneg fun _ _ => sq_nonneg _)

theorem lif_smul (t : Fin M ↪ Fin N) (g : Equiv.Perm (Fin M)) (π : Equiv.Perm (Fin N)) {P : Finset (Fin N)} {X : Finset (Fin M)} (h : ∀ i, t i ∈ P ↔ i ∈ X) :
    (π * lif t g) • P = (P.filter fun q => q ∉ Set.range t).image π ∪ (g • X).image fun i => π (t i) := by
  classical
  ext y
  simp only [smul_eq, mem_image, mem_union, mem_filter, Equiv.Perm.mul_apply]
  constructor
  · rintro ⟨q, hq, rfl⟩
    by_cases hr : q ∈ Set.range t
    · obtain ⟨i, rfl⟩ := hr
      exact Or.inr ⟨g i, ⟨i, (h i).mp hq, rfl⟩, by rw [lif_app]⟩
    · exact Or.inl ⟨q, ⟨hq, hr⟩, by rw [lif_out t g hr]⟩
  · rintro (⟨q, ⟨hq, hr⟩, rfl⟩ | ⟨_, ⟨i, hi, rfl⟩, rfl⟩)
    · exact ⟨q, hq, by rw [lif_out t g hr]⟩
    · exact ⟨t i, (h i).mpr hi, by rw [lif_app]⟩

/-- the score vector of the rows, `κ q` the direction of position `q` -/
def xs (x0 : ι → ℝ) (d : Fin N → ℝ) (κ : Fin N → ι → ℝ) (π : Equiv.Perm (Fin N)) : ι → ℝ := x0 + ∑ q, d (π q) • κ q

omit [Fintype ι] in
theorem xs_swap (x0 : ι → ℝ) (d : Fin N → ℝ) (κ : Fin N → ι → ℝ) (π : Equiv.Perm (Fin N)) (q w : Fin N) :
    xs x0 d κ (π * Equiv.swap q w) = xs x0 d κ π + (d (π w) - d (π q)) • (κ q - κ w) := by
  classical
  unfold xs
  have h : (∑ z, d ((π * Equiv.swap q w) z) • κ z) = ∑ z, d (π z) • κ (Equiv.swap q w z) :=
    Fintype.sum_equiv (Equiv.swap q w) _ _ fun z => by rw [Equiv.swap_apply_self, Equiv.Perm.mul_apply]
  rw [h, add_assoc]; congr 1
  rcases eq_or_ne q w with rfl | hqw
  · simp
  rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, ← sum_subset (subset_univ ({q, w} : Finset (Fin N))), sum_pair hqw, Equiv.swap_apply_left, Equiv.swap_apply_right]
  · module
  · intro z _ hz
    simp only [mem_insert, mem_singleton, not_or] at hz
    rw [Equiv.swap_apply_of_ne_of_ne hz.1 hz.2, sub_self]

omit [Fintype ι] in
/-- the score vector when the labels at the positions `t i` are permuted -/
theorem xs_lif (t : Fin M ↪ Fin N) (g : Equiv.Perm (Fin M)) (π : Equiv.Perm (Fin N)) (x0 : ι → ℝ) (d : Fin N → ℝ) {κ : Fin N → ι → ℝ} {X Y : Finset (Fin M)}
    (hd : Disjoint X Y) {α β γ : ι → ℝ} (hα : ∀ i ∈ X, κ (t i) = α) (hβ : ∀ i ∈ Y, κ (t i) = β) (hγ : ∀ i, i ∉ X → i ∉ Y → κ (t i) = γ) :
    xs x0 d κ (π * lif t g) = (x0 + ∑ q with q ∉ Set.range t, d (π q) • κ q + (∑ i, d (π (t i))) • γ) +
      sc (fun i => d (π (t i))) (g • X) • (α - γ) + sc (fun i => d (π (t i))) (g • Y) • (β - γ) := by
  classical
  have s1 : ∀ Z : Finset (Fin M), sc (fun i => d (π (t i))) (g • Z) = ∑ i ∈ Z, d (π (t (g i))) := fun Z => by
    unfold sc; rw [smul_eq, sum_image fun _ _ _ _ h => g.injective h]
  have s2 : (∑ i, d (π (t i))) = ∑ i, d (π (t (g i))) := (Equiv.sum_comp g fun i => d (π (t i))).symm
  have e1 : (∑ q, d ((π * lif t g) q) • κ q) = (∑ q with q ∉ Set.range t, d (π q) • κ q) + ∑ i, d (π (t (g i))) • κ (t i) := by
    rw [← sum_filter_not_add_sum_filter _ (fun q => q ∈ Set.range t)]
    congr 1
    · refine sum_congr rfl fun q hq => ?_
      rw [Equiv.Perm.mul_apply, lif_out t g (mem_filter.mp hq).2]
    · rw [show (univ.filter fun q => q ∈ Set.range t) = univ.map t by ext; simp, sum_map]
      exact sum_congr rfl fun i _ => by rw [Equiv.Perm.mul_apply, lif_app]
  have e2 : (∑ i, d (π (t (g i))) • κ (t i)) = ∑ i, (d (π (t (g i))) • γ + (if i ∈ X then d (π (t (g i))) • (α - γ) else 0) + if i ∈ Y then d (π (t (g i))) • (β - γ) else 0) := by
    refine sum_congr rfl fun i _ => ?_
    by_cases h1 : i ∈ X
    · have h2 : i ∉ Y := disjoint_left.mp hd h1
      rw [hα i h1, ite_eq_left h1, ite_eq_right h2]; module
    · by_cases h2 : i ∈ Y
      · rw [hβ i h2, ite_eq_right h1, ite_eq_left h2]; module
      · rw [hγ i h1 h2, ite_eq_right h1, ite_eq_right h2]; module
  unfold xs
  rw [e1, e2, sum_add_distrib, sum_add_distrib, sum_ite_mem, sum_ite_mem, univ_inter, univ_inter, ← sum_smul, ← sum_smul, ← sum_smul, s1, s1, s2]
  module

/-- averaging of the label at `q` over the class `Z` of positions -/
theorem swap_avg {Θ : Equiv.Perm (Fin N) → ℝ} {X : Equiv.Perm (Fin N) → ι → ℝ} {f : (ι → ℝ) → ℝ} {d : Fin N → ℝ} {q : Fin N} {Z : Finset (Fin N)} (hZ : Z.Nonempty)
    (hΘ : ∀ w ∈ Z, ∀ π, Θ (π * Equiv.swap q w) = Θ π) {G L K a : ℝ} (hf : ∀ x, |f x| ≤ G) (hL : ∀ x y, |f y - f x| ≤ L * ‖y - x‖) (hL0 : 0 ≤ L)
    (hX : ∀ w ∈ Z, ∀ π, ‖X (π * Equiv.swap q w) - X π‖ ≤ K) (ha : ∀ z, |d z| ≤ a) :
    |avg N 0 fun π => Θ π * (f (X π) * d (π q))| ≤ avg N 0 fun π => |Θ π| * (G / Z.card * |sc d (π • Z)| + L * K * a) := by
  have c0 : (0 : ℝ) < Z.card := by exact_mod_cast hZ.card_pos
  have a0 : 0 ≤ a := (abs_nonneg _).trans (ha q)
  have h1 : ∀ w ∈ Z, (avg N 0 fun π => Θ π * (f (X π) * d (π q))) = avg N 0 fun π => Θ π * (f (X (π * Equiv.swap q w)) * d (π w)) := fun w hw => by
    rw [← avg_mul_right (all_mem (Equiv.swap q w))]
    exact avg_congr fun π _ => by rw [hΘ w hw, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have h2 : (avg N 0 fun π => Θ π * (f (X π) * d (π q))) = avg N 0 fun π => Θ π * (1 / Z.card * ∑ w ∈ Z, f (X (π * Equiv.swap q w)) * d (π w)) := by
    have : (Z.card : ℝ) * (avg N 0 fun π => Θ π * (f (X π) * d (π q))) = ∑ w ∈ Z, avg N 0 fun π => Θ π * (f (X (π * Equiv.swap q w)) * d (π w)) := by
      rw [← sum_congr rfl h1, sum_const, nsmul_eq_mul]
    rw [← mul_right_inj' c0.ne', this, ← avg_sum, ← avg_mul]
    refine avg_congr fun π _ => ?_
    rw [← mul_sum]; field_simp
  rw [h2]
  refine (abs_avg_le _).trans (avg_mono fun π _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h3 : sc d (π • Z) = ∑ w ∈ Z, d (π w) := by unfold sc; rw [smul_eq, sum_image fun _ _ _ _ h => π.injective h]
  have h4 : (∑ w ∈ Z, f (X (π * Equiv.swap q w)) * d (π w)) = f (X π) * sc d (π • Z) + ∑ w ∈ Z, (f (X (π * Equiv.swap q w)) - f (X π)) * d (π w) := by
    rw [h3, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  have h5 : |∑ w ∈ Z, (f (X (π * Equiv.swap q w)) - f (X π)) * d (π w)| ≤ Z.card * (L * K * a) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun w hw => ?_).trans_eq (by rw [sum_const, nsmul_eq_mul]))
    rw [abs_mul]
    exact mul_le_mul ((hL _ _).trans (mul_le_mul_of_nonneg_left (hX w hw π) hL0)) (ha _) (abs_nonneg _) (mul_nonneg hL0 ((norm_nonneg _).trans (hX w hw π)))
  rw [h4, abs_mul, abs_of_pos (by positivity : 0 < 1 / (Z.card : ℝ))]
  calc _ ≤ 1 / (Z.card : ℝ) * (G * |sc d (π • Z)| + Z.card * (L * K * a)) := by
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ h5)) (by positivity)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf _) (abs_nonneg _)
    _ = _ := by field_simp

end Last.Comp
