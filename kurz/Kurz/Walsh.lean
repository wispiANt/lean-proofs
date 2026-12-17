module
public import Kurz.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

public noncomputable section
namespace Kurz
open Finset
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module F V]

private lemma wi_cases (a : F) : a = 0 ∨ a = 1 := by
  revert a
  decide

private lemma wi_sign (a b : F) :
    (if a + b = 0 then (1 : ℝ) else -1) =
    (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by
  have h : (1 : F) + 1 = 0 := by decide
  rcases wi_cases a with rfl|rfl <;> rcases wi_cases b with rfl|rfl <;> simp [h]

private lemma wi_add (ξ : Dual V) (x y : V) :
    chi ξ (x + y) = chi ξ x * chi ξ y := by
  unfold chi
  rw [map_add, wi_sign]

private lemma wi_dadd (ξ η : Dual V) (x : V) :
    chi (ξ + η) x = chi ξ x * chi η x := wi_sign _ _

private lemma wi_self (x : V) : x + x = 0 := by
  have h : (1 : F) + 1 = 0 := by decide
  simpa [add_smul] using congrArg (fun a : F => a • x) h

variable [Fintype V] [Fintype (Dual V)]

set_option linter.unusedSectionVars false in
theorem orth : Orth (V := V) := by
  intro x
  split
  · subst x
    simp [chi]
  next hx =>
    obtain ⟨η,hη⟩ := Module.Projective.exists_dual_ne_zero F hx
    have h := Equiv.sum_comp (Equiv.addLeft (η : Dual V)) (fun ξ : Dual V => chi ξ x)
    change (∑ ξ : Dual V, chi (η + ξ) x) = _ at h
    simp only [wi_dadd, ← mul_sum, show chi η x = -1 by simp [chi,hη]] at h
    linarith

private def wi_W (H : Space V) : Finset (Dual V) :=
  univ.filter (fun ξ => ∀ u ∈ H, ξ u = 0)

private lemma wi_mem (H : Space V) (ξ : Dual V) :
    ξ ∈ wi_W H ↔ ∀ u ∈ H, ξ u = 0 := by simp [wi_W]

omit [Fintype (Dual V)] in
private lemma wi_pt (H : Space V) (x : V) : x ∈ pts H ↔ x ∈ H := by simp [pts]

private lemma wi_avg (H : Space V) (ξ : Dual V) :
    (∑ u ∈ pts H, chi ξ u) / (pts H).card =
      if ξ ∈ wi_W H then 1 else 0 := by
  split
  next h =>
    have hp : 0 < (pts H).card := card_pos.mpr ⟨0,(wi_pt ..).mpr H.zero_mem⟩
    have h1 : ∀ u ∈ pts H, chi ξ u = 1 := by
      intro u hu
      simp [chi,(wi_mem ..).mp h u ((wi_pt ..).mp hu)]
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one, div_self (by positivity)]
  next h =>
    rw [wi_mem] at h
    push Not at h
    obtain ⟨x,hx,hξ⟩ := h
    have he : (∑ u ∈ pts H, chi ξ (x + u)) = ∑ u ∈ pts H, chi ξ u := by
      apply sum_bij' (fun u _ => x+u) (fun u _ => x+u)
      · exact fun u hu => (wi_pt ..).mpr (H.add_mem hx ((wi_pt ..).mp hu))
      · exact fun u hu => (wi_pt ..).mpr (H.add_mem hx ((wi_pt ..).mp hu))
      · simp [← add_assoc, wi_self]
      · simp [← add_assoc, wi_self]
      · intros; rfl
    simp only [wi_add, ← mul_sum, show chi ξ x = -1 by simp [chi,hξ]] at he
    rw [show (∑ u ∈ pts H, chi ξ u) = 0 by linarith, zero_div]

private lemma wi_inv (ho : Orth (V := V)) (f : V → ℝ) (x : V) :
    f x = ∑ ξ : Dual V, walsh f ξ / Fintype.card (Dual V) * chi ξ x := by
  unfold Orth at ho
  have hpos : (Fintype.card (Dual V) : ℝ) ≠ 0 := by positivity
  simp only [walsh, div_eq_mul_inv, sum_mul]
  rw [sum_comm]
  have hx (y : V) : y + x = 0 ↔ y = x :=
    ⟨fun h => add_right_cancel (h.trans (wi_self x).symm), by rintro rfl; exact wi_self _⟩
  symm
  rw [sum_eq_single x]
  · simp only [show ∀ ξ : Dual V, f x * chi ξ x * (Fintype.card (Dual V) : ℝ)⁻¹ * chi ξ x =
        f x * (Fintype.card (Dual V) : ℝ)⁻¹ * chi ξ (x+x) by intro ξ; rw [wi_add]; ring,
        ← mul_sum, ho, wi_self, ite_true]
    field_simp
  · intro y _ hy
    simp only [show ∀ ξ : Dual V, f y * chi ξ y * (Fintype.card (Dual V) : ℝ)⁻¹ * chi ξ x =
        f y * (Fintype.card (Dual V) : ℝ)⁻¹ * chi ξ (y+x) by intro ξ; rw [wi_add]; ring,
        ← mul_sum, ho, hx, ite_eq_right_of_eq_false _ _ (eq_false hy), mul_zero]
  · simp

-- Frequencies with the same restriction to H as ξ.
private def wi_C (H : Space V) (ξ : Dual V) : Finset (Dual V) :=
  univ.filter (fun η => ξ + η ∈ wi_W H)

private lemma wi_twist (H : Space V) (a : Dual V → ℝ) (ξ : Dual V) :
    (∑ u ∈ pts H, chi ξ u * ∑ η, a η * chi η u) / (pts H).card =
    ∑ η ∈ wi_C H ξ, a η := by
  simp only [mul_sum]
  rw [sum_comm, wi_C, sum_filter, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro η _
  simp only [show ∀ u, chi ξ u * (a η * chi η u) = a η * chi (ξ + η) u by
    intro u; rw [wi_dadd]; ring, ← mul_sum]
  rw [mul_assoc, ← div_eq_mul_inv, wi_avg]
  split <;> simp

private lemma wi_mean (H : Space V) (a : Dual V → ℝ) :
    (∑ u ∈ pts H, ∑ η, a η * chi η u) / (pts H).card =
    ∑ η ∈ wi_W H, a η := by
  simpa [wi_C, show chi (0 : Dual V) = fun _ => 1 by ext; simp [chi]] using wi_twist H a 0

private lemma wi_sq (H : Space V) (a : Dual V → ℝ) :
    (∑ u ∈ pts H, (∑ η, a η * chi η u)^2) / (pts H).card =
    ∑ ξ, a ξ * ∑ η ∈ wi_C H ξ, a η := by
  simp only [sq, sum_mul]
  rw [sum_comm, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro ξ _
  rw [← wi_twist]
  simp only [div_eq_mul_inv, mul_assoc, ← mul_sum]

private lemma wi_shift (ho : Orth (V := V)) (f : V → ℝ) (x u : V) :
    f (x+u) = ∑ ξ : Dual V, walsh f ξ / Fintype.card (Dual V) * chi ξ x * chi ξ u := by
  rw [wi_inv ho f (x+u)]
  simp only [wi_add, mul_assoc]

private lemma wi_mean' (ho : Orth (V := V)) (f : V → ℝ) (H : Space V) (x : V) :
    avg H f x = ∑ ξ ∈ wi_W H, walsh f ξ / Fintype.card (Dual V) * chi ξ x := by
  unfold avg
  simp only [wi_shift ho f x]
  exact wi_mean H _

private lemma wi_triv {H : Space V} {ξ : Dual V} (hξ : ξ ∈ wi_W H) :
    wi_C H ξ = wi_W H := by
  ext η
  simp only [wi_C, mem_filter, mem_univ, true_and, wi_mem, LinearMap.add_apply]
  constructor <;> intro h u hu <;> simpa [(wi_mem ..).mp hξ u hu] using h u hu

private lemma wi_var (H : Space V) (a c : Dual V → ℝ) (t : ℝ)
    (ha : ∀ ξ, |a ξ| = |c ξ|) (hc : ∀ ξ ∉ wi_W H, ∑ η ∈ wi_C H ξ, |c η| ≤ t)
    (ht : 0 ≤ t) :
    (∑ u ∈ pts H, (∑ η, a η * chi η u)^2) / (pts H).card -
      (∑ η ∈ wi_W H, a η)^2 ≤ (∑ ξ, |c ξ|) * t := by
  rw [wi_sq, sq, sum_mul, wi_W, sum_filter, ← sum_sub_distrib, sum_mul]
  apply sum_le_sum
  intro ξ _
  split
  next h =>
    have he := wi_triv ((wi_mem H ξ).mpr h)
    rw [he, wi_W, sub_self]
    exact mul_nonneg (abs_nonneg _) ht
  next h =>
    rw [sub_zero]
    apply le_trans (le_abs_self _)
    rw [abs_mul, ha]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply le_trans (abs_sum_le_sum_abs ..)
    simp only [ha]
    exact hc ξ (mt (wi_mem ..).mp h)


omit [Fintype (Dual V)] in
private lemma wi_half (H : Space V) (ξ : Dual V) :
    (pts H).card ≤ 2 * (pts (H ⊓ ξ.ker)).card := by
  let A := (pts H).filter (fun x => ξ x ≠ 0)
  have h0 : (pts H).filter (fun x => ξ x = 0) = pts (H ⊓ ξ.ker) := by
    ext
    simp [wi_pt, LinearMap.mem_ker]
  have hd : A.card ≤ (pts (H ⊓ ξ.ker)).card := by
    by_cases h : A.Nonempty
    · obtain ⟨x,hx⟩ := h
      apply card_le_card_of_injOn (x + ·)
      · intro y hy
        obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
        obtain ⟨hy1,hy2⟩ := mem_filter.mp hy
        apply (wi_pt ..).mpr
        refine ⟨H.add_mem ((wi_pt ..).mp hx1) ((wi_pt ..).mp hy1), ?_⟩
        change x + y ∈ ξ.ker
        rw [LinearMap.mem_ker, map_add, (wi_cases _).resolve_left hx2, (wi_cases _).resolve_left hy2]
        decide
      · exact (add_right_injective x).injOn
    · simp [not_nonempty_iff_eq_empty.mp h]
  have he := card_filter_add_card_filter_not (s := pts H) (fun x => ξ x = 0)
  rw [h0] at he
  change (pts (H ⊓ ξ.ker)).card + A.card = _ at he
  omega

-- Cutting by ξ adds its entire restriction class to the annihilator.
private lemma wi_gain (H : Space V) (c : Dual V → ℝ) (ξ : Dual V) (hξ : ξ ∉ wi_W H) :
    (∑ η ∈ wi_W H, |c η|) + (∑ η ∈ wi_C H ξ, |c η|) ≤
      ∑ η ∈ wi_W (H ⊓ ξ.ker), |c η| := by
  have hd : Disjoint (wi_W H) (wi_C H ξ) := by
    apply disjoint_left.mpr
    intro η hη h
    apply hξ
    apply (wi_mem ..).mpr
    intro u hu
    have he := (wi_mem ..).mp (mem_filter.mp h).2 u hu
    simpa [(wi_mem ..).mp hη u hu] using he
  rw [← sum_union hd]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
  intro η h
  apply (wi_mem ..).mpr
  intro u hu
  rcases mem_union.mp h with h|h
  · exact (wi_mem ..).mp h u hu.1
  · have he := (wi_mem ..).mp (mem_filter.mp h).2 u hu.1
    simpa [LinearMap.mem_ker.mp hu.2] using he

-- The remaining absolute mass pays for at most L further cuts.
private lemma wi_iter (c : Dual V → ℝ) (t : ℝ) (ht : 0 ≤ t) (L : ℕ) (K : Space V)
    (hb : (∑ η, |c η|) ≤ (∑ η ∈ wi_W K, |c η|) + L * t) :
    ∃ H : Space V, H ≤ K ∧ (pts K).card ≤ 2^L * (pts H).card ∧
      ∀ ξ ∉ wi_W H, ∑ η ∈ wi_C H ξ, |c η| ≤ t := by
  induction L generalizing K with
  | zero =>
    refine ⟨K,le_rfl,by simp,?_⟩
    intro ξ hξ
    have h := (wi_gain K c ξ hξ).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _))
    simp at hb
    have hn : 0 ≤ ∑ η ∈ wi_C K ξ, |c η| := sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  | succ n ih =>
    by_cases hg : ∀ ξ ∉ wi_W K, ∑ η ∈ wi_C K ξ, |c η| ≤ t
    · exact ⟨K,le_rfl,Nat.le_mul_of_pos_left _ (by positivity),hg⟩
    push Not at hg
    obtain ⟨ξ,hξ,hm⟩ := hg
    obtain ⟨H,hle,hs,hu⟩ := ih (K ⊓ ξ.ker) (by
      rw [Nat.cast_succ] at hb
      linarith [wi_gain K c ξ hξ])
    refine ⟨H,hle.trans inf_le_left, (wi_half K ξ).trans ?_,hu⟩
    rw [pow_succ', mul_assoc]
    exact Nat.mul_le_mul_left _ hs

private lemma wi_closure (ho : Orth (V := V)) (f : V → ℝ) (H : Space V) (x y : V)
    (e : ℝ) (hb : (∑ ξ, max 0 (-walsh f ξ)) ≤ e * Fintype.card (Dual V)) :
    avg H f x + avg H f y ≤ avg H f (x+y) + avg H f 0 + 4*e := by
  have hpos : 0 < (Fintype.card (Dual V) : ℝ) := by positivity
  simp only [wi_mean' ho]
  rw [← sub_le_iff_le_add', ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  have hb' : (∑ ξ ∈ wi_W H, max 0 (-walsh f ξ)) ≤ e * Fintype.card (Dual V) :=
    le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => le_max_left ..)) hb
  apply le_trans _ (mul_le_mul_of_nonneg_left ((div_le_iff₀ hpos).mpr hb') (by norm_num : (0:ℝ) ≤ 4))
  rw [div_eq_mul_inv, sum_mul, mul_sum]
  apply sum_le_sum
  intro ξ _
  rw [wi_add, show chi ξ 0 = 1 by simp [chi]]
  have h1 : 0 ≤ max 0 (-walsh f ξ) * (Fintype.card (Dual V) : ℝ)⁻¹ :=
    mul_nonneg (le_max_left ..) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) (-walsh f ξ))
    (inv_nonneg.mpr hpos.le)
  simp only [div_eq_mul_inv, chi]
  split_ifs <;> linarith

set_option linter.unusedVariables false in
theorem refinementBound (d : ℕ) (hd : 0 < d) (b e : ℝ) (hb : 0 < b) (he : 0 < e) :
    ∃ L : ℕ, RefinementBound d b e L := by
  let t := e / (8 * d)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨L,hL⟩ := exists_nat_gt (2 * d / t)
  refine ⟨L, ?_⟩
  intro V _ _ _ _ S r _ ho hs hneg hsize K hK
  let f := weight S d
  let c := fun ξ : Dual V => walsh f ξ / Fintype.card (Dual V)
  have hpos : 0 < (Fintype.card (Dual V) : ℝ) := by positivity
  have h1 : (∑ ξ, |c ξ|) ≤ 2 * d := by
    simp only [c, abs_div, abs_of_pos hpos]
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hpos).mpr hs.l1
  obtain ⟨H,hHK,hcard,hu⟩ := wi_iter c t ht.le L K (by
    apply le_trans h1
    exact le_add_of_nonneg_of_le (sum_nonneg (fun _ _ => abs_nonneg _))
      ((div_lt_iff₀ ht).mp hL).le)
  refine ⟨H,hHK,?_,?_,?_⟩
  · have hcard' : ((pts K).card : ℝ) ≤ 2^L * (pts H).card := by exact_mod_cast hcard
    apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < 2^L)
    apply hsize.trans
    rw [mul_assoc, mul_comm ((pts H).card : ℝ)]
    exact mul_le_mul_of_nonneg_left (hK.trans hcard') he.le
  · intro x
    change avg H (fun y => f y ^ 2) x - avg H f x ^ 2 ≤ _
    rw [wi_mean' ho f]
    unfold avg
    simp only [wi_shift ho f x]
    apply le_trans (wi_var H (fun ξ => c ξ * chi ξ x) c t (by
      intro ξ
      rw [abs_mul, show |chi ξ x| = 1 by unfold chi; split <;> norm_num, mul_one]) hu ht.le)
    apply le_trans (mul_le_mul_of_nonneg_right h1 ht.le)
    unfold t
    field_simp
    linarith
  · intro x y
    exact wi_closure ho f H x y e (hs.neg.trans (mul_le_mul_of_nonneg_right hneg hpos.le))

end Kurz
