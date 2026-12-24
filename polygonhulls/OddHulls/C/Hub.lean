module

public import OddHulls.C.Convex

/-! The value of a noncrossing configuration seen from one gap `g₀` (the hub): the edges that use `g₀` are
grouped by their other gap, all others are averaged. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.C
open Real Finset
open Chains (ang)
open EvenHulls (det dot gapAtom gapCross gapCross_atom gapCross_disjoint)

/-- Two labels that share a gap interact at most by the determinant. -/
theorem pair_le {M a b c d : ℕ} (hd : d < M) (ha : a < M) (hc : c < M) (hb : b < M) (h : a = c) (v w : Point) :
    |gapCross M (gapAtom a b v) (gapAtom c d w) + gapCross M (gapAtom c d w) (gapAtom a b v)| ≤ |det v w| := by
  subst h
  have h0 := abs_nonneg (det v w)
  rw [gapCross_atom ha hd, gapCross_atom ha hb, det_swap w v]
  rcases lt_trichotomy a b with h1 | h1 | h1 <;> rcases lt_trichotomy a d with h2 | h2 | h2 <;>
    rcases lt_trichotomy b d with h3 | h3 | h3 <;> try omega
  all_goals (simp only [h1, h2, h3, h1.not_gt, h2.not_gt, h3.not_gt, lt_irrefl, ite_true, ite_false] at *)
  all_goals (ring_nf; try rw [abs_neg])
  all_goals (first | exact le_rfl | simp)

theorem gapAtom_swap (a b : ℕ) (v : Point) (i : ℕ) : gapAtom a b v i = gapAtom b a (-v) i := by
  unfold gapAtom; split_ifs <;> simp

/-- Same, for any shared gap. -/
theorem pair_le' {M a b c d : ℕ} (hd : d < M) (ha : a < M) (hc : c < M) (hb : b < M)
    (h : a = c ∨ a = d ∨ b = c ∨ b = d) (v w : Point) :
    |gapCross M (gapAtom a b v) (gapAtom c d w) + gapCross M (gapAtom c d w) (gapAtom a b v)| ≤ |det v w| := by
  have e1 : ∀ (a b : ℕ) (v : Point), gapAtom a b v = gapAtom b a (-v) := fun a b v => funext (gapAtom_swap a b v)
  have e2 : ∀ v w : Point, det (-v) w = -det v w := fun v w => by simp only [det, Prod.fst_neg, Prod.snd_neg]; ring
  have e3 : ∀ v w : Point, det v (-w) = -det v w := fun v w => by simp only [det, Prod.fst_neg, Prod.snd_neg]; ring
  rcases h with h | h | h | h
  · exact pair_le hd ha hc hb h v w
  · rw [e1 c d w]; simpa [e3] using pair_le hc ha hd hb h v (-w)
  · rw [e1 a b v]; simpa [e2] using pair_le hd hb hc ha h (-v) w
  · rw [e1 a b v, e1 c d w]; simpa [e2, e3] using pair_le hc hb hd ha h (-v) (-w)

/-- The part of the bound that belongs to group `p` if the label `{a, b}` off the hub carries `y`. -/
def tip (N : Point → ℝ) (a b : ℕ) (y : Point) (p : ℕ) (z : Point) : ℝ :=
  if a ≠ b ∧ (p = a ∨ p = b) then |det z y| + max (N (z + y)) (N (z - y)) else N z

/-- The hub bound with group vectors `P`. -/
def hubVal {M : ℕ} (N : Point → ℝ) (a b : ℕ) (y : Point) (P : Fin M → Point) : ℝ :=
  (∑ p, ∑ q, |det (P p) (P q)|) / 2 + N (∑ p, P p) + ∑ p, tip N a b y p.val (P p)

section
variable {m M : ℕ} (a b : Fin m → ℕ) (g₀ : ℕ)

/-- The other gap of an edge at the hub, and its vector as seen from the hub. -/
def far (e : Fin m) : ℕ := if a e = g₀ then b e else a e
def seen (x : Fin m → Point) (e : Fin m) : Point := if a e = g₀ then x e else -x e

variable {a b g₀}

theorem atom_hub {e : Fin m} (h : Uses a b e g₀) (x : Fin m → Point) (i : ℕ) :
    gapAtom (a e) (b e) (x e) i = gapAtom g₀ (far a b g₀ e) (seen a g₀ x e) i := by
  unfold far seen
  by_cases h1 : a e = g₀
  · simp [h1]
  · have h2 : b e = g₀ := (h.2.resolve_left (Ne.symm h1)).symm
    rw [ite_eq_right h1, ite_eq_right h1, h2, gapAtom_swap]

theorem far_ne {e : Fin m} (h : Uses a b e g₀) : far a b g₀ e ≠ g₀ := by
  unfold far; split_ifs with h1
  · exact fun h2 => h.1 (h1.trans h2.symm)
  · exact h1

theorem far_lt (hL : Labels M a b) (e : Fin m) : far a b g₀ e < M := by
  have := hL.order e
  unfold far; split_ifs <;> omega

theorem far_uses {e : Fin m} (h : Uses a b e g₀) :
    (a e = g₀ ∧ b e = far a b g₀ e) ∨ (b e = g₀ ∧ a e = far a b g₀ e) := by
  unfold far
  by_cases h1 : a e = g₀
  · simp [h1]
  · exact .inr ⟨(h.2.resolve_left (Ne.symm h1)).symm, by simp [h1]⟩
end

theorem gapAtom_sum {ι : Type} (S : Finset ι) (a b : ℕ) (f : ι → Point) (i : ℕ) :
    gapAtom a b (∑ e ∈ S, f e) i = ∑ e ∈ S, gapAtom a b (f e) i := by
  unfold gapAtom; split_ifs <;> simp

/-- Group vectors at the hub. -/
def group {m : ℕ} (a b : Fin m → ℕ) (g₀ : ℕ) (H : Finset (Fin m)) (x : Fin m → Point) (p : ℕ) : Point :=
  ∑ e ∈ H with far a b g₀ e = p, seen a g₀ x e

theorem hub_bound {m M : ℕ} {a b : Fin m → ℕ} (hL : Labels M a b) {N : Point → ℝ} (hN : Gauge N) {g₀ : ℕ}
    (hg : g₀ < M) (H O : Finset (Fin m)) (hH : ∀ e, e ∈ H ↔ Uses a b e g₀) (hO : O = univ \ H)
    (x y : Fin m → Point) (r : Fin m → ℝ) (hr : ∀ f ∈ O, 0 ≤ r f) (h1 : ∑ f ∈ O, r f = 1)
    (hx : ∀ f ∈ O, x f = r f • y f) :
    phi M N (total a b x) ≤ ∑ f ∈ O, r f * hubVal N (a f) (b f) (y f) (fun p : Fin M => group a b g₀ H x p.val) +
      (∑ f ∈ O, ∑ f' ∈ O, |det (x f) (x f')|) / 2 := by
  classical
  set P := group a b g₀ H x with hP
  have hOu : ∀ f ∈ O, ¬ Uses a b f g₀ := fun f hf => by
    rw [hO, mem_sdiff] at hf; exact fun h => hf.2 ((hH f).2 h)
  have hP0 : P g₀ = 0 := by
    rw [hP, group, filter_eq_empty_iff.2, sum_empty]
    exact fun e he => far_ne ((hH e).1 he)
  let C : ℕ → ℕ → Point := fun p i => gapAtom g₀ p (P p) i
  let A : Fin m → ℕ → Point := fun f i => gapAtom (a f) (b f) (x f) i
  have hsplit : total a b x = fun i => (∑ p ∈ range M, C p i) + ∑ f ∈ O, A f i := by
    funext i
    rw [total, ← sum_sdiff (subset_univ H), ← hO, add_comm]
    congr 1
    rw [← sum_fiberwise_of_maps_to (g := far a b g₀) (t := range M) fun e _ => mem_range.2 (far_lt hL e)]
    refine sum_congr rfl fun p _ => ?_
    simp only [C, hP, group, gapAtom_sum]
    refine sum_congr rfl fun e he => ?_
    rw [mem_filter] at he
    rw [atom_hub ((hH e).1 he.1), he.2]
  -- determinants
  have hCC : gapCross M (fun i => ∑ p ∈ range M, C p i) (fun i => ∑ p ∈ range M, C p i) ≤
      (∑ p ∈ range M, ∑ q ∈ range M, |det (P p) (P q)|) / 2 := by
    have e1 : gapCross M (fun i => ∑ p ∈ range M, C p i) (fun i => ∑ p ∈ range M, C p i) =
        (∑ p ∈ range M, ∑ q ∈ range M, (gapCross M (C p) (C q) + gapCross M (C q) (C p))) / 2 := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun p q => gapCross M (C q) (C p)), gapCross_sum_left]
      simp only [gapCross_sum_right]; ring
    rw [e1]
    refine div_le_div_of_nonneg_right (sum_le_sum fun p hp => sum_le_sum fun q hq => ?_) two_pos.le
    exact (le_abs_self _).trans (pair_le (mem_range.1 hq) hg hg (mem_range.1 hp) rfl _ _)
  have hAA : gapCross M (fun i => ∑ f ∈ O, A f i) (fun i => ∑ f ∈ O, A f i) ≤
      (∑ f ∈ O, ∑ f' ∈ O, |det (x f) (x f')|) / 2 := by
    have e1 : gapCross M (fun i => ∑ f ∈ O, A f i) (fun i => ∑ f ∈ O, A f i) =
        (∑ f ∈ O, ∑ f' ∈ O, (gapCross M (A f) (A f') + gapCross M (A f') (A f))) / 2 := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun f f' => gapCross M (A f') (A f)), gapCross_sum_left]
      simp only [gapCross_sum_right]; ring
    rw [e1]
    refine div_le_div_of_nonneg_right (sum_le_sum fun f _ => sum_le_sum fun f' _ => ?_) two_pos.le
    have o1 := hL.order f; have o2 := hL.order f'
    by_cases h : a f = a f' ∨ a f = b f' ∨ b f = a f' ∨ b f = b f'
    · exact (le_abs_self _).trans (pair_le' o2.2 (by omega) (by omega) o1.2 h _ _)
    · push Not at h
      have h3 := hL.cross f f' h.1 h.2.1 h.2.2.1 h.2.2.2
      have h4 := hL.cross f' f (Ne.symm h.1) (Ne.symm h.2.2.1) (Ne.symm h.2.1) (Ne.symm h.2.2.2)
      simp only [A]
      rw [gapCross_disjoint o1.1 o2.1 o2.2 h.1 h.2.1 h.2.2.1 h.2.2.2 h3,
        gapCross_disjoint o2.1 o1.1 o1.2 (Ne.symm h.1) (Ne.symm h.2.2.1) (Ne.symm h.2.1) (Ne.symm h.2.2.2) h4]
      simp
  have hCA : ∀ p ∈ range M, ∀ f ∈ O, gapCross M (C p) (A f) + gapCross M (A f) (C p) ≤
      r f * if a f ≠ b f ∧ (p = a f ∨ p = b f) then |det (P p) (y f)| else 0 := by
    intro p hp f hf
    have o1 := hL.order f
    have e0 : |det (P p) (x f)| = r f * |det (P p) (y f)| := by
      rw [hx f hf, ← abs_of_nonneg (hr f hf), ← abs_mul, abs_of_nonneg (hr f hf)]
      congr 1; simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    by_cases hab : a f = b f
    · have : A f = fun _ => 0 := by funext i; simp only [A, hab, gapAtom_self]
      rw [this]; simp [gapCross, det, hab]
    have hu : g₀ ≠ a f ∧ g₀ ≠ b f := by
      have := hOu f hf; unfold Uses at this; push Not at this; exact this hab
    by_cases h : p = a f ∨ p = b f
    · rw [ite_eq_left ⟨hab, h⟩, ← e0]
      exact (le_abs_self _).trans (pair_le' o1.2 hg (by omega) (mem_range.1 hp) (.inr (.inr h)) _ _)
    rw [ite_eq_right (fun h' => h h'.2), mul_zero]
    by_cases hp0 : P p = 0
    · have : C p = fun _ => 0 := by funext i; simp only [C, hp0, gapAtom_zero]
      rw [this]; simp [gapCross, det]
    -- the group is not empty, so its label is that of an edge
    obtain ⟨e, he, -⟩ := exists_ne_zero_of_sum_ne_zero hp0
    rw [mem_filter] at he
    have o2 := hL.order e
    push Not at h
    have key : ∀ v : Point, gapCross M (gapAtom (a e) (b e) v) (A f) = 0 ∧
        gapCross M (A f) (gapAtom (a e) (b e) v) = 0 := by
      intro v
      have h5 := far_uses ((hH e).1 he.1)
      rw [he.2] at h5
      have k1 : a e ≠ a f := by omega
      have k2 : a e ≠ b f := by omega
      have k3 : b e ≠ a f := by omega
      have k4 : b e ≠ b f := by omega
      exact ⟨gapCross_disjoint o2.1 o1.1 o1.2 k1 k2 k3 k4 (hL.cross e f k1 k2 k3 k4) _ _,
        gapCross_disjoint o1.1 o2.1 o2.2 k1.symm k3.symm k2.symm k4.symm
          (hL.cross f e k1.symm k3.symm k2.symm k4.symm) _ _⟩
    have : ∃ v, C p = gapAtom (a e) (b e) v := by
      rcases far_uses ((hH e).1 he.1) with h5 | h5 <;> rw [he.2] at h5
      · exact ⟨P p, by funext i; simp only [C, h5]⟩
      · exact ⟨-P p, by funext i; simp only [C, h5]; rw [gapAtom_swap]⟩
    obtain ⟨v, hv⟩ := this
    rw [hv, (key v).1, (key v).2, add_zero]
  -- lengths
  have hNi : ∀ i ∈ range M, i ≠ g₀ → N ((∑ p ∈ range M, C p i) + ∑ f ∈ O, A f i) ≤
      ∑ f ∈ O, r f * N (-P i + gapAtom (a f) (b f) (y f) i) := by
    intro i hi hig
    have e1 : ∑ p ∈ range M, C p i = -P i := by
      rw [sum_eq_single_of_mem i hi]
      · simp [C, gapAtom, hig]
      · intro p _ hpi; simp [C, gapAtom, hig, Ne.symm hpi]
    have e2 : -P i + ∑ f ∈ O, A f i = ∑ f ∈ O, r f • (-P i + gapAtom (a f) (b f) (y f) i) := by
      simp only [smul_add, sum_add_distrib, ← sum_smul, h1, one_smul]
      congr 1
      exact sum_congr rfl fun f hf => by simp only [A, hx f hf, gapAtom_smul]
    rw [e1, e2]
    refine (Gauge.sum hN _ _).trans (sum_le_sum fun f hf => ?_)
    rw [Gauge.smul hN (hr f hf)]
  have hNg : N ((∑ p ∈ range M, C p g₀) + ∑ f ∈ O, A f g₀) = N (∑ p ∈ range M, P p) := by
    congr 1
    have e1 : ∑ f ∈ O, A f g₀ = 0 := sum_eq_zero fun f hf => by
      by_cases hab : a f = b f
      · simp only [A, hab, gapAtom_self]
      have : g₀ ≠ a f ∧ g₀ ≠ b f := by
        have := hOu f hf; unfold Uses at this; push Not at this; exact this hab
      simp [A, gapAtom, this.1, this.2]
    rw [e1, add_zero]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : g₀ = p
    · subst h; simp [C, gapAtom_self, hP0]
    · simp [C, gapAtom, h]
  have htip : ∀ f ∈ O, ∀ i, N (-P i + gapAtom (a f) (b f) (y f) i) +
      (if a f ≠ b f ∧ (i = a f ∨ i = b f) then |det (P i) (y f)| else 0) ≤ tip N (a f) (b f) (y f) i (P i) := by
    intro f _ i
    unfold tip
    by_cases h : a f ≠ b f ∧ (i = a f ∨ i = b f)
    · rw [ite_eq_left h, ite_eq_left h, add_comm]
      refine add_le_add le_rfl ?_
      rcases h.2 with h2 | h2
      · have : i ≠ b f := fun h3 => h.1 (h2.symm.trans h3)
        simp only [gapAtom, h2, h.1, ite_true, ite_false, sub_zero]
        rw [← Gauge.neg hN, neg_add, neg_neg, ← sub_eq_add_neg]; exact le_max_right _ _
      · have : i ≠ a f := fun h3 => h.1 (h3.symm.trans h2)
        simp only [gapAtom, h2, Ne.symm h.1, ite_true, ite_false, zero_sub]
        rw [← Gauge.neg hN, neg_add, neg_neg, neg_neg]; exact le_max_left _ _
    · rw [ite_eq_right h, ite_eq_right h, add_zero]
      have : gapAtom (a f) (b f) (y f) i = 0 := by
        by_cases hab : a f = b f
        · rw [hab, gapAtom_self]
        · push Not at h; simp [gapAtom, (h hab).1, (h hab).2]
      rw [this, add_zero, Gauge.neg hN]
  have hTnn : ∀ f ∈ O, 0 ≤ tip N (a f) (b f) (y f) g₀ (P g₀) := fun f hf => by
    refine le_trans ?_ (htip f hf g₀)
    exact add_nonneg (Gauge.nonneg hN _) (by split_ifs <;> positivity)
  -- sum up
  have hlen : ∑ i ∈ range M, N ((∑ p ∈ range M, C p i) + ∑ f ∈ O, A f i) +
      ∑ p ∈ range M, ∑ f ∈ O, (gapCross M (C p) (A f) + gapCross M (A f) (C p)) ≤
      N (∑ p ∈ range M, P p) + ∑ f ∈ O, r f * ∑ p ∈ range M, tip N (a f) (b f) (y f) p (P p) := by
    have e2 : ∑ f ∈ O, r f * ∑ p ∈ range M, tip N (a f) (b f) (y f) p (P p) =
        ∑ p ∈ range M, ∑ f ∈ O, r f * tip N (a f) (b f) (y f) p (P p) := by
      simp only [mul_sum]; exact sum_comm
    have e3 : ∀ i ∈ range M, N ((∑ p ∈ range M, C p i) + ∑ f ∈ O, A f i) +
        ∑ f ∈ O, (gapCross M (C i) (A f) + gapCross M (A f) (C i)) ≤
        (if i = g₀ then N (∑ p ∈ range M, P p) else 0) + ∑ f ∈ O, r f * tip N (a f) (b f) (y f) i (P i) := by
      intro i hi
      have e4 := sum_le_sum fun f hf => hCA i hi f hf
      by_cases h : i = g₀
      · subst h
        rw [hNg, ite_eq_left rfl]
        refine add_le_add le_rfl (e4.trans (sum_le_sum fun f hf => mul_le_mul_of_nonneg_left ?_ (hr f hf)))
        refine le_trans ?_ (htip f hf i)
        linarith [Gauge.nonneg hN (-P i + gapAtom (a f) (b f) (y f) i)]
      · rw [ite_eq_right h, zero_add]
        refine (add_le_add (hNi i hi h) e4).trans ?_
        rw [← sum_add_distrib]
        refine sum_le_sum fun f hf => ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (htip f hf i) (hr f hf)
    have := sum_le_sum e3
    simp only [sum_add_distrib, sum_ite_eq', mem_range, hg, ite_true] at this
    simp only [sum_add_distrib]
    rw [e2]; exact this
  have hcross : gapCross M (total a b x) (total a b x) =
      gapCross M (fun i => ∑ p ∈ range M, C p i) (fun i => ∑ p ∈ range M, C p i) +
      ∑ p ∈ range M, ∑ f ∈ O, (gapCross M (C p) (A f) + gapCross M (A f) (C p)) +
      gapCross M (fun i => ∑ f ∈ O, A f i) (fun i => ∑ f ∈ O, A f i) := by
    rw [hsplit]
    simp only [gapCross_add_left, gapCross_add_right, sum_add_distrib]
    rw [gapCross_sum_left M (range M) C (fun i => ∑ f ∈ O, A f i),
      gapCross_sum_right M (range M) (fun i => ∑ f ∈ O, A f i) C]
    simp only [gapCross_sum_left M O A, gapCross_sum_right M O _ A]
    ring
  have hfin : ∑ f ∈ O, r f * hubVal N (a f) (b f) (y f) (fun p : Fin M => P p.val) =
      (∑ p ∈ range M, ∑ q ∈ range M, |det (P p) (P q)|) / 2 + N (∑ p ∈ range M, P p) +
        ∑ f ∈ O, r f * ∑ p ∈ range M, tip N (a f) (b f) (y f) p (P p) := by
    simp only [hubVal, mul_add, sum_add_distrib, ← sum_mul, h1, one_mul]
    rw [Fin.sum_univ_eq_sum_range (fun p => P p) M]
    congr 2
    · rw [← Fin.sum_univ_eq_sum_range (fun p => ∑ q ∈ range M, |det (P p) (P q)|) M]
      congr 1
      exact sum_congr rfl fun p _ => Fin.sum_univ_eq_sum_range (fun q => |det (P p) (P q)|) M
    · funext f
      rw [Fin.sum_univ_eq_sum_range (fun p => tip N (a f) (b f) (y f) p (P p)) M]
  rw [hfin, phi, hcross]
  have e5 : ∑ i ∈ range M, N (total a b x i) = ∑ i ∈ range M, N ((∑ p ∈ range M, C p i) + ∑ f ∈ O, A f i) := by
    rw [hsplit]
  rw [e5]
  linarith

end OddHulls.C
