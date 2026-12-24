module

public import OddHulls.C.Hub

/-! From the hub bound to `Star`, and `Target.direct`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.C
open Real Finset
open Chains (ang)
open EvenHulls (det dot gapAtom gapCross)

theorem tip_cvx {N : Point → ℝ} (hN : Gauge N) (a b : ℕ) (y : Point) (p : ℕ) {f : Point → Point} (hf : Aff f) :
    Cvx fun z => tip N a b y p (f z) := by
  by_cases h : a ≠ b ∧ (p = a ∨ p = b)
  · simp only [tip, ite_eq_left h]
    exact (hf.det_left y).abs.add (((hf.add (.const y)).gauge hN).max ((hf.sub (.const y)).gauge hN))
  · simp only [tip, ite_eq_right h]; exact hf.gauge hN

theorem pairs_cvx {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Point) (i : ι) :
    Cvx fun z => (∑ p, ∑ q, |det (Function.update P i z p) (Function.update P i z q)|) / 2 := by
  refine (Cvx.sum _ fun p _ => Cvx.sum _ fun q _ => ?_).half
  by_cases hp : p = i <;> by_cases hq : q = i
  · subst hp; subst hq; simpa [det_self] using Cvx.const 0
  · subst hp; simpa [Function.update_of_ne hq] using (Aff.id.det_left (P q)).abs
  · subst hq; simpa [Function.update_of_ne hp] using (Aff.id.det_right (P p)).abs
  · simpa [Function.update_of_ne hp, Function.update_of_ne hq] using Cvx.const _

theorem hubVal_cvx {N : Point → ℝ} (hN : Gauge N) {M : ℕ} (a b : ℕ) (y : Point) (P : Fin M → Point) (i : Fin M) :
    Cvx fun z => hubVal N a b y (Function.update P i z) := by
  unfold hubVal
  exact ((pairs_cvx P i).add ((Aff.sum _ fun p _ => Aff.update P i p).gauge hN)).add
    (Cvx.sum _ fun p _ => tip_cvx hN a b y p.val (Aff.update P i p))

theorem hubVal_cvx' {N : Point → ℝ} (hN : Gauge N) {M : ℕ} (a b : ℕ) (P : Fin M → Point) :
    Cvx fun y => hubVal N a b y P := by
  unfold hubVal
  refine (Cvx.const _).add (Cvx.sum _ fun p _ => ?_)
  by_cases h : a ≠ b ∧ (p.val = a ∨ p.val = b)
  · simp only [tip, ite_eq_left h]
    exact (Aff.id.det_right _).abs.add ((((Aff.const _).add .id).gauge hN).max (((Aff.const _).sub .id).gauge hN))
  · simp only [tip, ite_eq_right h]; exact .const _

/-- Line and sign of a direction. -/
theorem ray_line {k : ℕ} (hk : 5 ≤ k) (κ : ℝ) (l : ℤ) :
    ∃ (i : Fin k) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧ ray k κ l = ε • ray k κ i.val := by
  have h0 := Int.emod_nonneg l (show (k : ℤ) ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos l (show 0 < (k : ℤ) by omega)
  refine ⟨⟨(l % k).toNat, by omega⟩, (-1) ^ (l / k), ?_, ?_⟩
  · rcases Int.even_or_odd (l / k) with h | h
    · exact .inl h.neg_one_zpow
    · exact .inr h.neg_one_zpow
  have e : ((l : ℝ) + κ) * ang k = (((l % k).toNat : ℝ) + κ) * ang k + (l / k : ℤ) * π := by
    have h2 : (l : ℝ) = ((l % k).toNat : ℝ) + k * (l / k : ℤ) := by
      have h3 := Int.emod_add_mul_ediv l k
      rw [← Int.toNat_of_nonneg h0] at h3
      exact_mod_cast h3.symm
    rw [← mul_ang hk]; nth_rewrite 1 [h2]; ring
  simp only [ray, unit, Int.cast_natCast]
  rw [e, cos_add_int_mul_pi, sin_add_int_mul_pi]; rfl

theorem abs_det_ray (k : ℕ) (κ : ℝ) (i j : ℤ) :
    |det (ray k κ i) (ray k κ j)| = |sin (((i : ℝ) - j) * ang k)| := by
  rw [← abs_neg]; congr 1
  rw [show ((i : ℝ) - j) * ang k = (i + κ) * ang k - (j + κ) * ang k by ring, sin_sub]
  simp only [det, ray, unit]; ring

theorem det_smul (s r : ℝ) (v w : Point) : det (s • v) (r • w) = s * r * det v w := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- Collect the masses line by line. -/
theorem sum_lines {ι L : Type} [Fintype ι] [Fintype L] [DecidableEq L] (i : ι → L) (w : ι → ℝ) (K : L → L → ℝ) :
    ∑ p, ∑ p', w p * w p' * K (i p) (i p') =
      ∑ l, ∑ l', (∑ p with i p = l, w p) * (∑ p with i p = l', w p) * K l l' := by
  have h : ∀ (g : L → ℝ), ∑ p, w p * g (i p) = ∑ l, (∑ p with i p = l, w p) * g l := fun g => by
    rw [← sum_fiberwise univ i]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2]
  have e1 : ∀ p, ∑ p', w p * w p' * K (i p) (i p') = w p * ∑ l', (∑ p with i p = l', w p) * K (i p) l' := fun p => by
    rw [← h, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  simp only [e1]
  rw [h fun l => ∑ l', (∑ p with i p = l', w p) * K l l']
  exact sum_congr rfl fun l _ => by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem corr_zero {N : Point → ℝ} (hN : Gauge N) (d y : Point) : corr N 0 d y = N y := by
  simp [corr, det, Gauge.neg hN]

/-- The hub bound at vertices is a star. -/
theorem star_of_hubVal {k : ℕ} (hk : 5 ≤ k) {κ : ℝ} {M : ℕ} {N : Point → ℝ} (hN : Gauge N) {G : AddSubgroup ℝ}
    {a b : ℕ} (hab : a ≤ b ∧ b < M) {y : Point} {w : Fin M → ℝ} {l : Fin M → ℤ} (hw : ∀ p, w p ∈ G ∧ 0 ≤ w p) {q : ℝ}
    (hq : q ∈ G) (hs : ∑ p, w p ≤ q) {one : Prop}
    (hone : one → a ≠ b → (∀ p, p.val = a → w p = 0) ∨ ∀ p, p.val = b → w p = 0) {X extra : ℝ}
    (hX : X ≤ extra + hubVal N a b y fun p => w p • ray k κ (l p)) : Star k κ N G q extra y one X := by
  classical
  choose i ε hε hi using fun p => ray_line hk κ (l p)
  have hεa : ∀ p, |ε p| = 1 := fun p => by rcases hε p with h | h <;> simp [h]
  let o : Fin k := ⟨0, by omega⟩
  let W : Fin k → ℝ := fun l => (∑ p with i p = l, w p) + if l = o then q - ∑ p, w p else 0
  let z : Fin k → ℝ := fun l => ∑ p with i p = l, ε p * w p
  have hsp : 0 ≤ q - ∑ p, w p := sub_nonneg.2 hs
  have hWge : ∀ l, ∑ p with i p = l, w p ≤ W l := fun l => by
    simp only [W]; split_ifs <;> linarith
  have hWG : ∀ l, W l ∈ G := fun l => by
    refine G.add_mem (G.sum_mem fun p _ => (hw p).1) ?_
    split_ifs
    · exact G.sub_mem hq (G.sum_mem fun p _ => (hw p).1)
    · exact G.zero_mem
  have hz : ∀ l, |z l| ≤ W l := fun l => by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ => ?_).trans (hWge l))
    rw [abs_mul, hεa, one_mul, abs_of_nonneg (hw p).2]
  have hWq : ∑ l, W l = q := by
    simp only [W, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    rw [sum_fiberwise]; ring
  have hW0 : ∀ l, 0 ≤ W l := fun l => (sum_nonneg fun p _ => (hw p).2).trans (hWge l)
  have hsing : ∀ p, w p ≤ W (i p) := fun p =>
    (single_le_sum (s := univ.filter fun p' => i p' = i p) (f := w) (fun p _ => (hw p).2)
      (mem_filter.2 ⟨mem_univ p, rfl⟩)).trans (hWge _)
  have hP : ∀ p, w p • ray k κ (l p) = (ε p * w p) • ray k κ (i p).val := fun p => by
    rw [hi p, smul_smul, mul_comm]
  have hNP : ∀ p, N (w p • ray k κ (l p)) = w p * N (ray k κ (i p).val) := fun p => by
    rw [hP, hN.2, abs_mul, hεa, one_mul, abs_of_nonneg (hw p).2]
  -- the three common terms
  have t1 : (∑ p, ∑ p', |det (w p • ray k κ (l p)) (w p' • ray k κ (l p'))|) ≤
      ∑ l, ∑ l', W l * W l' * |sin (((l.val : ℝ) - l'.val) * ang k)| := by
    have e1 : ∀ p p', |det (w p • ray k κ (l p)) (w p' • ray k κ (l p'))| =
        w p * w p' * |sin ((((i p).val : ℝ) - (i p').val) * ang k)| := fun p p' => by
      have h1 := abs_det_ray k κ (i p).val (i p').val
      push_cast at h1
      rw [hP, hP, det_smul, abs_mul, abs_mul, abs_mul, abs_mul, hεa, hεa, abs_of_nonneg (hw p).2,
        abs_of_nonneg (hw p').2, h1, one_mul, one_mul]
    simp only [e1]
    rw [sum_lines i w fun l l' : Fin k => |sin (((l.val : ℝ) - l'.val) * ang k)|]
    refine sum_le_sum fun l _ => sum_le_sum fun l' _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact mul_le_mul (hWge l) (hWge l') (sum_nonneg fun p _ => (hw p).2) (hW0 l)
  have t2 : ∑ p, w p • ray k κ (l p) = ∑ l, z l • ray k κ l.val := by
    rw [← sum_fiberwise univ i]
    refine sum_congr rfl fun l _ => ?_
    simp only [z, sum_smul]
    exact sum_congr rfl fun p hp => by rw [hP, (mem_filter.1 hp).2]
  have t3 : ∑ p, N (w p • ray k κ (l p)) ≤ ∑ l, W l * N (ray k κ l.val) := by
    rw [← sum_fiberwise univ i]
    refine sum_le_sum fun l _ => ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hWge l) (Gauge.nonneg hN _))
    rw [sum_mul]
    exact sum_congr rfl fun p hp => by rw [hNP, (mem_filter.1 hp).2]
  -- the groups next to `y`
  have hcorr : ∀ p, |det (w p • ray k κ (l p)) y| + max (N (w p • ray k κ (l p) + y)) (N (w p • ray k κ (l p) - y)) -
      N (w p • ray k κ (l p)) = corr N (w p) (ray k κ (i p).val) y := fun p => by
    rw [hNP, corr, hP]
    rcases hε p with h | h
    · rw [h, one_mul]
    · rw [h, neg_one_mul, neg_smul, max_comm]
      congr 2
      · rw [← abs_neg]; congr 1; simp only [det, Prod.fst_neg, Prod.snd_neg]; ring
      · rw [← Gauge.neg hN (-_ - y), ← Gauge.neg hN (-_ + y)]; congr 2 <;> congr 1 <;> abel
  have hdiff : ∀ p, tip N a b y p.val (w p • ray k κ (l p)) = N (w p • ray k κ (l p)) +
      if a ≠ b ∧ (p.val = a ∨ p.val = b) then corr N (w p) (ray k κ (i p).val) y else 0 := fun p => by
    unfold tip
    split_ifs with h
    · rw [← hcorr p]; ring
    · ring
  have hsum : ∑ p, tip N a b y p.val (w p • ray k κ (l p)) = ∑ p, N (w p • ray k κ (l p)) +
      ∑ p : Fin M, if a ≠ b ∧ (p.val = a ∨ p.val = b) then corr N (w p) (ray k κ (i p).val) y else 0 := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun p _ => hdiff p
  unfold hubVal at hX
  rw [t2, hsum] at hX
  have hy := Gauge.nonneg hN y
  by_cases hne : a = b
  · refine ⟨W, z, o, o, 0, 0, hWG, G.zero_mem, G.zero_mem, hz, hWq, le_rfl, le_rfl, fun _ => rfl, hW0 _, hW0 _,
      fun _ => by simpa using hW0 _, ?_⟩
    simp only [hne, ne_eq, not_true, false_and, ite_false, sum_const_zero] at hX
    rw [corr_zero hN]; linarith
  let p₁ : Fin M := ⟨a, by omega⟩
  let p₂ : Fin M := ⟨b, hab.2⟩
  have hp : p₁ ≠ p₂ := fun h => hne (congrArg Fin.val h)
  have hsum2 : (∑ p : Fin M, if a ≠ b ∧ (p.val = a ∨ p.val = b) then corr N (w p) (ray k κ (i p).val) y else 0) =
      corr N (w p₁) (ray k κ (i p₁).val) y + corr N (w p₂) (ray k κ (i p₂).val) y := by
    rw [← sum_pair hp (f := fun p => corr N (w p) (ray k κ (i p).val) y), ← sum_filter]
    congr 1; ext p; simp [hne, p₁, p₂, Fin.ext_iff]
  have hboth : i p₁ = i p₂ → w p₁ + w p₂ ≤ W (i p₁) := fun h => by
    rw [← sum_pair hp]
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => (hw p).2) (hWge _)
    intro p hp'
    rw [mem_insert, mem_singleton] at hp'
    rcases hp' with rfl | rfl
    · simp
    · simp [h]
  rw [hsum2] at hX
  by_cases h2 : one ∧ w p₂ ≠ 0
  · have h3 : w p₁ = 0 := by
      rcases hone h2.1 hne with h | h
      · exact h p₁ rfl
      · exact absurd (h p₂ rfl) h2.2
    refine ⟨W, z, i p₂, i p₁, w p₂, w p₁, hWG, (hw _).1, (hw _).1, hz, hWq, (hw _).2, (hw _).2, fun _ => h3, hsing _,
      hsing _, fun h => by rw [h, add_comm]; exact hboth h.symm, ?_⟩
    linarith
  · refine ⟨W, z, i p₁, i p₂, w p₁, w p₂, hWG, (hw _).1, (hw _).1, hz, hWq, (hw _).2, (hw _).2, fun h => ?_, hsing _,
      hsing _, hboth, ?_⟩
    · by_contra h3; exact h2 ⟨h, h3⟩
    · linarith

/-! ### Groups at the hub -/

theorem InPoly.zero {k : ℕ} (κ : ℝ) : InPoly k κ 0 0 := fun j => by simp [dot]

theorem InPoly.sum {k : ℕ} {κ : ℝ} {ι : Type} (S : Finset ι) {w : ι → ℝ} {x : ι → Point}
    (h : ∀ e ∈ S, InPoly k κ (w e) (x e)) : InPoly k κ (∑ e ∈ S, w e) (∑ e ∈ S, x e) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact InPoly.zero κ
  | insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun e he => h e (mem_insert_of_mem he))

section
variable {k m M : ℕ} {κ : ℝ} {a b : Fin m → ℕ} {g₀ : ℕ} {H : Finset (Fin m)} {w : Fin m → ℝ} {x : Fin m → Point}

def groupMass (a b : Fin m → ℕ) (g₀ : ℕ) (H : Finset (Fin m)) (w : Fin m → ℝ) (p : ℕ) : ℝ :=
  ∑ e ∈ H with far a b g₀ e = p, w e

theorem group_poly (hk : 5 ≤ k) (h : ∀ e ∈ H, InPoly k κ (w e) (x e)) (p : ℕ) :
    InPoly k κ (groupMass a b g₀ H w p) (group a b g₀ H x p) := by
  refine InPoly.sum _ fun e he => ?_
  have := h e (mem_filter.1 he).1
  unfold seen
  split_ifs
  · exact this
  · exact this.neg (by omega)

theorem groupMass_sum (hL : Labels M a b) : ∑ p : Fin M, groupMass a b g₀ H w p.val = ∑ e ∈ H, w e := by
  rw [Fin.sum_univ_eq_sum_range (groupMass a b g₀ H w) M]
  exact sum_fiberwise_of_maps_to (fun e _ => mem_range.2 (far_lt hL e)) _

/-- With two colours a label off the hub meets only one group. -/
theorem group_one (hb : Bipartite a b) (hH : ∀ e ∈ H, Uses a b e g₀) (f : Fin m) (hf : a f ≠ b f) :
    groupMass a b g₀ H w (a f) = 0 ∨ groupMass a b g₀ H w (b f) = 0 := by
  obtain ⟨up, hup⟩ := hb
  by_contra h
  push Not at h
  obtain ⟨e, he, -⟩ := exists_ne_zero_of_sum_ne_zero h.1
  obtain ⟨e', he', -⟩ := exists_ne_zero_of_sum_ne_zero h.2
  rw [mem_filter] at he he'
  have key : ∀ e ∈ H, (up g₀ ↔ ¬ up (far a b g₀ e)) := fun e he => by
    have h1 := hH e he
    have h2 := hup e h1.1
    rcases far_uses h1 with h3 | h3 <;> rw [← h3.2, ← h3.1]
    · exact h2
    · tauto
  have h1 := key e he.1; have h2 := key e' he'.1; have h3 := hup f hf
  rw [he.2] at h1; rw [he'.2] at h2
  tauto

/-- Hub and one vector `y`: the star. -/
theorem star_of_hub (hk : 5 ≤ k) {N : Point → ℝ} (hN : Gauge N) {G : AddSubgroup ℝ} (hL : Labels M a b)
    (hH : ∀ e ∈ H, Uses a b e g₀) (hw : ∀ e ∈ H, w e ∈ G ∧ 0 ≤ w e ∧ InPoly k κ (w e) (x e)) {q : ℝ} (hq : q ∈ G)
    (hs : ∑ e ∈ H, w e ≤ q) (f : Fin m) {y : Point} {X extra : ℝ}
    (hX : X ≤ extra + hubVal N (a f) (b f) y fun p : Fin M => group a b g₀ H x p.val) :
    Star k κ N G q extra y (Bipartite a b) X := by
  obtain ⟨l, hl⟩ := vertices hk (hubVal_cvx hN (a f) (b f) y)
    (a := fun p : Fin M => groupMass a b g₀ H w p.val) (fun p => group_poly hk (fun e he => (hw e he).2.2) p.val)
  refine star_of_hubVal hk hN (hL.order f) (fun p => ⟨G.sum_mem fun e he => (hw e (mem_filter.1 he).1).1,
    sum_nonneg fun e he => (hw e (mem_filter.1 he).1).2.1⟩) hq ((groupMass_sum hL).trans_le hs) (fun hb hf => ?_)
    (hX.trans (add_le_add le_rfl hl))
  rcases group_one (w := w) hb hH f hf with h | h
  · exact .inl fun p hp => by rw [hp]; exact h
  · exact .inr fun p hp => by rw [hp]; exact h
end

theorem direct : Target.direct := by
  intro k m M κ q N G a b w x g₀ e₀ hk _ hN hL hg h0 hw hq hs
  have h := hub_bound hL hN hg (univ.erase e₀) {e₀} (fun e => by
      rw [mem_erase]; exact ⟨fun h => (hw e h.1).1, fun h => ⟨fun h1 => h0 (h1 ▸ h), mem_univ _⟩⟩)
    (by ext e; simp) x x (fun _ => 1) (fun _ _ => zero_le_one) (by simp) (fun _ _ => (one_smul _ _).symm)
  simp only [sum_singleton, one_mul, det_self, abs_zero, zero_div, add_zero] at h
  refine star_of_hub hk hN hL (H := univ.erase e₀) (fun e he => (hw e (mem_erase.1 he).1).1)
    (fun e he => (hw e (mem_erase.1 he).1).2) hq hs e₀ ?_
  rw [zero_add]; exact h

end OddHulls.C
