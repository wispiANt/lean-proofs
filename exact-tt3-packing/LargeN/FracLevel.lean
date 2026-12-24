module

public import LargeN.CoverDefs

@[expose] public section

/-!
# Steps 1 and 2 of the Level Lemma: parity and the fractional packing
-/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

variable {V : Type}

/-- A maximal matching of the graph `N` on `O`, as an involution. -/
lemma fracLevel_matching (N : V → V → Prop) (hN : ∀ x y, N x y → N y x) (n : ℕ) :
    ∀ O : Finset V, #O ≤ n → ∃ f : V → V, (∀ x, f (f x) = x) ∧
      (∀ x, f x ≠ x → x ∈ O ∧ N x (f x)) ∧
      ∀ x ∈ O, ∀ y ∈ O, x ≠ y → f x = x → f y = y → ¬ N x y := by
  induction n with
  | zero =>
    intro O hO
    obtain rfl : O = ∅ := card_eq_zero.1 (by omega)
    exact ⟨id, by simp, by simp, by simp⟩
  | succ n ih =>
    intro O hO
    by_cases h : ∃ x ∈ O, ∃ y ∈ O, x ≠ y ∧ N x y
    · obtain ⟨x, hx, y, hy, n, hxy⟩ := h
      have hlt := card_erase_lt_of_mem hx
      have hle := card_erase_le (s := O.erase x) (a := y)
      obtain ⟨f, f1, f2, f3⟩ := ih ((O.erase x).erase y) (by omega)
      have fx : f x = x := by by_contra e; simpa using (f2 x e).1
      have fy : f y = y := by by_contra e; simpa using (f2 y e).1
      have ex : ∀ u, f u = x → u = x := fun u e => by rw [← f1 u, e, fx]
      have ey : ∀ u, f u = y → u = y := fun u e => by rw [← f1 u, e, fy]
      refine ⟨fun u => if u = x then y else if u = y then x else f u, fun u => ?_, fun u hu => ?_,
        fun u hu v hv huv eu ev => ?_⟩
      · by_cases a : u = x
        · simp [a, n.symm]
        by_cases b : u = y
        · simp [b, n.symm]
        have a' := mt (ex u) a
        have b' := mt (ey u) b
        simp [a, b, a', b', f1]
      · by_cases a : u = x
        · subst a; simpa using ⟨hx, hxy⟩
        by_cases b : u = y
        · subst b; simpa [a] using ⟨hy, hN _ _ hxy⟩
        simp only [a, b, if_false] at hu ⊢
        exact ⟨mem_of_mem_erase (mem_of_mem_erase (f2 u hu).1), (f2 u hu).2⟩
      · have key : ∀ w, (if w = x then y else if w = y then x else f w) = w →
            w ≠ x ∧ w ≠ y ∧ f w = w := by
          intro w e
          by_cases a : w = x
          · subst a; simp [n.symm] at e
          by_cases b : w = y
          · subst b; simp [a] at e; exact absurd e.symm a
          simp only [a, b, if_false] at e
          exact ⟨a, b, e⟩
        obtain ⟨a, b, c⟩ := key u eu
        obtain ⟨a', b', c'⟩ := key v ev
        exact f3 u (by simp [*]) v (by simp [*]) huv c c'
    · push Not at h
      exact ⟨id, by simp, by simp, fun x hx y hy n _ _ => h x hx y hy n⟩

/-- The graph `G = T[U] - H - F`, where `F` is given by `f`. -/
def fracG (U : Finset V) (H : V → V → Prop) (f : V → V) (v u : V) : Prop :=
  v ∈ U ∧ u ∈ U ∧ u ≠ v ∧ ¬ H v u ∧ f v ≠ u

/-- Step 1, with the involution `f` that gives the matching `F`. -/
lemma fracLevel_parity {adj H : V → V → Prop} {U : Finset V} {z τ : ℝ} {k₀ : ℕ}
    (hI : Inv adj U H z τ k₀) (hz : z ≤ 1 / 4) (hk : 1 ≤ k₀) :
    ∃ f : V → V, (∀ x, f (f x) = x) ∧
      GOK U H (fracG U H f) k₀ := by
  set O := {v ∈ U | Odd #{u ∈ U | u ≠ v ∧ ¬ H v u}} with hO
  obtain ⟨f, f1, f2, f3⟩ := fracLevel_matching (fun x y => ¬ H x y)
    (fun x y h h' => h (hI.symm _ _ h')) _ O le_rfl
  refine ⟨f, f1, ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro x y ⟨a, b, c, d, e⟩
    exact ⟨b, a, c.symm, fun h => d (hI.symm _ _ h), fun h => e (by rw [← h, f1])⟩
  · rintro x y ⟨a, b, c, d, e⟩; exact ⟨a, b, c.symm, d⟩
  · intro v hv
    refine (card_le_card (t := {f v}) fun u hu => ?_).trans (card_singleton _).le
    rw [mem_filter] at hu
    rw [mem_singleton]; by_contra e
    exact hu.2.2.2 ⟨hv, hu.1, hu.2.1, hu.2.2.1, fun h => e h.symm⟩
  · set P := {v ∈ U | Odd #{u ∈ U | fracG U H f v u}} with hP
    have hPO : ∀ v ∈ P, v ∈ O ∧ f v = v := by
      intro v hv
      obtain ⟨hvU, ho⟩ := mem_filter.1 hv
      by_cases e : f v = v
      · refine ⟨mem_filter.2 ⟨hvU, ?_⟩, e⟩
        have he : ({u ∈ U | u ≠ v ∧ ¬ H v u} : Finset V) = {u ∈ U | fracG U H f v u} := ?_
        · rwa [he]
        ext u; simp only [mem_filter, fracG, e]; constructor
        · rintro ⟨a, b, c⟩; exact ⟨a, hvU, a, b, c, b.symm⟩
        · rintro ⟨a, -, -, b, c, -⟩; exact ⟨a, b, c⟩
      · exfalso
        have h1 := f2 v e
        have h2 := f2 (f v) (by rw [f1]; exact fun h => e h.symm)
        have h3 := (mem_filter.1 h1.1).2
        have hm : f v ∈ {u ∈ U | u ≠ v ∧ ¬ H v u} :=
          mem_filter.2 ⟨(mem_filter.1 h2.1).1, e, h1.2⟩
        have he : ({u ∈ U | fracG U H f v u} : Finset V) =
            ({u ∈ U | u ≠ v ∧ ¬ H v u} : Finset V).erase (f v) := by
          ext u; simp only [mem_filter, mem_erase]; unfold fracG; constructor
          · rintro ⟨a, -, -, b, c, d⟩; exact ⟨d.symm, a, b, c⟩
          · rintro ⟨d, a, b, c⟩; exact ⟨a, hvU, a, b, c, d.symm⟩
        rw [he] at ho
        have := card_erase_add_one hm
        rw [← this] at h3
        rcases ho with ⟨a, ha⟩; rcases h3 with ⟨b, hb⟩; omega
    by_contra hc
    push Not at hc
    have h2 := hI.h2 P (filter_subset _ _) P (filter_subset _ _) hc.le hc.le
    have h3 : #P.offDiag ≤ #{p ∈ P ×ˢ P | H p.1 p.2} := by
      refine card_le_card fun p hp => ?_
      obtain ⟨a, b, n⟩ := mem_offDiag.1 hp
      refine mem_filter.2 ⟨mem_product.2 ⟨a, b⟩, ?_⟩
      by_contra h
      exact f3 _ (hPO _ a).1 _ (hPO _ b).1 n (hPO _ a).2 (hPO _ b).2 h
    have h4 : #P * #P = #P.offDiag + #P := by
      rw [offDiag_card]; exact (Nat.sub_add_cancel (Nat.le_mul_self _)).symm
    have h5 : (2 : ℝ) ≤ #P := by exact_mod_cast (by omega : 2 ≤ #P)
    have h3' : (#P.offDiag : ℝ) ≤ #{p ∈ P ×ˢ P | H p.1 p.2} := by exact_mod_cast h3
    have h4' : (#P : ℝ) * #P = #P.offDiag + #P := by exact_mod_cast h4
    have h6 : z * #P * #P ≤ 1 / 4 * #P * #P := by gcongr
    nlinarith

/-- The complement of `G` has small degrees. -/
lemma fracLevel_deg {adj H : V → V → Prop} {U : Finset V} {z τ : ℝ} {k₀ : ℕ} (h : IsTour adj)
    (hI : Inv adj U H z τ k₀) (hτ : τ ≤ #U) (hz : 0 ≤ z) (f : V → V) {v : V} (hv : v ∈ U) :
    (#{u ∈ U | u ≠ v ∧ ¬ fracG U H f v u} : ℝ) ≤
      2 * z * #U + 1 := by
  have hs : ({u ∈ U | u ≠ v ∧ ¬ fracG U H f v u} : Finset V) ⊆
      ({w ∈ nb adj U true v | H v w} ∪ {w ∈ nb adj U false v | H v w}) ∪ {f v} := by
    intro u hu
    obtain ⟨a, b, c⟩ := mem_filter.1 hu
    unfold fracG at c
    simp only [mem_union, mem_filter, mem_singleton, nb, if_true, Bool.false_eq_true, if_false]
    have := h.total b
    tauto
  have hb : ∀ s, (#{w ∈ nb adj U s v | H v w} : ℝ) ≤ z * #U := fun s => by
    refine (hI.h1 v hv v hv s).trans (mul_le_mul_of_nonneg_left (max_le ?_ hτ) hz)
    have : nb adj U s v ⊆ U := by unfold nb; split_ifs <;> exact filter_subset _ _
    exact_mod_cast card_le_card this
  have h1 := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_singleton] at h1
  have h2 : (#{u ∈ U | u ≠ v ∧ ¬ fracG U H f v u} : ℝ) ≤
    #{w ∈ nb adj U true v | H v w} + #{w ∈ nb adj U false v | H v w} + 1 := by exact_mod_cast h1
  linarith [hb true, hb false]

/-- The complement of `G` is sparse. -/
lemma fracLevel_sparse {adj H : V → V → Prop} {U : Finset V} {z τ : ℝ} {k₀ : ℕ}
    (hI : Inv adj U H z τ k₀) (f : V → V) {X Z : Finset V} (hX : X ⊆ U) (hZ : Z ⊆ U)
    (kX : k₀ ≤ #X) (kZ : k₀ ≤ #Z) :
    (#{p ∈ X ×ˢ Z | p.1 ≠ p.2 ∧ ¬ fracG U H f p.1 p.2} : ℝ) ≤
      z * #X * #Z + #X := by
  have hs : ({p ∈ X ×ˢ Z | p.1 ≠ p.2 ∧ ¬ fracG U H f p.1 p.2} : Finset (V × V)) ⊆
      {p ∈ X ×ˢ Z | H p.1 p.2} ∪ X.image fun x => (x, f x) := by
    rintro ⟨x, y⟩ hp
    obtain ⟨a, b, c⟩ := mem_filter.1 hp
    have a' := mem_product.1 a
    have a1 := hX a'.1
    have a2 := hZ a'.2
    rw [mem_union, mem_filter, mem_image]
    by_cases e : H x y
    · exact Or.inl ⟨a, e⟩
    · refine Or.inr ⟨x, a'.1, ?_⟩
      by_contra g
      exact c ⟨a1, a2, b.symm, e, fun g' => g (by simpa using g')⟩
  have h1 := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))
  have h2 := hI.h2 X hX Z hZ kX kZ
  exact (Nat.cast_le.2 h1).trans (by push_cast; linarith)

/-- Steps 1 and 2. -/
theorem fracLevel (hF : FracStmt) : FracLevelStmt := by
  intro δ hδ hδ1
  obtain ⟨ζ, C, hζ, hC, hF⟩ := hF δ hδ hδ1
  refine ⟨min (ζ / 4) (1 / 4), C, by positivity, hC, fun z k₀ hz hzζ hk => ?_⟩
  have hz1 := hzζ.trans (min_le_left _ _)
  have hz2 := hzζ.trans (min_le_right _ _)
  have hk0 : (0 : ℝ) < k₀ := lt_of_lt_of_le (by positivity) hk
  have hk1 : 1 ≤ ζ / 4 * k₀ := by
    have := (div_le_iff₀ (by positivity)).1 hk
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left (ζ / 4) (1 / 4)) hk0.le]
  set M : ℝ := 3 + k₀ / ζ + 2 / ζ with hM
  have p1 : 0 < k₀ / ζ := by positivity
  have p2 : 0 < 2 / ζ := by positivity
  have hM1 : 1 ≤ M := by linarith
  refine ⟨⌈M ^ 8⌉₊, fun V adj H U τ h hm hτ hI hD => ?_⟩
  have hm : M ^ 8 ≤ #U := Nat.ceil_le.1 hm
  have hmM : M ≤ #U := (le_self_pow₀ hM1 (by norm_num)).trans hm
  have hK : M ≤ (#U : ℝ) ^ (1 / 8 : ℝ) := by
    calc M = (M ^ 8) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hm (by norm_num)
  have hτU : τ ≤ #U := hτ.2.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le (hM1.trans hmM) (by norm_num : (0.985 : ℝ) ≤ 1))
  obtain ⟨f, -, hG⟩ := fracLevel_parity hI hz2 (by exact_mod_cast hk0)
  obtain ⟨x, x1, x2, x3, x4⟩ := hF V adj (fracG U H f) U ((#U : ℝ) ^ (1 / 8 : ℝ)) k₀ h hG.symm
    (fun a b e => let t := hG.sub a b e; ⟨t.1, t.2.1, t.2.2.1⟩) hD (by linarith) hk0
    (by have : k₀ / ζ ≤ (#U : ℝ) ^ (1 / 8 : ℝ) := by linarith
        rw [div_le_iff₀ hζ] at this; linarith)
    (fun v hv => (fracLevel_deg h hI hτU hz.le f hv).trans (by
      have : 2 / ζ ≤ (#U : ℝ) := by linarith
      rw [div_le_iff₀ hζ] at this
      nlinarith [mul_le_mul_of_nonneg_right hz1 (Nat.cast_nonneg (α := ℝ) #U)]))
    (fun X hX Z hZ kX kZ => (fracLevel_sparse hI f hX hZ (by exact_mod_cast kX)
      (by exact_mod_cast kZ)).trans (by
        have a : (0 : ℝ) ≤ #X := Nat.cast_nonneg _
        have b : z * #X * #Z ≤ ζ / 4 * #X * #Z := by gcongr
        have c : 1 ≤ ζ / 4 * #Z := hk1.trans (by gcongr)
        have d := mul_le_mul_of_nonneg_left c a
        have e : 0 ≤ ζ * #X * #Z := by positivity
        nlinarith))
  exact ⟨_, x, hG, ⟨x1, x2, x3, x4⟩⟩


end LargeN
