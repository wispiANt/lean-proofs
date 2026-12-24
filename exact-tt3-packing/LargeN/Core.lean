module

public import LargeN.Interfaces

@[expose] public section

/-!
# Section 7.4 to 7.6: from the core to a packing
-/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

variable {V : Type} {adj : V → V → Prop} {A : Finset V} {c : V → Fin 3}

/-- A symmetric irreflexive relation has an even number of ordered pairs. -/
lemma core_even (P : V → V → Prop) (hs : ∀ x y, P x y → P y x) (hi : ∀ x, ¬ P x x) :
    Even #{p ∈ A ×ˢ A | P p.1 p.2} := by
  have h : ∑ p ∈ A ×ˢ A with P p.1 p.2, (1 : ZMod 2) = 0 := by
    refine sum_involution (fun p _ => p.swap) (fun _ _ => by decide) ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨x, y⟩ hp - e
      have e' : y = x := congrArg Prod.fst e
      subst e'
      exact hi _ (mem_filter.1 hp).2
    · rintro ⟨x, y⟩ hp
      simp only [mem_filter, mem_product, Prod.swap] at hp ⊢
      exact ⟨hp.1.symm, hs _ _ hp.2⟩
  rw [sum_const, nsmul_eq_mul, mul_one] at h
  exact (ZMod.natCast_eq_zero_iff_even).1 h

lemma core_degIn_or (P Q : V → V → Prop) (v : V) :
    degIn A (fun x y => P x y ∨ Q x y) v ≤ degIn A P v + degIn A Q v := by
  unfold degIn
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro u hu
  simp only [mem_union, mem_filter] at hu ⊢
  tauto

/-- Splitting a filter count along a subrelation. -/
lemma core_split {α : Type} (s : Finset α) (P Q : α → Prop) (h : ∀ x ∈ s, Q x → P x) :
    #{x ∈ s | P x} = #{x ∈ s | P x ∧ ¬ Q x} + #{x ∈ s | Q x} := by
  rw [← card_filter_add_card_filter_not (s := {x ∈ s | P x}) (fun x => ¬ Q x), filter_filter,
    filter_filter]
  congr 2
  exact filter_congr fun x hx => ⟨fun a => not_not.1 a.2, fun a => ⟨h x hx a, not_not.2 a⟩⟩

/-- Without defects a two-class triangle is a transitive triple. -/
lemma core_tr (h : IsTour adj) {G : V → V → Prop} {T : Finset V} (hG : ∀ x y, G x y → G y x)
    (hd : ∀ x y, G x y → c x = c y + 1 → ¬ adj x y) (hT : TwoClass c G T) : Tr adj T := by
  obtain ⟨u, v, z, n, e, hz, -, h1, h2, rfl⟩ := hT
  have nu : u ≠ z := fun x => hz (x ▸ rfl)
  have nv : v ≠ z := fun x => hz (by rw [e, x])
  have hr : ({u, v, z} : Finset V) = {z, u, v} := by ext; simp; tauto
  have h3 : c z = c u + 1 ∨ c u = c z + 1 := by
    generalize c z = a at hz ⊢; generalize c u = b at hz ⊢
    revert a b; decide
  rw [hr]
  rcases h3 with h3 | h3
  · exact h.tr_in (h.of_not nu.symm (hd _ _ (hG _ _ h1) h3))
      (h.of_not nv.symm (hd _ _ (hG _ _ h2) (e ▸ h3))) n
  · exact h.tr_out (h.of_not nu (hd _ _ h1 h3)) (h.of_not nv (hd _ _ h2 (e ▸ h3))) n

lemma core_two {G : V → V → Prop} {T : Finset V} (hG : ∀ x y, G x y → G y x)
    (hT : TwoClass c G T) {x y : V} (hx : x ∈ T) (hy : y ∈ T) (n : x ≠ y) : G x y := by
  obtain ⟨u, v, z, -, -, -, h0, h1, h2, rfl⟩ := hT
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact absurd rfl n | assumption | (apply hG; assumption)

/-- 7.5 and 7.6: leave and completion, once no unused defect is left and the excess is `2L`. -/
lemma core_finish (hL : LeaveStmt) (hC : CompletionStmt (1 / 10 ^ 7)) :
    ∃ n₀ : ℕ, ∀ (V : Type) (adj : V → V → Prop) (A : Finset V) (c : V → Fin 3)
    (U : V → V → Prop) (R : ℕ), IsTour adj → (∀ x y, U x y → U y x) → n₀ ≤ #A →
    (∀ i, |(#{v ∈ A | c v = i} : ℝ) - #A / 3| ≤ 1 / 10 ^ 7 * #A) →
    (∀ v ∈ A, (degIn A U v : ℝ) ≤ 13 / 10 ^ 9 * #A) →
    (∀ p ∈ defects adj A c, U p.1 p.2) →
    (∀ i, 3 * #{v ∈ A | c v = i} + 200 ≤ 2 * R) → (R : ℝ) ≤ 1.05 * #A →
    2 * (R : ℤ) - 10 ≤ exc A c U → exc A c U ≤ 2 * R →
    ∃ D : Finset (Finset V), IsPack adj A D ∧ (∀ x y, Cov D x y → ¬ U x y) ∧
      #{p ∈ A ×ˢ A | p.1 ≠ p.2 ∧ ¬ U p.1 p.2 ∧ ¬ Cov D p.1 p.2} ≤ 2 * R := by
  obtain ⟨n₁, hL⟩ := hL
  obtain ⟨n₂, hC⟩ := hC
  refine ⟨n₁ + n₂ + 10 ^ 9, fun V adj A c U R h hU hn hs hdeg hdf hR hR' hx hx' => ?_⟩
  have hN : (10 : ℝ) ^ 9 ≤ #A := by exact_mod_cast (by omega : 10 ^ 9 ≤ #A)
  obtain ⟨G, hGdef⟩ : ∃ G : V → V → Prop, ∀ x y, G x y ↔ x ≠ y ∧ ¬ U x y := ⟨_, fun _ _ => Iff.rfl⟩
  have hGs : ∀ x y, G x y → G y x := fun x y a =>
    (hGdef _ _).2 ⟨((hGdef _ _).1 a).1.symm, fun b => ((hGdef _ _).1 a).2 (hU _ _ b)⟩
  have hGi : ∀ x, ¬ G x x := fun x a => ((hGdef _ _).1 a).1 rfl
  have hGd : ∀ v, #{u ∈ A | u ≠ v ∧ ¬ G v u} = degIn A U v := by
    intro v; unfold degIn; congr 1
    refine filter_congr fun u _ => ?_
    simp only [hGdef]
    constructor
    · rintro ⟨a, b⟩; exact ⟨a, by_contra fun e => b ⟨a.symm, e⟩⟩
    · rintro ⟨a, b⟩; exact ⟨a, fun e => e.2 b⟩
  set X := #{p ∈ A ×ˢ A | G p.1 p.2 ∧ c p.1 ≠ c p.2} with hX
  set I := #{p ∈ A ×ˢ A | G p.1 p.2 ∧ c p.1 = c p.2} with hI
  have hexc : exc A c U = (X : ℤ) - 2 * I := by
    simp only [exc, hX, hI, hGdef, and_assoc]
  have eX : Even X := by
    convert core_even (A := A) (fun x y => G x y ∧ c x ≠ c y)
      (fun x y a => ⟨hGs _ _ a.1, a.2.symm⟩) fun x a => hGi x a.1
  have eI : Even I := by
    convert core_even (A := A) (fun x y => G x y ∧ c x = c y)
      (fun x y a => ⟨hGs _ _ a.1, a.2.symm⟩) fun x a => hGi x a.1
  rw [hexc] at hx hx'
  obtain ⟨a, ha⟩ := eX
  obtain ⟨b, hb⟩ := eI
  have hR0 := hR 0
  obtain ⟨L, hLe⟩ : ∃ L : ℕ, X = 2 * I + 2 * L := ⟨a - 2 * b, by omega⟩
  have hLR : L ≤ R := by omega
  have hLR' : (L : ℝ) ≤ R := by exact_mod_cast hLR
  obtain ⟨F, Fs, FG, Fd, Fc⟩ := hL V A c G L hGs hGi (by omega)
    (fun i => (hs i).trans (by linarith))
    (fun v hv => by rw [hGd]; exact (hdeg v hv).trans (by linarith))
    (fun i => by have := hR i; omega) (by linarith) (by rw [← hX]; omega)
  obtain ⟨H, hH⟩ : ∃ H : V → V → Prop, ∀ x y, H x y ↔ G x y ∧ ¬ F x y := ⟨_, fun _ _ => Iff.rfl⟩
  have hHs : ∀ x y, H x y → H y x := fun x y a =>
    (hH _ _).2 ⟨hGs _ _ ((hH _ _).1 a).1, fun b => ((hH _ _).1 a).2 (Fs _ _ b)⟩
  obtain ⟨D, hD, hD'⟩ := hC V A c H hHs (fun x a => hGi x ((hH _ _).1 a).1) (by omega) hs
    (fun v hv => by
      have h1 : #{u ∈ A | u ≠ v ∧ ¬ H v u} ≤ degIn A U v + 4 := by
        rw [← hGd]
        refine (card_le_card ?_).trans ((card_union_le _ _).trans
          (Nat.add_le_add_left (Fd v hv).1 _))
        intro u hu
        simp only [hH, mem_union, mem_filter] at hu ⊢
        tauto
      have h2 : (#{u ∈ A | u ≠ v ∧ ¬ H v u} : ℝ) ≤ degIn A U v + 4 := by exact_mod_cast h1
      have := hdeg v hv
      linarith)
    (fun v hv => by
      have h1 := core_split A (fun u => G v u) (fun u => F v u) fun u _ a => (FG _ _ a).2.2.1
      have h2 := (Fd v hv).2
      rw [Nat.even_iff]
      simp only [hH]
      omega)
    (by
      have h1 : X = #{p ∈ A ×ˢ A | (G p.1 p.2 ∧ c p.1 ≠ c p.2) ∧ ¬ F p.1 p.2} + 2 * L := by
        rw [← Fc, hX]
        convert core_split (A ×ˢ A) (fun p => G p.1 p.2 ∧ c p.1 ≠ c p.2) (fun p => F p.1 p.2)
          fun p _ a => (FG _ _ a).2.2
      have h2 : #{p ∈ A ×ˢ A | H p.1 p.2 ∧ c p.1 ≠ c p.2} =
          #{p ∈ A ×ˢ A | (G p.1 p.2 ∧ c p.1 ≠ c p.2) ∧ ¬ F p.1 p.2} := by
        congr 1; exact filter_congr fun p _ => by simp only [hH]; tauto
      have h3 : #{p ∈ A ×ˢ A | H p.1 p.2 ∧ c p.1 = c p.2} = I := by
        rw [hI]; congr 1
        refine filter_congr fun p _ => ⟨fun a => ⟨((hH _ _).1 a.1).1, a.2⟩,
          fun a => ⟨(hH _ _).2 ⟨a.1, ?_⟩, a.2⟩⟩
        exact fun e => (FG _ _ e).2.2.2 a.2
      rw [h2, h3]
      omega)
  have cov : ∀ x y, Cov D x y → H x y := fun x y ⟨n, T, hT, hx, hy⟩ =>
    core_two hHs (hD T hT).2 hx hy n
  refine ⟨D, ⟨fun T hT => ⟨(hD T hT).1, ?_⟩, fun T hT T' hT' n => ?_⟩,
    fun x y e => ((hGdef _ _).1 ((hH _ _).1 (cov x y e)).1).2, ?_⟩
  · have hT2 := (hD T hT).2
    have hsub := (hD T hT).1
    refine core_tr (G := fun x y => H x y ∧ x ∈ A ∧ y ∈ A) (c := c) h
      (fun x y a => ⟨hHs _ _ a.1, a.2.2, a.2.1⟩) (fun x y a e e' => ?_) ?_
    · exact ((hGdef _ _).1 ((hH _ _).1 a.1).1).2 (hdf (x, y) (mem_filter.2 ⟨mem_product.2 a.2, e, e'⟩))
    · obtain ⟨u, v, z, h1, h2, h3, h4, h5, h6, rfl⟩ := hT2
      have hu : u ∈ A := hsub (by simp)
      have hv : v ∈ A := hsub (by simp)
      have hz : z ∈ A := hsub (by simp)
      exact ⟨u, v, z, h1, h2, h3, ⟨h4, hu, hv⟩, ⟨h5, hu, hz⟩, ⟨h6, hv, hz⟩, rfl⟩
  · by_contra hc
    obtain ⟨x, hx, y, hy, m⟩ := one_lt_card.1 (not_le.1 hc)
    rw [mem_inter] at hx hy
    exact n ((hD' x ((hD T hT).1 hx.1) y ((hD T hT).1 hy.1)
      (cov x y ⟨m, T, hT, hx.1, hy.1⟩)).unique ⟨hT, hx.1, hy.1⟩ ⟨hT', hx.2, hy.2⟩)
  · refine le_trans (card_le_card (t := {p ∈ A ×ˢ A | F p.1 p.2}) ?_) (by omega)
    intro p hp
    obtain ⟨hpA, n, hu, hcv⟩ := mem_filter.1 hp
    refine mem_filter.2 ⟨hpA, by_contra fun hF => hcv ?_⟩
    obtain ⟨T, ⟨hT, a, b⟩, -⟩ := hD' p.1 (mem_product.1 hpA).1 p.2 (mem_product.1 hpA).2
      ((hH _ _).2 ⟨(hGdef _ _).2 ⟨n, hu⟩, hF⟩)
    exact ⟨n, T, hT, a, b⟩

/-- Sections 7.4 to 7.6. -/
theorem core {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 10 ^ 9) (hD : DefectStmt η) (hR : RaiseStmt η)
    (hL : LeaveStmt) (hC : CompletionStmt (1 / 10 ^ 7)) : CoreStmt η := by
  obtain ⟨n₁, hD⟩ := hD
  obtain ⟨n₂, hR⟩ := hR
  obtain ⟨n₃, hF⟩ := core_finish hL hC
  refine ⟨n₁ + n₂ + n₃, fun V adj A c U R h hU hn hOK hdeg hRa hRn hx hx' => ?_⟩
  have hN : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
  have hη2 : η ^ 2 ≤ 1 / 10 ^ 9 := by nlinarith
  have hs : ∀ i, |(#{v ∈ A | c v = i} : ℝ) - #A / 3| ≤ 1 / 10 ^ 7 * #A := fun i =>
    (hOK.1 i).trans (by nlinarith)
  have hηN : η * #A ≤ 1 / 10 ^ 9 * #A := mul_le_mul_of_nonneg_right h1 hN
  obtain ⟨D₁, P₁, U₁, d₁, f₁, x₁, y₁⟩ := hD V adj A c U h hU (by omega) hOK hdeg
  set W : V → V → Prop := fun x y => U x y ∨ Cov D₁ x y with hW
  have hWs : ∀ x y, W x y → W y x := fun x y a => a.imp (hU x y) Cov.symm
  have hWd : ∀ v ∈ A, (degIn A W v : ℝ) ≤ 10 * η * #A := fun v hv => by
    have a : (degIn A W v : ℝ) ≤ degIn A U v + degIn A (Cov D₁) v := by
      exact_mod_cast core_degIn_or U (Cov D₁) v
    linarith [hdeg v hv, d₁ v hv]
  have hlow : -(η ^ 2 * #A ^ 2 / 400) ≤ (exc A c W : ℝ) := by
    have a : (exc A c U : ℝ) ≤ exc A c W + 6 * #(defects adj A c) := by exact_mod_cast y₁
    have b := hOK.2.1
    have e : η ^ 3 * (#A : ℝ) ^ 2 ≤ 1 / 10 ^ 9 * (η ^ 2 * #A ^ 2) := by
      have : 0 ≤ η ^ 2 * (#A : ℝ) ^ 2 := by positivity
      nlinarith
    have : 0 ≤ η ^ 2 * (#A : ℝ) ^ 2 := by positivity
    linarith
  obtain ⟨D₂, P₂, U₂, -, d₂, x₂, y₂⟩ := hR V adj A c W R h hWs (by omega)
    (by have := (abs_le.1 (hs 0)).1; linarith) hWd (x₁.trans hx) hRn hlow
  obtain ⟨D₃, P₃, U₃, c₃⟩ := hF V adj A c (fun x y => W x y ∨ Cov D₂ x y) R h
    (fun x y a => a.imp (hWs x y) Cov.symm) (by omega) hs
    (fun v hv => by
      have a : (degIn A (fun x y => W x y ∨ Cov D₂ x y) v : ℝ) ≤
          degIn A W v + degIn A (Cov D₂) v := by exact_mod_cast core_degIn_or W (Cov D₂) v
      linarith [hWd v hv, d₂ v hv])
    (fun p hp => Or.inl (f₁ p hp)) hRa hRn x₂ y₂
  have Q := (P₁.union h P₂ fun x y a b => U₂ x y b (Or.inr a)).1
  have Q' := (Q.union h P₃ fun x y a b => U₃ x y b
    ((cov_union.1 a).elim (fun e => Or.inl (Or.inr e)) Or.inr)).1
  refine ⟨_, Q', fun x y a u => ?_, le_trans (card_le_card ?_) c₃⟩
  · rcases cov_union.1 a with a | a
    · rcases cov_union.1 a with a | a
      · exact U₁ x y a u
      · exact U₂ x y a (Or.inl u)
    · exact U₃ x y a (Or.inl (Or.inl u))
  · intro p hp
    simp only [mem_filter, cov_union, hW] at hp ⊢
    tauto

end LargeN
