module

public import LargeN.Interfaces
public import CDRBicolour.Absorption.BRIFinal
public import CDRBicolour.Absorption.ResidualHinge
public import CDRBicolour.Absorption.Corners.GenSeedMulti

@[expose] public section

/-!
# Completion (Theorem 6.1, sufficiency)

`completion_of` derives `CompletionStmt (1 / 10 ^ 7)` from Theorem T for three classes (`TheoremT`)
and from condition (T2) for dense graphs (`PhysicalStmt`).
-/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

open CDRBicolour.Absorption CDRBicolour.Absorption.Refined CDRBicolour.Absorption.Corners
open TypedTriangle (IsDiffuseSeed IsPhysical edges CommonNbrCond HingeCond IsDecomposition triEdges
  IsAllowed Host)

/-- Theorem 6.2 (Theorem T) for three classes and two-class triangles. -/
def TheoremT : Prop := ∃ n₀ : ℕ, ∀ {X : Type} [Fintype X] (H : Host X (Fin 3)),
  n₀ ≤ Fintype.card X → (∃ μ : Finset X → ℝ, IsDiffuseSeed H cdrF 4 μ) →
  IsPhysical H cdrF (edges H) → CommonNbrCond H cdrF (1 / 32) → HingeCond H cdrF (1 / 32) 6 →
  ∃ D, IsDecomposition H cdrF (edges H) D

/-- Condition (T2) for dense graphs. -/
def PhysicalStmt : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (lab : V → Fin 3)
  (L : Finset (Sym2 V)) {Δ : ℕ} (_ : ∀ p, degL L p ≤ Δ)
  (_ : ∀ k, Fintype.card V + 8 ≤ 4 * csz lab k) (_ : 64 * Δ + 64 ≤ Fintype.card V)
  (_ : ∀ v, Even #{u | (rG L).Adj v u})
  (_ : #{p : V × V | (rG L).Adj p.1 p.2 ∧ lab p.1 ≠ lab p.2} =
    2 * #{p : V × V | (rG L).Adj p.1 p.2 ∧ lab p.1 = lab p.2}),
  IsPhysical (rHost lab L) cdrF (edges (rHost lab L))

section Seed

variable {X : Type} [Fintype X] [DecidableEq X] {lab : X → Fin 3} {L : Finset (Sym2 X)}

/-- Membership in `cdrF`. -/
lemma compl_cdrF {a b k : Fin 3} : ({a, b, k} : Multiset (Fin 3)) ∈ cdrF ↔
    (a = b ∧ b ≠ k) ∨ (a = k ∧ a ≠ b) ∨ (b = k ∧ a ≠ b) := by
  refine ⟨fun h => ?_, cdrF_of⟩
  rcases cdrF_cases h with ⟨h, h'⟩ | h | h
  · exact Or.inl ⟨h, h ▸ h'⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

lemma compl_csz_sum (lab : X → Fin 3) :
    (csz lab 0 : ℝ) + csz lab 1 + csz lab 2 = Fintype.card X := by
  have h := card_eq_sum_card_fiberwise (f := lab) (s := univ) (t := univ) (by simp)
  rw [Fin.sum_univ_three, card_univ] at h
  unfold csz; exact_mod_cast h.symm

/-- Loads of the constant weight in the complete graph. -/
lemma compl_load {τ : ℝ} (hn : 0 < Fintype.card X)
    (hc : ∀ i, |(csz lab i : ℝ) - Fintype.card X / 3| ≤ τ * Fintype.card X) (e : E0 X) :
    |MincG lab cdrF (fun _ => 3 / (2 * (Fintype.card X : ℝ))) e - 1| ≤
      3 / 2 * τ + 3 / Fintype.card X := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ u v =>
  have huv : u ≠ v := by simpa using he
  have hs := compl_csz_sum lab
  have hn' : (0 : ℝ) < Fintype.card X := by exact_mod_cast hn
  set n : ℝ := (Fintype.card X : ℝ)
  have key : ∃ m : ℝ, MincG lab cdrF (fun _ => 3 / (2 * n)) ⟨s(u, v), he⟩ = m * (3 / (2 * n)) ∧
      |m - 2 * n / 3| ≤ τ * n + 2 := by
    have h1 : MincG lab cdrF (fun _ => 3 / (2 * n)) ⟨s(u, v), he⟩ = _ :=
      edge_sum_top' lab cdrF (fun _ => 3 / (2 * n)) huv _ (fun T => by rw [mem_filter])
    have h2 := sum_by_label lab (fun k => ({lab u, lab v, k} : Multiset (Fin 3)) ∈ cdrF)
      (fun _ => 3 / (2 * n)) (u := u) (v := v)
    have h3 := fun k => card_third lab huv k
    have h0 := abs_le.1 (hc 0)
    have h0' := abs_le.1 (hc 1)
    have h0'' := abs_le.1 (hc 2)
    rw [h1]
    refine ⟨∑ k, if ({lab u, lab v, k} : Multiset (Fin 3)) ∈ cdrF then
      (csz lab k : ℝ) - (if lab u = k then 1 else 0) - (if lab v = k then 1 else 0) else 0, ?_, ?_⟩
    · refine Eq.trans (by convert h2) ?_
      rw [sum_mul]
      refine sum_congr rfl fun k _ => ?_
      split_ifs with hk
      all_goals first
        | (rw [zero_mul])
        | (congr 1; have := h3 k; simp_all [csz])
    · simp only [compl_cdrF, Fin.sum_univ_three]
      generalize lab u = a
      generalize lab v = b
      rw [abs_le]
      fin_cases a <;> fin_cases b <;> simp <;> constructor <;> linarith
  obtain ⟨m, h1, h2⟩ := key
  rw [h1, show m * (3 / (2 * n)) - 1 = (m - 2 * n / 3) * (3 / (2 * n)) by field_simp, abs_mul,
    abs_of_pos (show 0 < 3 / (2 * n) by positivity)]
  calc _ ≤ (τ * n + 2) * (3 / (2 * n)) := by gcongr
    _ = _ := by field_simp

/-- Ordered pairs count every edge twice. -/
lemma compl_double (f : Sym2 X → ℝ) :
    ∑ p : X × X with (rG L).Adj p.1 p.2, f s(p.1, p.2) =
      2 * ∑ e ∈ edges (rHost lab L), f e := by
  rw [← sum_fiberwise_of_maps_to (g := fun p : X × X => s(p.1, p.2)) (t := edges (rHost lab L))
    (fun p hp => mem_edges_rHost.2 (mem_filter.1 hp).2), mul_sum]
  refine sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ u v =>
  have ha : (rG L).Adj u v := mem_edges_rHost.1 he
  have : (({p : X × X | (rG L).Adj p.1 p.2} : Finset (X × X)).filter
      fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Sym2.eq_iff,
      Prod.mk.injEq]
    constructor
    · exact fun h => h.2
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨ha, by simp⟩
      · exact ⟨ha.symm, by simp⟩
  rw [this, sum_pair (by simp [ha.ne]), Sym2.eq_swap (a := v)]
  ring

/-- (ii) says that the edge set is balanced. -/
lemma compl_balanced (h : #{p : X × X | (rG L).Adj p.1 p.2 ∧ lab p.1 ≠ lab p.2} =
    2 * #{p : X × X | (rG L).Adj p.1 p.2 ∧ lab p.1 = lab p.2}) :
    ellG' (wl lab) (fun e : E0 X => if e.1 ∈ L then 0 else 1) = 0 := by
  have h1 := compl_double (lab := lab) (L := L) (wl lab)
  have h2 : ∑ p : X × X with (rG L).Adj p.1 p.2, wl lab s(p.1, p.2) = 0 := by
    simp only [wl, Sym2.lift_mk]
    rw [sum_ite, sum_const, sum_const, filter_filter, filter_filter, nsmul_eq_mul, nsmul_eq_mul]
    have : (#{p : X × X | (rG L).Adj p.1 p.2 ∧ ¬ lab p.1 = lab p.2} : ℝ) =
      2 * #{p : X × X | (rG L).Adj p.1 p.2 ∧ lab p.1 = lab p.2} := by exact_mod_cast h
    rw [this]; ring
  have h3 : ellG' (wl lab) (fun e : E0 X => if e.1 ∈ L then 0 else 1) =
      ∑ e ∈ edges (rHost lab L), wl lab e := by
    rw [← sum_E0 (wl lab) (edges (rHost lab L))]
    · simp only [ellG', LinearMap.coe_mk, AddHom.coe_mk]
      refine sum_congr rfl fun e _ => ?_
      obtain ⟨e, he⟩ := e
      induction e using Sym2.ind with
      | _ u v =>
      have huv : u ≠ v := by simpa using he
      have : s(u, v) ∈ edges (rHost lab L) ↔ s(u, v) ∉ L := by
        rw [mem_edges_rHost, rG_adj]; simp [huv]
      by_cases hL : s(u, v) ∈ L <;> simp [this, hL]
    · intro f hf
      induction f using Sym2.ind with
      | _ u v => simpa using (mem_edges_rHost.1 hf).ne
  rw [h3]; linarith

/-- (T1). -/
lemma compl_seed {Δ : ℕ} (hdeg : ∀ p, degL L p ≤ Δ) (hn : 10 ^ 7 ≤ Fintype.card X)
    (hΔ : 10 ^ 7 * Δ ≤ Fintype.card X)
    (hc : ∀ i, |(csz lab i : ℝ) - Fintype.card X / 3| ≤ 1 / 10 ^ 7 * Fintype.card X)
    (hcls : ∀ k, Fintype.card X + 8 ≤ 4 * csz lab k)
    (h : #{p : X × X | (rG L).Adj p.1 p.2 ∧ lab p.1 ≠ lab p.2} =
      2 * #{p : X × X | (rG L).Adj p.1 p.2 ∧ lab p.1 = lab p.2}) :
    ∃ μ, IsDiffuseSeed (rHost lab L) cdrF 4 μ := by
  have hn' : (10000000 : ℝ) ≤ Fintype.card X := by exact_mod_cast hn
  have hΔ' : (10000000 : ℝ) * Δ ≤ Fintype.card X := by exact_mod_cast hΔ
  have hn0 : (0 : ℝ) < Fintype.card X := by linarith
  obtain ⟨B⟩ := bri_of_balanced (lab := lab) (m := (Fintype.card X + 8) / 4)
    (fun k => by have := hcls k; omega) (by omega) (by omega)
  let B' : BRIM lab cdrF (fun _ : Unit => wl lab) 52000 :=
    ⟨B.Φ, fun d hd => B.exact d (hd ()), fun d hd => B.bound d (hd ())⟩
  have := multi_residual_seed (lab := lab) (F := cdrF) (W := fun _ : Unit => wl lab) L
    (fun _ T hT => wl_tri hT) (K := 52000) (C₀ := 2)
    (η := 3 / 2 * (1 / 10 ^ 7) + 3 / Fintype.card X) (by norm_num) (by norm_num) (by positivity)
    B' (fun _ => compl_balanced h) (μ₀ := fun _ => 3 / (2 * (Fintype.card X : ℝ)))
    (fun T _ => ⟨by gcongr; norm_num, by rw [div_le_div_iff₀ (by positivity) hn0]; nlinarith⟩)
    (compl_load (by omega) hc) hdeg (by omega)
    (by
      have e : (3 / 2 * (1 / 10 ^ 7) + 3 / (Fintype.card X : ℝ)) * Fintype.card X =
        3 / 2 * (1 / 10 ^ 7) * Fintype.card X + 3 := by field_simp
      rw [mul_assoc (4 * 52000 * 2 : ℝ), e]; linarith)
  norm_num at this
  exact this

end Seed

/-- Theorem 6.1 on a full vertex type. -/
lemma compl_univ (hT : TheoremT) (hP : PhysicalStmt) : ∃ n₃ : ℕ, ∀ {X : Type} [Fintype X]
    (lab : X → Fin 3) (G : X → X → Prop), (∀ x y, G x y → G y x) → (∀ x, ¬ G x x) →
    n₃ ≤ Fintype.card X →
    (∀ i, |(#{v | lab v = i} : ℝ) - Fintype.card X / 3| ≤ 1 / 10 ^ 7 * Fintype.card X) →
    (∀ v, (#{u | u ≠ v ∧ ¬ G v u} : ℝ) ≤ 1 / 10 ^ 7 * Fintype.card X) →
    (∀ v, Even #{u | G v u}) →
    #{p : X × X | G p.1 p.2 ∧ lab p.1 ≠ lab p.2} =
      2 * #{p : X × X | G p.1 p.2 ∧ lab p.1 = lab p.2} →
    ∃ D : Finset (Finset X), (∀ T ∈ D, TwoClass lab G T) ∧
      ∀ x y, G x y → ∃! T, T ∈ D ∧ x ∈ T ∧ y ∈ T := by
  obtain ⟨n₀, hT⟩ := hT
  refine ⟨n₀ + 10 ^ 7, fun {X} _ lab G hs hi hn hc hd he hb => ?_⟩
  set L : Finset (Sym2 X) :=
    ({p : X × X | p.1 ≠ p.2 ∧ ¬ G p.1 p.2} : Finset (X × X)).image fun p => s(p.1, p.2) with hL
  have mL : ∀ x y, s(x, y) ∈ L ↔ x ≠ y ∧ ¬ G x y := by
    intro x y
    simp only [hL, mem_image, mem_filter, mem_univ, true_and, Prod.exists, Sym2.eq_iff]
    constructor
    · rintro ⟨a, b, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact h
      · exact ⟨h.1.symm, fun g => h.2 (hs _ _ g)⟩
    · exact fun h => ⟨x, y, h, by simp⟩
  have mG : ∀ x y, (rG L).Adj x y ↔ G x y := by
    intro x y
    rw [rG_adj, mL]
    by_cases hxy : x = y
    · subst hxy; simp [hi]
    · simp [hxy]
  have hdeg : ∀ p, degL L p ≤ Fintype.card X / 10 ^ 7 := by
    intro p
    have e : degL L p = #{u | u ≠ p ∧ ¬ G p u} := by
      unfold degL nbL; congr 1; ext u
      simp only [mem_filter, mem_univ, true_and, mL]
      exact and_congr_right fun _ => not_congr ⟨hs _ _, hs _ _⟩
    have h := hd p
    rw [← e] at h
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have : (degL L p : ℝ) * 10 ^ 7 ≤ Fintype.card X := by norm_num at h ⊢; linarith
    exact_mod_cast this
  have hcls : ∀ k, Fintype.card X + 8 ≤ 4 * csz lab k := by
    intro k
    have h := (abs_le.1 (hc k)).1
    have hn' : (10000000 : ℝ) ≤ Fintype.card X := by
      exact_mod_cast (show 10000000 ≤ Fintype.card X by omega)
    have : (Fintype.card X : ℝ) + 8 ≤ 4 * csz lab k := by
      unfold csz; linarith
    exact_mod_cast this
  have hb' : #{p : X × X | (rG L).Adj p.1 p.2 ∧ lab p.1 ≠ lab p.2} =
      2 * #{p : X × X | (rG L).Adj p.1 p.2 ∧ lab p.1 = lab p.2} := by simpa only [mG] using hb
  have h64 : 64 * (Fintype.card X / 10 ^ 7) + 64 ≤ Fintype.card X := by omega
  obtain ⟨D, hD1, hD2, hD3⟩ := hT (rHost lab L) (by omega)
    (compl_seed hdeg (by omega) (by omega) hc hcls hb')
    (hP lab L hdeg hcls h64 (by simpa only [mG] using he) hb')
    (residual_H3 hdeg hcls h64) (residual_H4 hdeg hcls h64)
  have mT : ∀ (T : Finset X) (x y : X), x ≠ y → (s(x, y) ∈ triEdges T ↔ x ∈ T ∧ y ∈ T) := by
    intro T x y hxy; simp [triEdges, hxy]
  refine ⟨D, fun T hTD => ?_, fun x y hxy => ?_⟩
  · obtain ⟨h3, ha, hF⟩ := hD1 T hTD
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 h3
    have g : ∀ a ∈ ({x, y, z} : Finset X), ∀ b ∈ ({x, y, z} : Finset X), a ≠ b → G a b :=
      fun a h b h' n => (mG a b).1 (ha a h b h' n)
    have hF' : ({x, y, z} : Finset X).val.map lab ∈ cdrF := hF
    rw [val_map_triple lab hxy hxz.symm hyz.symm] at hF'
    have g1 := g x (by simp) y (by simp) hxy
    have g2 := g x (by simp) z (by simp) hxz
    have g3 := g y (by simp) z (by simp) hyz
    rcases compl_cdrF.1 hF' with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨x, y, z, hxy, a, by rw [a]; exact b.symm, g1, g2, g3, rfl⟩
    · exact ⟨x, z, y, hxz, a, b.symm, g2, g1, hs _ _ g3, by ext; simp; tauto⟩
    · exact ⟨y, z, x, hyz, a, b, g3, hs _ _ g1, hs _ _ g2, by ext; simp; tauto⟩
  · have hne : x ≠ y := fun h => hi y (h ▸ hxy)
    have hm : s(x, y) ∈ edges (rHost lab L) := mem_edges_rHost.2 ((mG x y).2 hxy)
    rw [← hD3, mem_biUnion] at hm
    obtain ⟨T, hTD, hT'⟩ := hm
    refine ⟨T, ⟨hTD, (mT T x y hne).1 hT'⟩, fun T' h => ?_⟩
    by_contra hn'
    exact disjoint_left.1 (hD2 h.1 hTD hn') ((mT T' x y hne).2 h.2) hT'

/-- Counting in the subtype. -/
lemma compl_card_sub {V : Type} (A : Finset V) (p : V → Prop) {_ : Fintype A} {q : A → Prop}
    {_ : DecidablePred q} [DecidablePred p] (h : ∀ x, q x ↔ p x) :
    #{x : A | q x} = #{x ∈ A | p x} := by
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1; ext x; simp [h, and_comm]

/-- Counting pairs in the subtype. -/
lemma compl_card_sub₂ {V : Type} (A : Finset V) (p : V × V → Prop) {_ : Fintype A}
    {q : A × A → Prop} {_ : DecidablePred q} [DecidablePred p]
    (h : ∀ x, q x ↔ p (x.1, x.2)) : #{x : A × A | q x} = #{x ∈ A ×ˢ A | p x} := by
  rw [← card_map ((Function.Embedding.subtype _).prodMap (Function.Embedding.subtype _))]
  congr 1; ext ⟨x, y⟩; simp [h]; tauto

/-- Theorem 6.1, sufficiency, from Theorem T and (T2). -/
theorem completion_of (hT : TheoremT) (hP : PhysicalStmt) : CompletionStmt (1 / 10 ^ 7) := by
  obtain ⟨n₃, h⟩ := compl_univ hT hP
  refine ⟨n₃, fun V A c G hs hi hn hc hd he hb => ?_⟩
  have hcard : Fintype.card A = #A := Fintype.card_coe A
  obtain ⟨D, h1, h2⟩ := h (X := A) (fun x => c x) (fun x y => G x y) (fun x y => hs x y)
    (fun x => hi x) (by rw [hcard]; exact hn)
    (fun i => by
      rw [hcard, compl_card_sub A (fun v => c v = i)]
      · convert hc i
      · exact fun _ => Iff.rfl)
    (fun v => by
      rw [hcard, compl_card_sub A (fun u => u ≠ v ∧ ¬ G v u)]
      · convert hd v v.2
      · exact fun u => and_congr_left' (not_congr Subtype.ext_iff))
    (fun v => by
      rw [compl_card_sub A (fun u => G v u)]
      · convert he v v.2
      · exact fun _ => Iff.rfl)
    (by
      rw [compl_card_sub₂ A (fun p => G p.1 p.2 ∧ c p.1 ≠ c p.2),
        compl_card_sub₂ A (fun p => G p.1 p.2 ∧ c p.1 = c p.2)]
      · convert hb
      · exact fun _ => Iff.rfl
      · exact fun _ => Iff.rfl)
  let f : Finset A ↪ Finset V := mapEmbedding (Function.Embedding.subtype _) |>.toEmbedding
  have mf : ∀ (T : Finset A) (x : V) (hx : x ∈ A), x ∈ f T ↔ ⟨x, hx⟩ ∈ T := by
    intro T x hx; simp [f, hx]
  refine ⟨D.map f, fun T hTD => ?_, fun x hx y hy hxy => ?_⟩
  · obtain ⟨T, hT', rfl⟩ := mem_map.1 hTD
    refine ⟨fun x hx => ?_, ?_⟩
    · simp only [f, RelEmbedding.coe_toEmbedding, mapEmbedding_apply, mem_map] at hx
      obtain ⟨y, -, rfl⟩ := hx; exact y.2
    · obtain ⟨u, v, z, a, b, d, e1, e2, e3, rfl⟩ := h1 T hT'
      exact ⟨u, v, z, fun h => a (Subtype.ext h), b, d, e1, e2, e3, by simp [f]⟩
  · obtain ⟨T, ⟨t1, t2, t3⟩, t4⟩ := h2 ⟨x, hx⟩ ⟨y, hy⟩ hxy
    refine ⟨f T, ⟨mem_map_of_mem _ t1, (mf T x hx).2 t2, (mf T y hy).2 t3⟩, ?_⟩
    rintro T' ⟨hT', a, b⟩
    obtain ⟨T', q, rfl⟩ := mem_map.1 hT'
    rw [t4 T' ⟨q, (mf T' x hx).1 a, (mf T' y hy).1 b⟩]

end LargeN
