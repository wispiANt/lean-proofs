module

public import CancellativeFive.Gap
public import CancellativeFive.Density
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section

/-! Eventual exactness `ex₅(n) = P(n)` for large `n`: an optimal weighted
base with fewest positive classes covers every pair of positive classes.
Its derivatives on positive classes are
at least `5λn/(n+4)`, so there are at most 30 positive classes. The uniform gap leaves
at most five, giving a value bounded by `P(n)`. -/
set_option linter.unusedSectionVars false

namespace CancellativeFive.Weighted

open Finset

section General

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `∑_v ∂_v ≤ e₄` without shared four-sets. -/
theorem sum_dpoly_le {H : Finset (Finset V)} (hc : Canc H) (hu : U4 H) {x : V → ℝ}
    (x0 : ∀ v, 0 ≤ x v) : ∑ v, dpoly H x v ≤ esym univ 4 x := by
  unfold dpoly
  set P := (univ ×ˢ H).filter (fun p : V × Finset V => p.1 ∈ p.2)
  have e2 : ∑ i, ∑ E ∈ H.filter (i ∈ ·), ∏ k ∈ E.erase i, x k
      = ∑ p ∈ P, ∏ k ∈ p.2.erase p.1, x k := by
    rw [sum_filter, sum_product' (f := fun (i : V) (E : Finset V) =>
      if i ∈ E then ∏ k ∈ E.erase i, x k else 0)]
    simp_rw [sum_filter]
  rw [e2]
  have hP : ∀ p ∈ P, p.2 ∈ H ∧ p.1 ∈ p.2 := by
    intro p hp
    simp only [P, mem_filter, mem_product] at hp
    exact ⟨hp.1.2, hp.2⟩
  set g : V × Finset V → Finset V := fun p => p.2.erase p.1
  have inj : Set.InjOn g P := by
    intro p hp q hq hpq
    obtain ⟨hpH, hpi⟩ := hP p hp
    obtain ⟨hqH, hqi⟩ := hP q hq
    have sub : g p ⊆ p.2 ∩ q.2 := by
      intro a ha
      refine mem_inter.mpr ⟨mem_of_mem_erase ha, ?_⟩
      rw [hpq] at ha
      exact mem_of_mem_erase ha
    have c4 : (g p).card = 4 := by simp only [g]; rw [card_erase_of_mem hpi, hc.1 _ hpH]
    have EF : p.2 = q.2 := hu _ hpH _ hqH (c4 ▸ card_le_card sub)
    have ij : p.1 = q.1 := by
      by_contra hne
      have : p.1 ∈ g q := mem_erase.mpr ⟨hne, EF ▸ hpi⟩
      rw [← hpq] at this
      exact (notMem_erase _ _) this
    exact Prod.ext ij EF
  rw [← sum_image (g := g) (f := fun T => ∏ k ∈ T, x k) inj]
  unfold esym
  apply sum_le_sum_of_subset_of_nonneg
  · intro T hT
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hT
    obtain ⟨hpH, hpi⟩ := hP p hp
    rw [mem_powersetCard]
    exact ⟨subset_univ _, by simp only [g]; rw [card_erase_of_mem hpi, hc.1 _ hpH]⟩
  · intro T _ _
    exact prod_nonneg fun k _ => x0 k

theorem esym4_le {x : V → ℝ} (hx : x ∈ Simplex V) : esym univ 4 x ≤ 1 / 24 := by
  have m := maclaurin_on univ 4 (fun i _ => hx.1 i) hx.2
  rw [card_univ] at m
  set N := Fintype.card V
  have c := choose4 N
  rcases Nat.eq_zero_or_pos N with h | h
  · rw [h] at m; simp at m; linarith
  have N0 : (0 : ℝ) < N := by exact_mod_cast h
  have : (N.choose 4 : ℝ) / (N : ℝ) ^ 4 ≤ 1 / 24 := by
    rw [div_le_iff₀ (by positivity)]
    have N1 : (1 : ℝ) ≤ N := by exact_mod_cast h
    rcases lt_or_ge (N : ℝ) 3 with h3 | h3
    · have : N.choose 4 = 0 := Nat.choose_eq_zero_of_lt (by
        have : (N : ℝ) < 4 := by linarith
        exact_mod_cast this)
      rw [this]; simp
    · have a1 : (N : ℝ) * (N - 1) * (N - 2) * (N - 3) ≤ (N : ℝ) ^ 4 := by
        have q1 : (0 : ℝ) ≤ N * (N - 1) := by nlinarith
        have q2 : (0 : ℝ) ≤ N * (N - 1) * (N - 2) := mul_nonneg q1 (by linarith)
        calc (N : ℝ) * (N - 1) * (N - 2) * (N - 3) ≤ N * (N - 1) * (N - 2) * N :=
              mul_le_mul_of_nonneg_left (by linarith) q2
          _ ≤ N * (N - 1) * N * N := by
              apply mul_le_mul_of_nonneg_right _ (by linarith)
              exact mul_le_mul_of_nonneg_left (by linarith) q1
          _ ≤ N * N * N * N := by
              apply mul_le_mul_of_nonneg_right _ (by linarith)
              apply mul_le_mul_of_nonneg_right _ (by linarith)
              exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ = (N : ℝ) ^ 4 := by ring
      linarith
  linarith

/-- Euler's identity for the mixed derivative: `∑_{j ≠ i} x_j ∂_{ij} = 4 ∂_i`. -/
theorem euler2 {H : Finset (Finset V)} (h5 : ∀ E ∈ H, E.card = 5) (x : V → ℝ) (i : V) :
    ∑ j ∈ univ.erase i, x j * d2poly H x j i = 4 * dpoly H x i := by
  unfold d2poly dpoly
  simp_rw [mul_sum, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun E hE => ?_
  by_cases hi : i ∈ E
  · rw [if_pos hi]
    have e : ∀ j ∈ univ.erase i, (if j ∈ E ∧ i ∈ E then x j * ∏ k ∈ (E.erase j).erase i, x k else 0)
        = if j ∈ E.erase i then ∏ k ∈ E.erase i, x k else 0 := by
      intro j hj
      have hji : j ≠ i := ne_of_mem_erase hj
      by_cases hjE : j ∈ E
      · rw [if_pos ⟨hjE, hi⟩, if_pos (mem_erase.mpr ⟨hji, hjE⟩), erase_right_comm,
          mul_prod_erase _ _ (mem_erase.mpr ⟨hji, hjE⟩)]
      · rw [if_neg (fun h => hjE h.1), if_neg (fun h => hjE (mem_of_mem_erase h))]
    rw [sum_congr rfl e, ← sum_filter]
    have : (univ.erase i).filter (· ∈ E.erase i) = E.erase i := by
      ext j; simp only [mem_filter, mem_erase, mem_univ]; tauto
    rw [this, sum_const, card_erase_of_mem hi, h5 E hE, nsmul_eq_mul]; norm_num
  · rw [if_neg hi]
    exact sum_eq_zero fun j _ => by rw [if_neg (fun h => hi h.2)]

/-! ### Restriction to a vertex subset as a subtype -/

/-- Points of `E` inside the subtype of `S`. -/
def pre (S : Finset V) (E : Finset V) : Finset S := univ.filter fun v : S => (v : V) ∈ E

theorem pre_map {S E : Finset V} (hE : E ⊆ S) : (pre S E).map (Function.Embedding.subtype _) = E := by
  ext k
  simp only [pre, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact hv
  · intro hk; exact ⟨⟨k, hE hk⟩, hk, rfl⟩

theorem pre_inj {S E F : Finset V} (hE : E ⊆ S) (hF : F ⊆ S) (h : pre S E = pre S F) : E = F := by
  rw [← pre_map hE, ← pre_map hF, h]

theorem pre_union (S E F : Finset V) : pre S (E ∪ F) = pre S E ∪ pre S F := by
  ext v; simp [pre]

theorem pre_inter (S E F : Finset V) : pre S (E ∩ F) = pre S E ∩ pre S F := by
  ext v; simp [pre]

theorem card_pre {S E : Finset V} (hE : E ⊆ S) : (pre S E).card = E.card := by
  rw [← card_map (Function.Embedding.subtype _), pre_map hE]

/-- The family restricted to `S`, on the subtype. -/
def restr (H : Finset (Finset V)) (S : Finset V) : Finset (Finset S) :=
  (H.filter (· ⊆ S)).image (pre S)

theorem mem_restr {H : Finset (Finset V)} {S : Finset V} {E' : Finset S} :
    E' ∈ restr H S ↔ ∃ E ∈ H, E ⊆ S ∧ pre S E = E' := by
  simp [restr, and_assoc]

theorem canc_restr {H : Finset (Finset V)} (hc : Canc H) (S : Finset V) : Canc (restr H S) := by
  refine ⟨fun E' hE' => ?_, fun A' hA B' hB C' hC h => ?_⟩
  · obtain ⟨E, hE, hES, rfl⟩ := mem_restr.mp hE'
    rw [card_pre hES, hc.1 E hE]
  · obtain ⟨A, hA0, hAS, rfl⟩ := mem_restr.mp hA
    obtain ⟨B, hB0, hBS, rfl⟩ := mem_restr.mp hB
    obtain ⟨C, hC0, hCS, rfl⟩ := mem_restr.mp hC
    rw [← pre_union, ← pre_union] at h
    have := pre_inj (union_subset hAS hBS) (union_subset hAS hCS) h
    rw [hc.2 A hA0 B hB0 C hC0 this]

theorem u4_restr {H : Finset (Finset V)} {S : Finset V}
    (hu : ∀ E ∈ H, ∀ F ∈ H, E ⊆ S → F ⊆ S → 4 ≤ (E ∩ F).card → E = F) : U4 (restr H S) := by
  intro A' hA B' hB h
  obtain ⟨A, hA0, hAS, rfl⟩ := mem_restr.mp hA
  obtain ⟨B, hB0, hBS, rfl⟩ := mem_restr.mp hB
  rw [← pre_inter, card_pre (inter_subset_left.trans hAS)] at h
  rw [hu A hA0 B hB0 hAS hBS h]

theorem prod_pre {S E : Finset V} (hE : E ⊆ S) (x : V → ℝ) :
    ∏ v ∈ pre S E, x v = ∏ k ∈ E, x k := by
  conv_rhs => rw [← pre_map hE]
  rw [prod_map]; rfl

theorem poly_restr (H : Finset (Finset V)) {x : V → ℝ} :
    poly (restr H (supp x)) (fun v => x v) = poly H x := by
  rw [← poly_inSupp_eq H x]
  unfold poly restr inSupp
  rw [sum_image fun A hA B hB h =>
    pre_inj (mem_filter.mp hA).2 (mem_filter.mp hB).2 h]
  exact sum_congr rfl fun E hE => prod_pre (mem_filter.mp hE).2 x

theorem dpoly_restr (H : Finset (Finset V)) {x : V → ℝ} (v : supp x) :
    dpoly (restr H (supp x)) (fun w => x w) v = dpoly H x v := by
  rw [← Incidence.dpoly_inSupp v.2]
  unfold dpoly restr inSupp
  rw [sum_filter, sum_filter, sum_image fun A hA B hB h =>
    pre_inj (mem_filter.mp hA).2 (mem_filter.mp hB).2 h]
  refine sum_congr rfl fun E hE => ?_
  have hES := (mem_filter.mp hE).2
  have hm : v ∈ pre (supp x) E ↔ (v : V) ∈ E := by simp [pre]
  by_cases hv : (v : V) ∈ E
  · rw [if_pos (hm.mpr hv), if_pos hv]
    have : ((pre (supp x) E).erase v).map (Function.Embedding.subtype _) = E.erase v := by
      rw [map_erase, pre_map hES]; rfl
    rw [← this, prod_map]; rfl
  · rw [if_neg (fun h => hv (hm.mp h)), if_neg hv]

theorem simplex_restr {x : V → ℝ} (hx : x ∈ Simplex V) :
    (fun v : supp x => x v) ∈ Simplex (supp x) := by
  refine ⟨fun v => hx.1 v, ?_⟩
  rw [sum_coe_sort (supp x) x]
  have := sum_supp x id rfl
  simp only [id] at this
  rw [this, hx.2]

end General

end CancellativeFive.Weighted

namespace CancellativeFive

open Finset

theorem P_formula (c k : ℕ) (hk : k ≤ 4) : P (5 * c + k) = c ^ (5 - k) * (c + 1) ^ k := by
  unfold P
  rw [prod_congr rfl (fun j _ => show (5 * c + k + j) / 5 = c + (k + j) / 5 by omega)]
  obtain rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  all_goals simp [prod_range_succ]; ring

/-- **Balanced product.** Five classes summing to `n` have product at most `P(n)`. -/
theorem prod5_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.card = 5) :
    ∀ m (a : ι → ℕ), ∑ i ∈ s, a i ^ 2 = m → ∏ i ∈ s, a i ≤ P (∑ i ∈ s, a i) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a hm
  have ne : s.Nonempty := card_pos.mp (by omega)
  obtain ⟨i, hi, himax⟩ := exists_max_image s a ne
  obtain ⟨j, hj, hjmin⟩ := exists_min_image s a ne
  by_cases gap : a j + 2 ≤ a i
  · have hij : i ≠ j := fun h => by rw [h] at gap; omega
    set a' : ι → ℕ := fun k => if k = i then a i - 1 else if k = j then a j + 1 else a k
    have hj' : j ∈ s.erase i := mem_erase.mpr ⟨Ne.symm hij, hj⟩
    have rest : ∀ k ∈ (s.erase i).erase j, a' k = a k := by
      intro k hk
      have h1 := ne_of_mem_erase hk
      have h2 := ne_of_mem_erase (mem_of_mem_erase hk)
      simp only [a', if_neg h2, if_neg h1]
    have ai : a' i = a i - 1 := by simp [a']
    have aj : a' j = a j + 1 := by simp [a', Ne.symm hij]
    have split : ∀ f : ι → ℕ, ∑ k ∈ s, f k = f i + (f j + ∑ k ∈ (s.erase i).erase j, f k) :=
      fun f => by rw [← add_sum_erase _ _ hi, ← add_sum_erase _ _ hj']
    have splitp : ∀ f : ι → ℕ, ∏ k ∈ s, f k = f i * (f j * ∏ k ∈ (s.erase i).erase j, f k) :=
      fun f => by rw [← mul_prod_erase _ _ hi, ← mul_prod_erase _ _ hj']
    have rs : ∑ k ∈ (s.erase i).erase j, a' k = ∑ k ∈ (s.erase i).erase j, a k := sum_congr rfl rest
    have rs2 : ∑ k ∈ (s.erase i).erase j, a' k ^ 2 = ∑ k ∈ (s.erase i).erase j, a k ^ 2 :=
      sum_congr rfl fun k hk => by rw [rest k hk]
    have rp : ∏ k ∈ (s.erase i).erase j, a' k = ∏ k ∈ (s.erase i).erase j, a k := prod_congr rfl rest
    have sum_eq : ∑ k ∈ s, a' k = ∑ k ∈ s, a k := by
      rw [split a', split a, ai, aj, rs]; omega
    have lt : ∑ k ∈ s, a' k ^ 2 < m := by
      rw [← hm, split (fun k => a' k ^ 2), split (fun k => a k ^ 2)]
      simp only [ai, aj, rs2]
      obtain ⟨b, hb⟩ : ∃ b, a i = b + 1 := ⟨a i - 1, by omega⟩
      rw [hb, Nat.add_sub_cancel]
      have : a j + 1 ≤ b := by omega
      nlinarith
    have hp := ih _ lt a' rfl
    rw [sum_eq] at hp
    refine le_trans ?_ hp
    rw [splitp a, splitp a', ai, aj, rp]
    obtain ⟨b, hb⟩ : ∃ b, a i = b + 1 := ⟨a i - 1, by omega⟩
    rw [hb, Nat.add_sub_cancel]
    rw [← mul_assoc, ← mul_assoc]
    apply Nat.mul_le_mul_right
    nlinarith
  · push Not at gap
    set c := a j
    have rng : ∀ k ∈ s, a k = c ∨ a k = c + 1 := by
      intro k hk
      have := hjmin k hk
      have := himax k hk
      omega
    set T := s.filter (fun k => a k = c + 1)
    have cT : (s.filter (fun k => ¬ a k = c + 1)).card = 5 - T.card := by
      rw [filter_not, card_sdiff_of_subset (filter_subset _ _), hs]
    have hT5 : T.card ≤ 5 := by rw [← hs]; exact card_filter_le _ _
    have hsum : ∑ k ∈ s, a k = 5 * c + T.card := by
      rw [← sum_filter_add_sum_filter_not s (fun k => a k = c + 1)]
      rw [sum_congr rfl (fun k hk => (mem_filter.mp hk).2),
        sum_congr rfl (fun k hk => show a k = c by
          have := (mem_filter.mp hk); rcases rng k this.1 with h | h
          · exact h
          · exact absurd h this.2)]
      rw [sum_const, sum_const, smul_eq_mul, smul_eq_mul]
      rw [cT]
      have h5 := hT5
      generalize T.card = k at h5 ⊢
      obtain rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
        omega
      all_goals ring
    have hprod : ∏ k ∈ s, a k = c ^ (5 - T.card) * (c + 1) ^ T.card := by
      rw [← prod_filter_mul_prod_filter_not s (fun k => a k = c + 1)]
      rw [prod_congr rfl (fun k hk => (mem_filter.mp hk).2),
        prod_congr rfl (fun k hk => show a k = c by
          have := (mem_filter.mp hk); rcases rng k this.1 with h | h
          · exact h
          · exact absurd h this.2)]
      rw [prod_const, prod_const]
      rw [cT, mul_comm]
    rw [hsum, hprod]
    rcases Nat.lt_or_ge T.card 5 with h | h
    · rw [P_formula c T.card (by omega)]
    · have : T.card = 5 := by omega
      rw [this, show 5 * c + 5 = 5 * (c + 1) by ring, P_mul]
      simp

/-! ### Optimal weighted bases on `n` points -/

open Weighted

section Opt

variable {n : ℕ}

/-- Admissible: a cancellative base on `Fin n` with class sizes summing to `n`. -/
def Adm (n : ℕ) (B : Finset (Finset (Fin n))) (a : Fin n → ℕ) : Prop := Canc B ∧ ∑ i, a i = n

/-- Edges of the blow-up. -/
def ival (B : Finset (Finset (Fin n))) (a : Fin n → ℕ) : ℕ := ∑ E ∈ B, ∏ i ∈ E, a i

/-- Positive classes. -/
def nsupp (a : Fin n → ℕ) : Finset (Fin n) := univ.filter fun i => a i ≠ 0

/-- An optimal base whose number of positive classes is least among optimal ones. -/
def Opt (n : ℕ) (B : Finset (Finset (Fin n))) (a : Fin n → ℕ) : Prop :=
  Adm n B a ∧ (∀ B' a', Adm n B' a' → ival B' a' ≤ ival B a) ∧
    ∀ B' a', Adm n B' a' → ival B' a' = ival B a → (nsupp a).card ≤ (nsupp a').card

theorem exists_opt (hn : 1 ≤ n) : ∃ B a, Opt n B a := by
  classical
  set C := (univ ×ˢ Fintype.piFinset (fun _ : Fin n => range (n + 1))).filter
    (fun p : Finset (Finset (Fin n)) × (Fin n → ℕ) => Adm n p.1 p.2)
  have memC : ∀ B a, Adm n B a → (B, a) ∈ C := by
    intro B a h
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, Fintype.mem_piFinset.mpr fun i => ?_⟩, h⟩
    rw [mem_range]
    show a i < n + 1
    have : a i ≤ ∑ j, a j := single_le_sum (fun j _ => Nat.zero_le _) (mem_univ i)
    have := h.2
    omega
  have i0 : Fin n := ⟨0, hn⟩
  have ne : C.Nonempty := ⟨_, memC ∅ (fun k => if k = i0 then n else 0)
    ⟨⟨fun E h => absurd h (notMem_empty _), fun A h => absurd h (notMem_empty _)⟩, by simp⟩⟩
  obtain ⟨p0, hp0, hmax⟩ := exists_max_image C (fun p => ival p.1 p.2) ne
  set O := C.filter (fun p => ival p.1 p.2 = ival p0.1 p0.2)
  have neO : O.Nonempty := ⟨p0, mem_filter.mpr ⟨hp0, rfl⟩⟩
  obtain ⟨p, hp, hmin⟩ := exists_min_image O (fun p => (nsupp p.2).card) neO
  obtain ⟨hpC, hpv⟩ := mem_filter.mp hp
  refine ⟨p.1, p.2, (mem_filter.mp hpC).2, fun B' a' h => ?_, fun B' a' h he => ?_⟩
  · rw [hpv]; exact hmax _ (memC B' a' h)
  · exact hmin (B', a') (mem_filter.mpr ⟨memC B' a' h, he.trans hpv⟩)

theorem poly_cast (B : Finset (Finset (Fin n))) (a : Fin n → ℕ) :
    poly B (fun k => (a k : ℝ)) = (ival B a : ℝ) := by
  unfold poly ival; push_cast; rfl

theorem sum_shift {V : Type*} [Fintype V] [DecidableEq V] (x : V → ℝ) {i j : V} (hij : i ≠ j)
    (ε : ℝ) : ∑ k, shift x i j ε k = ∑ k, x k := by
  have e : ∀ k, shift x i j ε k = x k + (if k = i then ε else 0) - (if k = j then ε else 0) := by
    intro k; unfold shift
    by_cases hk : k = i
    · subst hk; simp [hij]
    · by_cases hk' : k = j
      · subst hk'; simp [hk]
      · simp [hk, hk']
  simp only [e, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  ring

theorem adm_of_cast {B : Finset (Finset (Fin n))} (hc : Canc B) {a b : Fin n → ℕ}
    (ha : ∑ k, a k = n) (hb : ∑ k, (b k : ℝ) = ∑ k, (a k : ℝ)) : Adm n B b := by
  refine ⟨hc, ?_⟩
  have : ((∑ k, b k : ℕ) : ℝ) = ((∑ k, a k : ℕ) : ℝ) := by push_cast; exact hb
  rw [ha] at this
  exact_mod_cast this

/-- **Pair coverage of an optimal base.** -/
theorem opt_cover {B : Finset (Finset (Fin n))} {a : Fin n → ℕ} (ho : Opt n B a) {i j : Fin n}
    (hij : i ≠ j) (hi : i ∈ nsupp a) (hj : j ∈ nsupp a) : ∃ E ∈ B, i ∈ E ∧ j ∈ E := by
  by_contra hno
  push Not at hno
  have hn' : ∀ E ∈ B, ¬ (i ∈ E ∧ j ∈ E) := fun E hE h => hno E hE h.1 h.2
  obtain ⟨⟨hc, hsum⟩, hmax, hmin⟩ := ho
  have ai : 0 < a i := Nat.pos_of_ne_zero (mem_filter.mp hi).2
  have aj : 0 < a j := Nat.pos_of_ne_zero (mem_filter.mp hj).2
  set y : Fin n → ℝ := fun k => (a k : ℝ)
  set c := dpoly B y i - dpoly B y j
  rcases le_or_gt 0 c with hc0 | hc0
  · set a1 : Fin n → ℕ := fun k => if k = i then a i + a j else if k = j then 0 else a k
    have cast1 : (fun k => (a1 k : ℝ)) = shift y i j (a j) := by
      funext k; unfold shift; simp only [a1, y]
      split_ifs <;> push_cast <;> ring
    have adm1 : Adm n B a1 := adm_of_cast hc hsum (by
      rw [show (∑ k, (a1 k : ℝ)) = ∑ k, shift y i j (a j) k from by rw [← cast1]]
      exact sum_shift y hij _)
    have v1 := poly_shift (x := y) hij hn' (a j)
    rw [← cast1, poly_cast, poly_cast] at v1
    have le1 := hmax B a1 adm1
    have eq1 : ival B a1 = ival B a := by
      apply le_antisymm le1
      have : (ival B a : ℝ) ≤ ival B a1 := by
        rw [v1]; nlinarith [(Nat.cast_nonneg (a j) : (0 : ℝ) ≤ a j)]
      exact_mod_cast this
    have sz := hmin B a1 adm1 eq1
    have ns : nsupp a1 = (nsupp a).erase j := by
      ext k
      simp only [nsupp, mem_filter, mem_univ, true_and, mem_erase, a1]
      by_cases hk : k = i
      · subst hk; simp [hij]; omega
      · by_cases hk' : k = j
        · subst hk'; simp [hk]
        · simp [hk, hk']
    rw [ns, card_erase_of_mem hj] at sz
    have : 0 < (nsupp a).card := card_pos.mpr ⟨j, hj⟩
    omega
  · set a2 : Fin n → ℕ := fun k => if k = i then 0 else if k = j then a j + a i else a k
    have cast2 : (fun k => (a2 k : ℝ)) = shift y i j (-(a i)) := by
      funext k; unfold shift; simp only [a2, y]
      split_ifs <;> push_cast <;> ring
    have adm2 : Adm n B a2 := adm_of_cast hc hsum (by
      rw [show (∑ k, (a2 k : ℝ)) = ∑ k, shift y i j (-(a i)) k from by rw [← cast2]]
      exact sum_shift y hij _)
    have v2 := poly_shift (x := y) hij hn' (-(a i))
    rw [← cast2, poly_cast, poly_cast] at v2
    have le2 := hmax B a2 adm2
    have : (ival B a2 : ℝ) ≤ ival B a := by exact_mod_cast le2
    have ai' : (0 : ℝ) < a i := by exact_mod_cast ai
    nlinarith

/-- **Derivative bound at an optimal base**, unscaled: `5 poly ≤ (n+4) ∂ᵢ`. -/
theorem opt_deriv {B : Finset (Finset (Fin n))} {a : Fin n → ℕ} (ho : Opt n B a) {i : Fin n}
    (hi : i ∈ nsupp a) :
    5 * poly B (fun k => (a k : ℝ)) ≤ (n + 4) * dpoly B (fun k => (a k : ℝ)) i := by
  obtain ⟨⟨hc, hsum⟩, hmax, -⟩ := ho
  have ai : 1 ≤ a i := Nat.pos_of_ne_zero (mem_filter.mp hi).2
  set y : Fin n → ℝ := fun k => (a k : ℝ)
  have y0 : ∀ k, 0 ≤ y k := fun k => Nat.cast_nonneg _
  have step : ∀ j ∈ univ.erase i, dpoly B y j ≤ dpoly B y i + d2poly B y j i := by
    intro j hj
    have hji : j ≠ i := ne_of_mem_erase hj
    set a3 : Fin n → ℕ := fun k => if k = j then a j + 1 else if k = i then a i - 1 else a k
    have cast3 : (fun k => (a3 k : ℝ)) = shift y j i 1 := by
      funext k; unfold shift; simp only [a3, y]
      split_ifs with h1 h2
      · push_cast; ring
      · subst h2; push_cast [Nat.cast_sub ai]; ring
      · rfl
    have adm3 : Adm n B a3 := adm_of_cast hc hsum (by
      rw [show (∑ k, (a3 k : ℝ)) = ∑ k, shift y j i 1 k from by rw [← cast3]]
      exact sum_shift y hji _)
    have v3 := poly_shift2 B y hji 1
    rw [← cast3, poly_cast, poly_cast] at v3
    have : (ival B a3 : ℝ) ≤ ival B a := by exact_mod_cast hmax B a3 adm3
    nlinarith
  have wsum : ∑ j ∈ univ.erase i, y j * dpoly B y j
      ≤ ∑ j ∈ univ.erase i, y j * (dpoly B y i + d2poly B y j i) :=
    sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (step j hj) (y0 j)
  rw [sum_congr rfl fun j _ => mul_add (y j) _ _, sum_add_distrib, ← sum_mul,
    euler2 hc.1 y i] at wsum
  have eu := euler hc.1 y
  rw [← add_sum_erase _ _ (mem_univ i)] at eu
  have ys : ∑ j ∈ univ.erase i, y j = n - y i := by
    have : ∑ j, y j = n := by simp only [y]; exact_mod_cast hsum
    rw [← add_sum_erase _ _ (mem_univ i)] at this
    linarith
  rw [ys] at wsum
  nlinarith

end Opt

/-! ### Eventual exactness -/

section Final

theorem poly_smul {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Finset V)}
    (h5 : ∀ E ∈ H, E.card = 5) (c : ℝ) (y : V → ℝ) :
    poly H (fun k => c * y k) = c ^ 5 * poly H y := by
  unfold poly; rw [mul_sum]
  exact sum_congr rfl fun E hE => by rw [prod_mul_distrib, prod_const, h5 E hE]

theorem dpoly_smul {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Finset V)}
    (h5 : ∀ E ∈ H, E.card = 5) (c : ℝ) (y : V → ℝ) (i : V) :
    dpoly H (fun k => c * y k) i = c ^ 4 * dpoly H y i := by
  unfold dpoly; rw [mul_sum]
  exact sum_congr rfl fun E hE => by
    rw [prod_mul_distrib, prod_const, card_erase_of_mem (mem_filter.mp hE).2,
      h5 E (mem_filter.mp hE).1]

/-- With at most five positive classes, at most one product contributes and it is bounded by `P n`. -/
theorem small_case {n : ℕ} {B : Finset (Finset (Fin n))} {a : Fin n → ℕ} (hc : Canc B)
    (hsum : ∑ i, a i = n) (ht : (nsupp a).card ≤ 5) : ival B a ≤ P n := by
  set S := nsupp a
  have zero : ∀ E ∈ B, ¬ E ⊆ S → ∏ i ∈ E, a i = 0 := by
    intro E _ h
    obtain ⟨k, hk, hkS⟩ := not_subset.mp h
    exact prod_eq_zero hk (by simpa [S, nsupp] using hkS)
  have eqS : ∀ E ∈ B, E ⊆ S → E = S := fun E hE h =>
    eq_of_subset_of_card_le h (by rw [hc.1 E hE]; exact ht)
  unfold ival
  rw [← sum_filter_of_ne (p := fun E => E ⊆ S) (fun E hE hne => by
    by_contra h; exact hne (zero E hE h))]
  by_cases hB : ∃ E ∈ B, E ⊆ S
  · obtain ⟨E, hE, hES⟩ := hB
    have h5 : S.card = 5 := eqS E hE hES ▸ hc.1 E hE
    have sub : B.filter (· ⊆ S) ⊆ {S} := fun F hF =>
      mem_singleton.mpr (eqS F (mem_filter.mp hF).1 (mem_filter.mp hF).2)
    calc ∑ E ∈ B.filter (· ⊆ S), ∏ i ∈ E, a i
          ≤ ∑ E ∈ ({S} : Finset (Finset (Fin n))), ∏ i ∈ E, a i := sum_le_sum_of_subset sub
      _ = ∏ i ∈ S, a i := sum_singleton _ _
      _ ≤ P n := by
          have := prod5_le S h5 _ a rfl
          have hs : ∑ i ∈ S, a i = n := by
            refine Eq.trans ?_ hsum
            exact sum_subset (subset_univ _) fun k _ hk => by simpa [S, nsupp] using hk
          rwa [hs] at this
  · push Not at hB
    rw [filter_false_of_mem fun E hE => hB E hE, sum_empty]
    exact Nat.zero_le _

/-- Bernoulli: `(n−4)⁵ ≥ n⁴ (n − 20)`. -/
theorem bern {r : ℝ} (hr : 4 ≤ r) : r ^ 4 * (r - 20) ≤ (r - 4) ^ 5 := by
  have r0 : 0 < r := by linarith
  have b := one_add_mul_le_pow (a := -4 / r) (by rw [le_div_iff₀ r0]; linarith) 5
  have e : 1 + -4 / r = (r - 4) / r := by field_simp; ring
  rw [e, div_pow, le_div_iff₀ (by positivity)] at b
  have : (1 + (5 : ℕ) * (-4 / r)) * r ^ 5 = r ^ 4 * (r - 20) := by
    field_simp; push_cast; ring
  linarith

/-- **Eventual exactness.** -/
theorem eventual_proof : ∃ N : ℕ, ∀ n ≥ N, ex₅ n = P n := by
  obtain ⟨ε, ε0, hgap⟩ := gap_uniform
  set δ : ℝ := min (625 * ε) (1 / 10) with hδ
  have δ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have δ1 : δ ≤ 1 / 10 := min_le_right _ _
  have δε : δ ≤ 625 * ε := min_le_left _ _
  refine ⟨⌈24 / δ⌉₊ + 10, fun n hn => le_antisymm ?_ (balanced n)⟩
  have hn1 : 1 ≤ n := by omega
  have nR : 24 / δ + 10 ≤ (n : ℝ) := by
    have h1 := Nat.le_ceil (24 / δ)
    have h2 : ((⌈24 / δ⌉₊ + 10 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2; linarith
  have n24 : 24 ≤ δ * ((n : ℝ) + 4) := by
    have := (div_le_iff₀ δ0).mp (show 24 / δ ≤ (n : ℝ) + 4 by linarith)
    linarith
  have n10 : (10 : ℝ) ≤ n := by
    have : 0 ≤ 24 / δ := by positivity
    linarith
  have n0 : (0 : ℝ) < n := by linarith
  obtain ⟨B, a, ho⟩ := exists_opt hn1
  have hc := ho.1.1
  have hsum := ho.1.2
  obtain ⟨Hx, hv, he⟩ := attained n
  have ex_le : ex₅ n ≤ ival B a := by
    have := ho.2.1 Hx (fun _ => 1) ⟨hv, by simp⟩
    rw [he]; simpa [ival] using this
  by_cases ht : (nsupp a).card ≤ 5
  · exact ex_le.trans (small_case hc hsum ht)
  exfalso
  push Not at ht
  set S := nsupp a
  set y : Fin n → ℝ := fun k => (a k : ℝ)
  set x : Fin n → ℝ := fun k => (1 / (n : ℝ)) * y k
  have hx : x ∈ Simplex (Fin n) := by
    refine ⟨fun k => mul_nonneg (by positivity) (Nat.cast_nonneg _), ?_⟩
    rw [← mul_sum]
    have : ∑ k, y k = n := by simp only [y]; exact_mod_cast hsum
    rw [this]; field_simp
  have suppx : supp x = S := by
    ext k
    simp only [supp, S, nsupp, mem_filter, mem_univ, true_and, x, y]
    constructor
    · intro h h0; apply h; rw [h0]; simp
    · intro h h0
      rcases mul_eq_zero.mp h0 with h1 | h1
      · have : (1 / (n : ℝ)) ≠ 0 := by positivity
        exact this h1
      · exact h (by exact_mod_cast h1)
  set lam := poly B x
  have hlam : lam = (ival B a : ℝ) / (n : ℝ) ^ 5 := by
    simp only [lam, x]
    rw [poly_smul hc.1, poly_cast]
    field_simp
  -- lower bound for λ
  have Pl := P_lower n
  have Pb : (P n : ℝ) ≤ ex₅ n := by exact_mod_cast balanced n
  have Eb : (ex₅ n : ℝ) ≤ ival B a := by exact_mod_cast ex_le
  have be := bern (r := n) (by linarith)
  have n4 : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
  have n5 : (0 : ℝ) < (n : ℝ) ^ 5 := by positivity
  have q0 : (1 - δ) * ((n : ℝ) + 4) ≤ (n : ℝ) - 20 := by linarith
  have q : (1 - δ) * ((n : ℝ) ^ 4 * ((n : ℝ) + 4)) ≤ ((n : ℝ) - 4) ^ 5 := by
    have := mul_le_mul_of_nonneg_left q0 n4.le
    nlinarith
  have raw : ((n : ℝ) - 4) ^ 5 ≤ 3125 * ((n : ℝ) ^ 5 * lam) := by
    have : (n : ℝ) ^ 5 * lam = ival B a := by rw [hlam]; field_simp
    rw [this]; linarith
  have lam_lb : (1 - δ) / 3125 ≤ lam := by
    have h1 : (1 - δ) * (n : ℝ) ^ 5 ≤ (1 - δ) * ((n : ℝ) ^ 4 * ((n : ℝ) + 4)) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      nlinarith
    have : (1 - δ) * (n : ℝ) ^ 5 ≤ 3125 * lam * (n : ℝ) ^ 5 := by linarith
    have := le_of_mul_le_mul_right this n5
    linarith
  -- derivative lower bound on the support
  have dlb : ∀ i ∈ S, (1 - δ) / 625 ≤ dpoly B x i := by
    intro i hi
    have od := opt_deriv ho hi
    have e1 : poly B y = (n : ℝ) ^ 5 * lam := by
      have := poly_smul hc.1 (1 / (n : ℝ)) y
      simp only [lam, x]; rw [this]; field_simp
    have e2 : dpoly B y i = (n : ℝ) ^ 4 * dpoly B x i := by
      have := dpoly_smul hc.1 (1 / (n : ℝ)) y i
      simp only [x]; rw [this]; field_simp
    rw [e1, e2] at od
    have np4 : (0 : ℝ) < (n : ℝ) ^ 4 * ((n : ℝ) + 4) := by positivity
    have h2 : (1 - δ) * ((n : ℝ) ^ 4 * ((n : ℝ) + 4))
        ≤ (625 * dpoly B x i) * ((n : ℝ) ^ 4 * ((n : ℝ) + 4)) := by nlinarith
    have := le_of_mul_le_mul_right h2 np4
    linarith
  -- transport to the support
  have cov : ∀ i ∈ supp x, ∀ j ∈ supp x, i ≠ j → ∃ G ∈ B, i ∈ G ∧ j ∈ G := by
    intro i hi j hj hij
    rw [suppx] at hi hj
    exact opt_cover ho hij hi hj
  set V := supp x
  set H' := restr B (supp x)
  set x' : V → ℝ := fun v => x v
  have hcV : Canc H' := canc_restr hc _
  have huV : U4 H' := u4_restr fun E hE F hF hES hFS h4 => four_unique hc cov hE hF hES hFS h4
  have hxV : x' ∈ Simplex V := simplex_restr hx
  have cardV : Fintype.card V = S.card := by rw [Fintype.card_coe, suppx]
  have dV : ∀ v : V, (1 - δ) / 625 ≤ dpoly H' x' v := by
    intro v
    rw [dpoly_restr]
    exact dlb v (suppx ▸ v.2)
  have pV : poly H' x' = lam := poly_restr B
  have t30 : Fintype.card V ≤ 30 := by
    have s1 := sum_dpoly_le hcV huV hxV.1
    have s2 := esym4_le hxV
    have s3 : ∑ v : V, (1 - δ) / 625 ≤ ∑ v : V, dpoly H' x' v := sum_le_sum fun v _ => dV v
    rw [sum_const, card_univ, nsmul_eq_mul] at s3
    have : (Fintype.card V : ℝ) * ((1 - δ) / 625) ≤ 1 / 24 := by linarith
    have : (Fintype.card V : ℝ) < 31 := by nlinarith
    exact_mod_cast (show (Fintype.card V : ℝ) ≤ 30 by
      have := this; exact_mod_cast (Nat.lt_succ_iff.mp (by exact_mod_cast this)))
  have g := hgap V H' hcV huV (by rw [cardV]; omega) t30 x' hxV (fun v => by
    have := dV v; linarith)
  rw [pV] at g
  linarith

end Final

end CancellativeFive
