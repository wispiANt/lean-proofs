module

public import DomaticStars.Structure
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-! # Degree levels, the weighted order (Lemma B), good neighbours (Lemma C) and first fit -/

namespace DomaticStars
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- For `0 < δ ≤ deg x`, the level `i` satisfies `2^i δ ≤ deg x < 2^(i+1) δ`. -/
def lev (δ : ℕ) (x : V) : ℕ := Nat.log 2 (G.degree x / δ)

/-- `D_i = 2^(i+1) δ`. -/
def lD (δ i : ℕ) : ℕ := 2 ^ (i + 1) * δ

/-- `s_i = 2^(i+1) · 4r · D_i`. -/
def lS (δ r i : ℕ) : ℕ := 2 ^ (i + 1) * (4 * r * lD δ i)

omit [DecidableEq V] in
lemma degree_lt_lD {δ : ℕ} (hδ : 0 < δ) (x : V) : G.degree x < lD δ (lev G δ x) := by
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (G.degree x / δ)
  exact (Nat.div_lt_iff_lt_mul hδ).1 this

omit [DecidableEq V] in
lemma le_degree_of_lev {δ : ℕ} (hδ : 0 < δ) (x : V) (hx : δ ≤ G.degree x) :
    2 ^ lev G δ x * δ ≤ G.degree x :=
  (Nat.le_div_iff_mul_le hδ).1
    (Nat.pow_log_le_self 2 (Nat.div_pos hx hδ).ne')

omit [DecidableEq V] in
lemma lev_lt (δ : ℕ) (x : V) : lev G δ x < Fintype.card V := by
  refine lt_of_le_of_lt (Nat.log_le_self _ _) ?_
  exact lt_of_le_of_lt (Nat.div_le_self _ _) (G.degree_lt_card_verts x)

lemma lD_pos {δ : ℕ} (hδ : 0 < δ) (i : ℕ) : 0 < lD δ i := by unfold lD; positivity

lemma lS_pos {δ r : ℕ} (hδ : 0 < δ) (hr : 0 < r) (i : ℕ) : 0 < lS δ r i := by
  have := lD_pos hδ i
  unfold lS; positivity

/-- The weight `φ(u)`: total weight of the closed neighbourhood, a vertex of level `i` weighing
`1 / s_i`. -/
noncomputable def phi (δ r : ℕ) (u : V) : ℝ :=
  ∑ x ∈ insert u (G.neighborFinset u), (1 : ℝ) / lS δ r (lev G δ x)

variable {G}

/-- **Lemma B.** Along an edge towards larger weight, few vertices of each level are private. -/
lemma lemmaB {δ r : ℕ} (hδ : 0 < δ) (hr : 0 < r) (hfree : InducedFree (doubleStar r) G)
    {u w : V} (huw : G.Adj u w) (hφ : phi G δ r u ≤ phi G δ r w) (i : ℕ) :
    ((G.neighborFinset u).filter fun x => lev G δ x = i ∧ ¬ G.Adj w x ∧ x ≠ w).card
      < lS δ r i := by
  by_contra hcon
  rw [not_lt] at hcon
  set A := (G.neighborFinset u).filter fun x => lev G δ x = i ∧ ¬ G.Adj w x ∧ x ≠ w with hAdef
  set Nu := insert u (G.neighborFinset u) with hNu
  set Nw := insert w (G.neighborFinset w) with hNw
  have hA : ∀ a ∈ A, G.Adj u a ∧ ¬ G.Adj w a ∧ a ≠ w ∧ G.degree a < lD δ i := by
    intro a ha
    obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 ha
    exact ⟨(G.mem_neighborFinset _ _).1 h1, h3, h4, h2 ▸ degree_lt_lD G hδ a⟩
  have hsub : A ⊆ Nu \ Nw := by
    intro a ha
    obtain ⟨h1, h2, h3, -⟩ := hA a ha
    simp [hNu, hNw, h1, h2, h3]
  -- the private part of `u` has weight at least one
  have h1 : (1 : ℝ) ≤ ∑ x ∈ Nu \ Nw, (1 : ℝ) / lS δ r (lev G δ x) := by
    have hs : (0 : ℝ) < lS δ r i := by exact_mod_cast lS_pos hδ hr i
    calc (1 : ℝ) ≤ A.card * (1 / (lS δ r i : ℝ)) := by
          rw [mul_one_div, le_div_iff₀ hs, one_mul]; exact_mod_cast hcon
      _ = ∑ x ∈ A, (1 : ℝ) / lS δ r (lev G δ x) := by
          rw [← nsmul_eq_mul, ← sum_const]
          exact sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2.1]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  -- the private part of `w` has weight below one
  have hB : ∀ j, ((Nw \ Nu).filter fun x => lev G δ x = j).card < 4 * r * lD δ j := by
    intro j
    refine (lemmaA (d := lD δ i) (e := lD δ j) hr (lD_pos hδ i) (lD_pos hδ j) hfree huw hA
      (B := (Nw \ Nu).filter fun x => lev G δ x = j) ?_).resolve_left ?_
    · intro b hb
      obtain ⟨h1, h2⟩ := mem_filter.1 hb
      simp only [hNu, hNw, mem_sdiff, mem_insert, SimpleGraph.mem_neighborFinset, not_or] at h1
      refine ⟨h1.1.resolve_left ?_, h1.2.2, h1.2.1, h2 ▸ degree_lt_lD G hδ b⟩
      rintro rfl; exact h1.2.2 huw
    · rw [not_lt]
      refine le_trans ?_ hcon
      unfold lS
      exact Nat.le_mul_of_pos_left _ (by positivity)
  have h2 : ∑ x ∈ Nw \ Nu, (1 : ℝ) / lS δ r (lev G δ x) < 1 := by
    rw [← sum_fiberwise_of_maps_to (s := Nw \ Nu) (t := range (Fintype.card V)) (g := lev G δ)
      (fun x _ => mem_range.2 (lev_lt G δ x))]
    calc _ ≤ ∑ j ∈ range (Fintype.card V), (1 / 2 : ℝ) ^ (j + 1) := by
          refine sum_le_sum fun j _ => ?_
          rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]
          have hD : (0 : ℝ) < 4 * r * lD δ j := by
            have := lD_pos hδ j
            positivity
          have hb : (((Nw \ Nu).filter fun x => lev G δ x = j).card : ℝ) ≤ 4 * r * lD δ j := by
            exact_mod_cast (hB j).le
          unfold lS
          push_cast
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          calc _ ≤ _ := hb
            _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num
      _ < 1 := by
          have : ∀ n, ∑ j ∈ range n, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2) ^ n := by
            intro n
            induction n with
            | zero => simp
            | succ n ih => rw [sum_range_succ, ih]; ring
          rw [this]
          have : (0 : ℝ) < (1 / 2) ^ Fintype.card V := by positivity
          linarith
  have h3 := sum_sdiff_sub_sum_sdiff (s₁ := Nw) (s₂ := Nu) (f := fun x => (1 : ℝ) / lS δ r (lev G δ x))
  unfold phi at hφ
  linarith

variable (G) in
/-- `u` is good for `v`: `N_i(u) ∩ N(v)` has at most `4 D_i` vertices for every level `i`. -/
def Good (δ : ℕ) (u v : V) : Prop :=
  ∀ i, ((G.neighborFinset u).filter fun x => G.Adj v x ∧ lev G δ x = i).card ≤ 4 * lD δ i

/-- **Lemma C.** At most a quarter of the neighbours of `v` are not good for `v`. -/
lemma lemmaC {δ : ℕ} (hδ : 0 < δ) (v : V) [DecidablePred fun u => Good G δ u v] :
    4 * ((G.neighborFinset v).filter fun u => ¬ Good G δ u v).card ≤ G.degree v := by
  classical
  let L : ℕ → Finset V := fun i => (G.neighborFinset v).filter fun x => lev G δ x = i
  let Z : ℕ → Finset V := fun i => (G.neighborFinset v).filter fun u =>
    4 * lD δ i ≤ 1 * ((L i).filter fun x => G.Adj u x).card
  have hZ : ∀ i, 4 * (Z i).card ≤ (L i).card := by
    intro i
    have h := card_many_mul_le (G := G) (L i) (G.neighborFinset v) (lD δ i) 1 (4 * lD δ i)
      (fun x hx => ((mem_filter.1 hx).2 ▸ degree_lt_lD G hδ x).le)
    refine Nat.le_of_mul_le_mul_right (c := lD δ i) ?_ (lD_pos hδ i)
    calc _ = (Z i).card * (4 * lD δ i) := by ring
      _ ≤ _ := h
      _ = _ := one_mul _
  have hsub : ((G.neighborFinset v).filter fun u => ¬ Good G δ u v) ⊆
      (range (Fintype.card V)).biUnion Z := by
    intro u hu
    obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
    unfold Good at hu2
    push Not at hu2
    obtain ⟨i, hi⟩ := hu2
    have hne : ((G.neighborFinset u).filter fun x => G.Adj v x ∧ lev G δ x = i).Nonempty :=
      card_pos.1 (by omega)
    obtain ⟨x, hx⟩ := hne
    refine mem_biUnion.2 ⟨i, mem_range.2 ((mem_filter.1 hx).2.2 ▸ lev_lt G δ x),
      mem_filter.2 ⟨hu1, ?_⟩⟩
    rw [one_mul]
    refine hi.le.trans (card_le_card fun y hy => ?_)
    obtain ⟨a, b, c⟩ := mem_filter.1 hy
    exact mem_filter.2 ⟨mem_filter.2 ⟨(G.mem_neighborFinset _ _).2 b, c⟩,
      (G.mem_neighborFinset _ _).1 a⟩
  calc _ ≤ 4 * ∑ i ∈ range (Fintype.card V), (Z i).card :=
        Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ i ∈ range (Fintype.card V), 4 * (Z i).card := mul_sum _ _ _
    _ ≤ ∑ i ∈ range (Fintype.card V), (L i).card := sum_le_sum fun i _ => hZ i
    _ = G.degree v := by
        rw [← G.card_neighborFinset_eq_degree]
        exact (card_eq_sum_card_fiberwise fun x _ => mem_range.2 (lev_lt G δ x)).symm

omit [Fintype V] [DecidableEq V] in
/-- Abstract first fit along a rank `ρ`: `f` sees only the colours of vertices of smaller rank. -/
lemma exists_firstFit {C : Type*} (ρ : V → ℕ) (B : (V → Option C) → V → C → Prop) :
    ∃ f : V → Option C, ∀ u,
      (∀ c, f u = some c → ¬ B (fun p => if ρ p < ρ u then f p else none) u c) ∧
      (f u = none → ∀ c, B (fun p => if ρ p < ρ u then f p else none) u c) := by
  classical
  let F : ∀ u, (∀ p, ρ p < ρ u → Option C) → Option C := fun u prev =>
    if h : ∃ c, ¬ B (fun p => if hp : ρ p < ρ u then prev p hp else none) u c
      then some h.choose else none
  let wf : WellFounded fun p u : V => ρ p < ρ u := (measure ρ).wf
  refine ⟨wf.fix F, fun u => ?_⟩
  have h := wf.fix_eq F u
  set f := wf.fix F
  have hsimp : (fun p => if hp : ρ p < ρ u then f p else none)
      = fun p => if ρ p < ρ u then f p else none := by
    ext p; by_cases hp : ρ p < ρ u <;> simp [hp]
  simp only [F] at h
  rw [h]
  by_cases hc : ∃ c, ¬ B (fun p => if ρ p < ρ u then f p else none) u c
  · have hc' := hc
    rw [← hsimp] at hc'
    rw [dite_eq_left hc']
    refine ⟨fun c hcc => ?_, fun hcc => by simp at hcc⟩
    have := hc'.choose_spec
    rw [Option.some_inj.1 hcc] at this
    rwa [hsimp] at this
  · have hc' := hc
    rw [← hsimp] at hc'
    rw [dite_eq_right hc']
    refine ⟨fun c hcc => by simp at hcc, fun _ c => ?_⟩
    by_contra hb
    exact hc ⟨c, hb⟩

omit [DecidableEq V] in
/-- Some injective rank lists the vertices in order of decreasing `φ`. -/
lemma exists_rank (φ : V → ℝ) :
    ∃ ρ : V → ℕ, Function.Injective ρ ∧ ∀ p u, ρ p < ρ u → φ u ≤ φ p := by
  let e := Fintype.equivFin V
  let g : Fin (Fintype.card V) → ℝ := fun i => - φ (e.symm i)
  have hm := Tuple.monotone_sort g
  refine ⟨fun v => ((Tuple.sort g).symm (e v) : ℕ), fun a b h => ?_, fun p u h => ?_⟩
  · exact e.injective ((Tuple.sort g).symm.injective (Fin.ext h))
  · have := hm (Fin.le_def.2 h.le)
    simp only [Function.comp, g, Equiv.apply_symm_apply, Equiv.symm_apply_apply] at this
    linarith

/-- **First fit.** A partial `k`-colouring in which every vertex keeps half of its neighbours free,
and in which, for every free `u`, colour `c` and level `i`, at most `s_i` neighbours of `u` of level
`i` see no vertex of colour `c`. -/
theorem exists_partial_colouring {δ r k : ℕ} (hδ : 0 < δ) (hr : 0 < r)
    (hfree : InducedFree (doubleStar r) G) (hdeg : ∀ v, δ ≤ G.degree v) (hk : 4 * (k * r) ≤ δ) :
    ∃ f : V → Option (Fin k),
      (∀ v, G.degree v ≤ 2 * ((G.neighborFinset v).filter fun u => f u = none).card) ∧
      ∀ u, f u = none → ∀ c i, ((G.neighborFinset u).filter fun x =>
        lev G δ x = i ∧ ∀ p, G.Adj x p → f p ≠ some c).card ≤ lS δ r i := by
  classical
  obtain ⟨ρ, hρi, hρ⟩ := exists_rank (phi G δ r)
  obtain ⟨f, hf⟩ := exists_firstFit (C := Fin k) ρ fun g u c =>
    (∃ p, G.Adj u p ∧ g p = some c) ∨
      ∃ v, G.Adj u v ∧ Good G δ u v ∧ r ≤ ((G.neighborFinset v).filter fun p => g p = some c).card
  have htr : ∀ u p c, (if ρ p < ρ u then f p else none) = some c ↔ ρ p < ρ u ∧ f p = some c := by
    intro u p c; by_cases h : ρ p < ρ u <;> simp [h]
  simp only [htr] at hf
  have hlt : ∀ {p u : V}, p ≠ u → ¬ ρ p < ρ u → ρ u < ρ p := fun h1 h2 =>
    lt_of_le_of_ne (not_lt.1 h2) fun h => h1 (hρi h).symm
  -- (i) colour classes are independent
  have hind : ∀ p q c, f p = some c → f q = some c → ¬ G.Adj p q := by
    intro p q c hp hq hpq
    by_cases h : ρ p < ρ q
    · exact (hf q).1 c hq (Or.inl ⟨p, hpq.symm, h, hp⟩)
    · exact (hf p).1 c hp (Or.inl ⟨q, hpq, hlt hpq.ne h, hq⟩)
  -- (ii) few good neighbours are coloured
  have hgood : ∀ v c, ((G.neighborFinset v).filter fun u => Good G δ u v ∧ f u = some c).card ≤ r := by
    intro v c
    by_contra hcon
    rw [not_le] at hcon
    set Z := (G.neighborFinset v).filter fun u => Good G δ u v ∧ f u = some c with hZ
    obtain ⟨u, huZ, hu⟩ := exists_max_image Z ρ (card_pos.1 (by omega))
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 huZ
    refine (hf u).1 c h3 (Or.inr ⟨v, ((G.mem_neighborFinset _ _).1 h1).symm, h2, ?_⟩)
    have h4 : r ≤ (Z.erase u).card := by rw [card_erase_of_mem huZ]; omega
    refine h4.trans (card_le_card fun p hp => ?_)
    obtain ⟨hp1, hp2⟩ := mem_erase.1 hp
    obtain ⟨a, b, c'⟩ := mem_filter.1 hp2
    exact mem_filter.2 ⟨a, lt_of_le_of_ne (hu p hp2) fun h => hp1 (hρi h), c'⟩
  refine ⟨f, fun v => ?_, fun u hu c i => ?_⟩
  · have hC := lemmaC (G := G) hδ v
    set N := G.neighborFinset v with hN
    set F := N.filter fun u => f u = none
    set W := N.filter fun u => ¬ Good G δ u v
    have hcov : N ⊆ F ∪ W ∪ univ.biUnion fun c : Fin k =>
        N.filter fun u => Good G δ u v ∧ f u = some c := by
      intro u hu
      simp only [mem_union, mem_biUnion, mem_univ, true_and, F, W, mem_filter, hu]
      rcases h : f u with _ | c
      · exact Or.inl (Or.inl rfl)
      · by_cases hg : Good G δ u v
        · exact Or.inr ⟨c, hg, rfl⟩
        · exact Or.inl (Or.inr hg)
    have h1 := (card_le_card hcov).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) card_biUnion_le))
    have h2 : ∑ c : Fin k, (N.filter fun u => Good G δ u v ∧ f u = some c).card ≤ k * r := by
      calc _ ≤ ∑ _c : Fin k, r := sum_le_sum fun c _ => hgood v c
        _ = _ := by simp
    have h3 : N.card = G.degree v := G.card_neighborFinset_eq_degree v
    have h4 := hdeg v
    omega
  · have hs : (r + 4) * lD δ i + 1 ≤ lS δ r i + 1 := by
      refine Nat.succ_le_succ ?_
      unfold lS
      have h2 : 2 ≤ 2 ^ (i + 1) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc (r + 4) * lD δ i ≤ (2 * (4 * r)) * lD δ i := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * (4 * r * lD δ i) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ h2
    set X := (G.neighborFinset u).filter fun x =>
      lev G δ x = i ∧ ∀ p, G.Adj x p → f p ≠ some c with hX
    by_cases h1 : ∃ p, G.Adj u p ∧ ρ p < ρ u ∧ f p = some c
    · obtain ⟨p, hup, hpu, hpc⟩ := h1
      have hB := lemmaB hδ hr hfree hup (hρ p u hpu) i
      set A := (G.neighborFinset u).filter fun x => lev G δ x = i ∧ ¬ G.Adj p x ∧ x ≠ p
      have : X ⊆ insert p A := by
        intro x hx
        obtain ⟨a, b, d⟩ := mem_filter.1 hx
        by_cases hxp : x = p
        · exact mem_insert.2 (Or.inl hxp)
        · exact mem_insert.2 (Or.inr (mem_filter.2 ⟨a, b, fun h => d p h.symm hpc, hxp⟩))
      have := (card_le_card this).trans (card_insert_le _ _)
      omega
    · obtain ⟨v, huv, hg, hB⟩ := ((hf u).2 hu c).resolve_left h1
      obtain ⟨B, hBs, hBc⟩ := exists_subset_card_eq hB
      have hB' : ∀ b ∈ B, G.Adj v b ∧ ρ b < ρ u ∧ f b = some c := fun b hb => by
        obtain ⟨a, d⟩ := mem_filter.1 (hBs hb)
        exact ⟨(G.mem_neighborFinset _ _).1 a, d⟩
      have := lemmaD (G := G) (d := lD δ i) hr (lD_pos hδ i) hfree huv (B := B) (X := X) hBc
        (fun b hb => (hB' b hb).1) (fun b hb h => h1 ⟨b, h, (hB' b hb).2⟩)
        (fun h => lt_irrefl _ (hB' u h).2.1)
        (fun x hx y hy => hind x y c (hB' x hx).2.2 (hB' y hy).2.2)
        (fun x hx => by
          obtain ⟨a, b, d⟩ := mem_filter.1 hx
          exact ⟨(G.mem_neighborFinset _ _).1 a, b ▸ degree_lt_lD G hδ x,
            fun y hy h => d y h (hB' y hy).2.2⟩)
        ((card_le_card fun x hx => by
          obtain ⟨a, b⟩ := mem_filter.1 hx
          obtain ⟨a1, a2, -⟩ := mem_filter.1 a
          exact mem_filter.2 ⟨a1, b, a2⟩).trans (hg i))
      omega

end DomaticStars
