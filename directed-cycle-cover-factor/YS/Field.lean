module

public import YS.Mixing
public import YS.Host
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.List.OfFn

@[expose] public section

/-! # Hosts exist

The host is the Cayley digraph of `F^r` with generators `c (a, a², …, a^r)`, where `c` has
`ℓ(c) = 1` and `a` runs over disjoint sets of nonzero parameters for the different types. The
Vandermonde argument and the count of `B` follow the module `YC4.Field` of the `k = 4`
development. -/

namespace YusterSharp

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Fintype F] [Algebra (ZMod p) F] {r : ℕ}

/-- `|F| = p |B|` (a fibre of the surjective linear map `ℓ`). -/
lemma card_Bset (ell : F →ₗ[ZMod p] ZMod p) (h1 : ell 1 = 1) :
    Fintype.card F = p * #(Bset ell) := by
  let e : F ≃ ZMod p × ↥(Bset ell) :=
    { toFun := fun x => (ell x, ⟨x - (ell x - 1) • (1 : F), by simp [Bset, h1, smul_eq_mul]⟩)
      invFun := fun y => (y.2 : F) + (y.1 - 1) • (1 : F)
      left_inv := fun x => sub_add_cancel _ _
      right_inv := by
        intro ⟨a, y⟩
        have hy : ell (y : F) = 1 := (mem_filter.mp y.property).2
        have h : ell ((y : F) + (a - 1) • (1 : F)) = a := by
          simp [hy, h1, smul_eq_mul, sub_eq_add_neg, add_left_comm]
        refine Prod.ext h (Subtype.ext ?_)
        change (y : F) + (a - 1) • (1 : F) -
          (ell ((y : F) + (a - 1) • (1 : F)) - 1) • (1 : F) = (y : F)
        rw [h, add_sub_cancel_right] }
  have hc := Fintype.card_congr e
  rwa [Fintype.card_prod, ZMod.card, Fintype.card_coe] at hc

/-- At most `r` columns with distinct nonzero parameters are independent. -/
lemma indep (A : Finset F) (c : F → F) (hA : #A ≤ r) (h0 : ∀ a ∈ A, a ≠ 0)
    (h : ∑ a ∈ A, gen (r := r) a (c a) = 0) : ∀ a ∈ A, c a = 0 := by
  intro a ha
  let e : Fin #A ≃ ↥A := A.equivFin.symm
  let f : Fin #A → F := fun j => (e j).val
  let v : Fin #A → F := fun j => c (e j).val * f j
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hv : v = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf (by
    intro k
    have hk := congrFun h (Fin.castLE hA k)
    simp only [Finset.sum_apply, Pi.zero_apply, gen, Fin.val_castLE] at hk
    rw [← Finset.sum_coe_sort A, ← e.sum_comp] at hk
    simpa only [v, f, pow_succ', mul_assoc] using hk)
  have hz := congrFun hv (e.symm ⟨a, ha⟩)
  have hz' : c a * a = 0 := by simpa [v, f] using hz
  exact (mul_eq_zero.mp hz').resolve_right (h0 a ha)

/-- Total coefficient of the parameter `a` in a multiset of labels. -/
noncomputable def coeff (L : Multiset (F × F)) (a : F) : F :=
  (L.map fun z => if z.1 = a then z.2 else 0).sum

lemma sum_gen_eq (I : Finset F) (L : Multiset (F × F)) (hI : ∀ z ∈ L, z.1 ∈ I) :
    (L.map fun z => gen (r := r) z.1 z.2).sum = ∑ a ∈ I, gen a (coeff L a) := by
  induction L using Multiset.induction with
  | empty => funext k; simp [coeff, gen]
  | cons z L ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih fun z hz => hI z (Multiset.mem_cons_of_mem hz)]
    funext k
    simp only [Pi.add_apply, Finset.sum_apply, gen, coeff, Multiset.map_cons, Multiset.sum_cons,
      add_mul, sum_add_distrib, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, ite_eq_left_iff.2 fun h => absurd (hI z (Multiset.mem_cons_self z L)) h]

lemma ell_coeff (ell : F →ₗ[ZMod p] ZMod p) (L : Multiset (F × F)) (hL : ∀ z ∈ L, ell z.2 = 1)
    (a : F) : ell (coeff L a) = ((L.map Prod.fst).count a : ℕ) := by
  induction L using Multiset.induction with
  | empty => simp [coeff]
  | cons z L ih =>
    have h1 := ih fun z hz => hL z (Multiset.mem_cons_of_mem hz)
    have h2 := hL z (Multiset.mem_cons_self z L)
    simp only [coeff] at h1
    simp only [coeff, Multiset.map_cons, Multiset.sum_cons, map_add, h1, Multiset.count_cons]
    by_cases h : z.1 = a
    · simp [h, h2, add_comm]
    · simp [h, Ne.symm h]

/-- Short relations between generators balance every parameter. -/
lemma param_balanced (hp : r < p) (ell : F →ₗ[ZMod p] ZMod p) (L L' : Multiset (F × F))
    (hL : ∀ z ∈ L, z.1 ≠ 0 ∧ ell z.2 = 1) (hL' : ∀ z ∈ L', z.1 ≠ 0 ∧ ell z.2 = 1)
    (hc : Multiset.card L + Multiset.card L' ≤ r)
    (hs : (L.map fun z => gen (r := r) z.1 z.2).sum = (L'.map fun z => gen z.1 z.2).sum) :
    L.map Prod.fst = L'.map Prod.fst := by
  set I : Finset F := ((L + L').map Prod.fst).toFinset with hI
  have hIL : ∀ z ∈ L, z.1 ∈ I := fun z hz => Multiset.mem_toFinset.2
    (Multiset.mem_map_of_mem _ (Multiset.mem_add.2 (Or.inl hz)))
  have hIL' : ∀ z ∈ L', z.1 ∈ I := fun z hz => Multiset.mem_toFinset.2
    (Multiset.mem_map_of_mem _ (Multiset.mem_add.2 (Or.inr hz)))
  have hIc : #I ≤ r := (Multiset.toFinset_card_le _).trans (by simpa using hc)
  have hI0 : ∀ a ∈ I, a ≠ 0 := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 ha)
    rcases Multiset.mem_add.1 hz with hz | hz
    exacts [(hL z hz).1, (hL' z hz).1]
  rw [sum_gen_eq I L hIL, sum_gen_eq I L' hIL'] at hs
  have h0 := indep I (fun a => coeff L a - coeff L' a) hIc hI0 (by
    rw [← sub_eq_zero, ← sum_sub_distrib] at hs
    rw [← hs]
    exact sum_congr rfl fun a _ => by funext k; simp [gen, sub_mul])
  ext a
  by_cases ha : a ∈ I
  · have h1 := congrArg ell (sub_eq_zero.1 (h0 a ha))
    rw [ell_coeff ell L (fun z hz => (hL z hz).2), ell_coeff ell L' (fun z hz => (hL' z hz).2),
      ZMod.natCast_eq_natCast_iff'] at h1
    have h2 := (Multiset.count_le_card a (L.map Prod.fst)).trans_eq (Multiset.card_map _ _)
    have h3 := (Multiset.count_le_card a (L'.map Prod.fst)).trans_eq (Multiset.card_map _ _)
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  · have h2 : a ∉ L.map Prod.fst := fun h => by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 h
      exact ha (hIL z hz)
    have h3 : a ∉ L'.map Prod.fst := fun h => by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 h
      exact ha (hIL' z hz)
    rw [Multiset.count_eq_zero_of_notMem h2, Multiset.count_eq_zero_of_notMem h3]

/-- Generators with parameters in `A`. -/
noncomputable def gens (r : ℕ) (ell : F →ₗ[ZMod p] ZMod p) (A : Finset F) : Finset (Fin r → F) :=
  (A ×ˢ Bset ell).image fun z => gen z.1 z.2

lemma card_gens (hr : 2 ≤ r) (ell : F →ₗ[ZMod p] ZMod p) (A : Finset F) (h0 : ∀ a ∈ A, a ≠ 0) :
    #(gens r ell A) = #A * #(Bset ell) := by
  rw [gens, card_image_of_injOn, card_product]
  rintro ⟨a, c⟩ hz ⟨a', c'⟩ hz' h
  obtain ⟨ha, hc⟩ := mem_product.1 hz
  have ha := h0 a ha
  have hc : c ≠ 0 := fun h => by
    have := (mem_filter.1 hc).2
    simp only at this
    rw [h, map_zero] at this; exact zero_ne_one this
  have h1 := congrFun h ⟨0, by omega⟩
  have h2 := congrFun h ⟨1, by omega⟩
  simp only [gen, zero_add, pow_one] at h1 h2
  have h3 : c * a * (a - a') = 0 := by linear_combination h2 - a' * h1
  have h4 : a = a' := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (mul_ne_zero hc ha))
  subst h4
  rw [mul_right_cancel₀ ha h1]

/-- Lifting typed generators to labels. -/
lemma lift {n : ℕ} (ell : F →ₗ[ZMod p] ZMod p) (A : Fin (n + 1) → Finset F) (ty : F → Fin (n + 1))
    (hty : ∀ t, ∀ a ∈ A t, ty a = t) (L : Multiset (Fin (n + 1) × (Fin r → F)))
    (hL : ∀ z ∈ L, z.2 ∈ gens r ell (A z.1)) :
    ∃ M : Multiset (F × F), (∀ z ∈ M, (∃ t, z.1 ∈ A t) ∧ z.2 ∈ Bset ell) ∧
      Multiset.card M = Multiset.card L ∧ M.map (fun z => gen z.1 z.2) = L.map Prod.snd ∧
      M.map (fun z => ty z.1) = L.map Prod.fst := by
  induction L using Multiset.induction with
  | empty => exact ⟨0, by simp⟩
  | cons z L ih =>
    obtain ⟨M, h1, h2, h3, h4⟩ := ih fun z hz => hL z (Multiset.mem_cons_of_mem hz)
    obtain ⟨⟨a, c⟩, hac, h5⟩ := mem_image.1 (hL z (Multiset.mem_cons_self z L))
    obtain ⟨ha, hc⟩ := mem_product.1 hac
    refine ⟨(a, c) ::ₘ M, ?_, by simp [h2], ?_, ?_⟩
    · intro y hy
      rcases Multiset.mem_cons.1 hy with rfl | hy
      exacts [⟨⟨_, ha⟩, hc⟩, h1 y hy]
    · rw [Multiset.map_cons, Multiset.map_cons, h3, h5]
    · rw [Multiset.map_cons, Multiset.map_cons, h4, hty _ _ ha]

lemma card_lists {α : Type*} (n : ℕ) (E : Finset α) (T : Finset (List α))
    (hT : ∀ l ∈ T, l.length = n ∧ ∀ g ∈ l, g ∈ E) : #T ≤ #E ^ n := by
  have h1 : T ⊆ (Fintype.piFinset fun _ : Fin n => E).image List.ofFn := by
    intro l hl
    obtain ⟨h, h2⟩ := hT l hl
    subst h
    exact mem_image.2 ⟨fun i => l[i], Fintype.mem_piFinset.2 fun i => h2 _ (List.getElem_mem _),
      List.ofFn_getElem⟩
  refine (card_le_card h1).trans (card_image_le.trans ?_)
  rw [Fintype.card_piFinset_const]

/-- The Cayley digraph is a host. -/
theorem host_of_field {n m : ℕ} (hm : 3 ≤ m) (w : Fin (n + 1) → ℕ) {ε : ℝ} (hp : (m + 1) * m < p)
    (ell : F →ₗ[ZMod p] ZMod p) (h1 : ell 1 = 1) (N : ℕ) (hN : 0 < N) (A : Fin (n + 1) → Finset F)
    (hAc : ∀ t, #(A t) = w t * N) (hA0 : ∀ t, ∀ a ∈ A t, a ≠ 0) (ty : F → Fin (n + 1))
    (hty : ∀ t, ∀ a ∈ A t, ty a = t)
    (hmix : (p * ((m + 1) * m) : ℝ) ≤ 4 * (ε * N))
    (hmul : (m : ℝ) ^ m * #(Bset ell) ≤ ε * N ^ (m - 1)) : Nonempty (Host m w ε) := by
  have hbpos : 0 < #(Bset ell) := card_pos.2 ⟨1, mem_filter.2 ⟨mem_univ _, h1⟩⟩
  have hBl : ∀ c ∈ Bset ell, ell c = 1 := fun c hc => (mem_filter.1 hc).2
  refine ⟨{
    X := Fin ((m + 1) * m) → F
    Gen := fun t => gens _ ell (A t)
    d := N * #(Bset ell)
    d_pos := Nat.mul_pos hN hbpos
    card_gen := fun t => by rw [card_gens (by nlinarith) ell _ (hA0 t), hAc, mul_assoc]
    balanced := ?_
    mixing := ?_
    mult := ?_ }⟩
  · intro L L' hL hL' hc hs
    obtain ⟨M, a1, a2, a3, a4⟩ := lift ell A ty hty L hL
    obtain ⟨M', b1, b2, b3, b4⟩ := lift ell A ty hty L' hL'
    have h2 := param_balanced hp ell M M'
      (fun z hz => ⟨hA0 _ _ (a1 z hz).1.choose_spec, hBl _ (a1 z hz).2⟩)
      (fun z hz => ⟨hA0 _ _ (b1 z hz).1.choose_spec, hBl _ (b1 z hz).2⟩)
      (by rw [a2, b2]; exact hc) (by rw [a3, b3]; exact hs)
    rw [← a4, ← b4]
    have := congrArg (Multiset.map ty) h2
    simpa only [Multiset.map_map, Function.comp_def] using this
  · intro t P Q
    have h2 : #((P ×ˢ gens _ ell (A t)).filter fun z => z.1 + z.2 ∈ Q) ≤ cut ell (A t) P Q := by
      have h3 : (P ×ˢ gens _ ell (A t)).filter (fun z => z.1 + z.2 ∈ Q) ⊆
          ((P ×ˢ (A t ×ˢ Bset ell)).filter fun z => z.1 + gen z.2.1 z.2.2 ∈ Q).image
            fun z => (z.1, gen z.2.1 z.2.2) := by
        rintro ⟨x, g⟩ hz
        obtain ⟨hz, hQ⟩ := mem_filter.1 hz
        obtain ⟨hx, hg⟩ := mem_product.1 hz
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hg
        exact mem_image.2 ⟨(x, y), mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, hQ⟩, rfl⟩
      exact (card_le_card h3).trans card_image_le
    have h2' : (#((P ×ˢ gens _ ell (A t)).filter fun z => z.1 + z.2 ∈ Q) : ℝ) ≤
        cut ell (A t) P Q := by exact_mod_cast h2
    refine le_trans (le_of_eq (by congr!)) (h2'.trans ((mixing ell h1 (A t) P Q).trans ?_))
    rw [hAc]
    have h4 : (0 : ℝ) ≤ Fintype.card (Fin ((m + 1) * m) → F) * #(Bset ell) := by positivity
    have h5 := mul_le_mul_of_nonneg_left hmix h4
    push_cast at h5 ⊢
    have e1 : (w t * N * #(Bset ell) * #P * #Q : ℝ) = w t * (N * #(Bset ell)) * #P * #Q := by ring
    rw [e1]
    linarith
  · intro x T hT
    have h2 : ∀ l : List (Fin ((m + 1) * m) → F), (∀ g ∈ l, ∃ t, g ∈ gens _ ell (A t)) →
        ∃ M : Multiset (F × F), (∀ z ∈ M, (∃ t, z.1 ∈ A t) ∧ z.2 ∈ Bset ell) ∧
          Multiset.card M = l.length ∧
            M.map (fun z => gen (r := (m + 1) * m) z.1 z.2) = l := by
      intro l hl
      choose! f hf using hl
      obtain ⟨M, a1, a2, a3, _⟩ := lift ell A ty hty ((l : Multiset _).map fun g => (f g, g))
        (by
          intro z hz
          obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 hz
          exact hf g hg)
      refine ⟨M, a1, by simpa using a2, ?_⟩
      rw [a3, Multiset.map_map]
      simp
    have hle : #T ≤ (m * #(Bset ell)) ^ m := by
      rcases T.eq_empty_or_nonempty with rfl | ⟨l₀, h₀⟩
      · simp
      obtain ⟨M₀, a1, a2, a3⟩ := h2 l₀ (hT l₀ h₀).2.1
      let I : Finset F := (M₀.map Prod.fst).toFinset
      have hI : #I ≤ m := (Multiset.toFinset_card_le _).trans
        (by rw [Multiset.card_map, a2, (hT l₀ h₀).1])
      refine (card_lists m (gens _ ell I) T fun l hl => ⟨(hT l hl).1, fun g hg => ?_⟩).trans ?_
      · obtain ⟨M, b1, b2, b3⟩ := h2 l (hT l hl).2.1
        have h3 := param_balanced hp ell M M₀
          (fun z hz => ⟨hA0 _ _ (b1 z hz).1.choose_spec, hBl _ (b1 z hz).2⟩)
          (fun z hz => ⟨hA0 _ _ (a1 z hz).1.choose_spec, hBl _ (a1 z hz).2⟩)
          (by rw [a2, b2, (hT l hl).1, (hT l₀ h₀).1]; nlinarith)
          (by rw [a3, b3, Multiset.sum_coe, Multiset.sum_coe, (hT l hl).2.2, (hT l₀ h₀).2.2])
        have hg' : g ∈ M.map fun z => gen z.1 z.2 := by rw [b3]; exact hg
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hg'
        refine mem_image.2 ⟨z, mem_product.2 ⟨Multiset.mem_toFinset.2 ?_, (b1 z hz).2⟩, rfl⟩
        rw [← h3]
        exact Multiset.mem_map_of_mem _ hz
      · refine Nat.pow_le_pow_left (card_image_le.trans ?_) m
        rw [card_product]
        exact Nat.mul_le_mul_right _ hI
    have h3 : (#T : ℝ) ≤ (m * #(Bset ell)) ^ m := by exact_mod_cast hle
    refine h3.trans ?_
    have hb0 : (0 : ℝ) ≤ (#(Bset ell) : ℝ) ^ (m - 1) := by positivity
    calc ((m : ℝ) * #(Bset ell)) ^ m = (m ^ m * #(Bset ell)) * (#(Bset ell) : ℝ) ^ (m - 1) := by
          rw [mul_pow, mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
      _ ≤ (ε * N ^ (m - 1)) * (#(Bset ell) : ℝ) ^ (m - 1) := mul_le_mul_of_nonneg_right hmul hb0
      _ = _ := by push_cast; rw [mul_pow]; ring

/-- Hosts exist for all weights and errors. -/
theorem host_exists {n m : ℕ} (hm : 3 ≤ m) (w : Fin (n + 1) → ℕ) (hw : 0 < w 0) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (Host m w ε) := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes ((m + 1) * m + 1)
  have : Fact p.Prime := ⟨hprime⟩
  set W := ∑ t, w t with hW
  have hW0 : 0 < W := lt_of_lt_of_le hw (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ 0))
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge
    (max (p * ((m + 1) * m) / ε) ((m : ℝ) ^ m * (2 * W) / ε))
  -- the field
  obtain ⟨e, he⟩ : ∃ e, W * (N₀ + 1) + 1 ≤ p ^ e := ⟨_, (Nat.lt_pow_self hprime.one_lt).le⟩
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [pow_zero] at he
    have := Nat.mul_pos hW0 (show 0 < N₀ + 1 by omega)
    omega
  let _ : Fintype (GaloisField p e) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p e) = p ^ e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he0]
  obtain ⟨ell, h1⟩ := Module.Projective.exists_dual_eq_one (ZMod p)
    (one_ne_zero : (1 : GaloisField p e) ≠ 0)
  obtain ⟨N, hNdef⟩ : ∃ N, N = (p ^ e - 1) / W := ⟨_, rfl⟩
  have hNN : N₀ + 1 ≤ N := by
    rw [hNdef, Nat.le_div_iff_mul_le hW0, mul_comm]; omega
  have hN1 : W * N ≤ p ^ e - 1 := by rw [hNdef]; exact Nat.mul_div_le _ _
  have hN2 : p ^ e ≤ 2 * W * N := by
    have h2 := Nat.lt_mul_div_succ (p ^ e - 1) hW0
    rw [← hNdef] at h2
    have h3 : W * 1 ≤ W * N := Nat.mul_le_mul_left _ (by omega)
    have h4 : 2 * W * N = W * N + W * N := by ring
    rw [mul_add] at h2
    omega
  -- the parameters
  have hcle : Fintype.card (Σ t, Fin (w t * N)) ≤ Fintype.card {x : GaloisField p e // x ≠ 0} := by
    rw [Fintype.card_sigma, Fintype.card_subtype_compl (· = (0 : GaloisField p e)),
      Fintype.card_subtype_eq, hcard]
    simp only [Fintype.card_fin]
    rwa [← sum_mul]
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcle
  let g : (Σ t, Fin (w t * N)) → GaloisField p e := fun z => (f z).val
  have hg : Function.Injective g := Subtype.val_injective.comp f.injective
  let A : Fin (n + 1) → Finset (GaloisField p e) := fun t => univ.image fun i : Fin (w t * N) => g ⟨t, i⟩
  let ty : GaloisField p e → Fin (n + 1) := fun a => if h : ∃ z, g z = a then h.choose.1 else 0
  have hN : (N₀ : ℝ) ≤ N := by exact_mod_cast (Nat.le_succ N₀).trans hNN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  refine host_of_field hm w (p := p) (F := GaloisField p e) (by omega) ell h1 N (by omega) A
    (fun t => ?_) (fun t a ha => ?_) ty (fun t a ha => ?_) ?_ ?_
  · rw [card_image_of_injective, card_univ, Fintype.card_fin]
    intro i j h
    simpa using hg h
  · obtain ⟨i, _, rfl⟩ := mem_image.1 ha
    exact (f ⟨t, i⟩).property
  · obtain ⟨i, _, rfl⟩ := mem_image.1 ha
    have h : ∃ z, g z = g ⟨t, i⟩ := ⟨_, rfl⟩
    have h2 := hg h.choose_spec
    simp only [ty, dite_eq_left h, h2]
  · have h2 := (le_max_left _ _).trans hN₀
    rw [div_le_iff₀ hε] at h2
    nlinarith [mul_le_mul_of_nonneg_right hN hε.le]
  · have h2 := (le_max_right _ _).trans hN₀
    rw [div_le_iff₀ hε] at h2
    have hb : #(Bset ell) ≤ 2 * W * N := by
      have h3 := card_Bset ell h1
      rw [hcard] at h3
      have := Nat.le_mul_of_pos_left #(Bset ell) hprime.pos
      omega
    have hb' : (#(Bset ell) : ℝ) ≤ 2 * W * N := by exact_mod_cast hb
    have h4 : (N : ℝ) ^ 2 ≤ N ^ (m - 1) := pow_le_pow_right₀ hN1' (by omega)
    calc (m : ℝ) ^ m * #(Bset ell) ≤ m ^ m * (2 * W * N) :=
          mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = (m ^ m * (2 * W)) * N := by ring
      _ ≤ (N₀ * ε) * N := mul_le_mul_of_nonneg_right h2 hNpos.le
      _ ≤ (N * ε) * N := by gcongr
      _ = ε * N ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hε.le

end YusterSharp
