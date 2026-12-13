module

public import Alspach.O5Lib

@[expose] public section

/-!
# O5, `n` odd: V Lemma 43 (`nOddOneHamMany5s`)

V (Bryant–Horsley–Pettersson, arXiv:1204.3709), Lemma 43: if `n` is odd and `(M, 5^{(3n-11)/2}, n)`
is an `n`-ancestor list with `ν_n(M) = 0`, then `K_n` has an `(M, 5^{(3n-11)/2}, n)`-decomposition.

Vertices `U ⊕ Fin 3`, `|U| = n - 3`: `inr 0 = ∞†`, `inr 1 = ∞₁`, `inr 2 = ∞₂`. The construction is
V's: Lemma 42 (SD, `startDecomp42`) on `U`; the Hamilton cycle `P₁ ∪ [x, ∞₁, ∞†, ∞₂, y]`; the 5-cycle
`P₂ ∪ [x, ∞₂, ∞₁, y]`; the triangles `∞† a b` over the perfect matching `I`; and, for `i = 1, 2`,
Lemma 20 (C5T) on `∞ᵢ ∨ (Cᵢ ∪ Iᵢ)`, `{I₁, I₂}` the two matchings of `C₃`. Then Lemma 41 (`grow_list`),
Lemma 25 (`equalize`), and Lemma 20 again on the triangles through `∞†` plus the 2-regular leave
(`apex_convert`).

V Lemma 28 (SmallishCases, proved in Small28D15-18 and L1HSmall*) is the hypothesis `Small28 n` for
`n ∈ {15, 17}`, stated as V states it. V reduces `n ≤ 13` to Lemma 2; here `15 ≤ n` is assumed
(L1H calls this lemma only for `n ≥ 15`).
-/

open SimpleGraph Finset

namespace Alspach
namespace O5

open NL (walkList isCycleList_walkList mem_walkList cycleEdges_walkList walkList_length)

/-- **V Lemma 28** (SmallishCases) at `n`, as V states it: for an `n`-ancestor list `M` with
`ν_n(M) = 1`, `ν₅(M) ≥ 3`, and `ν₄(M) ≥ 2` if `n = 24`, there is an `(M)`-decomposition of `K_n`.
(V proves it for `n ∈ {15, ..., 20, 22, 24, 26}`.) -/
def Small28 (n : ℕ) : Prop :=
  ∀ M : List ℕ, IsAncestor n M → nu n M = 1 → 3 ≤ nu 5 M → (n = 24 → 2 ≤ nu 4 M) →
    MDecomp (Fin n) M

section Path

variable {X : Type*} {G : SimpleGraph X}

theorem walkList_append {a b : X} (p : G.Walk a b) (w : G.Walk b a) (hw : 1 ≤ w.length) :
    walkList (p.append w) = p.support ++ w.support.tail.dropLast := by
  unfold walkList
  rw [Walk.support_append]
  have h2 : w.support.tail.length = w.length := by
    rw [List.length_tail, Walk.length_support]; omega
  have hne : w.support.tail ≠ [] := by
    intro h; rw [h] at h2; simp at h2; omega
  simp [hne]

end Path

section Odd

variable {U : Type} [Fintype U] [DecidableEq U]

local notation "A0" => (Sum.inr 0 : U ⊕ Fin 3)
local notation "A1" => (Sum.inr 1 : U ⊕ Fin 3)
local notation "A2" => (Sum.inr 2 : U ⊕ Fin 3)

/-- `U` inside `U ⊕ Fin 3`. -/
def inU3 (U : Type) [Fintype U] [DecidableEq U] : Finset (U ⊕ Fin 3) :=
  Finset.univ.image Sum.inl

theorem mem_inU3 {w : U ⊕ Fin 3} : w ∈ inU3 U ↔ w.isLeft := by
  rcases w with a | i <;> simp [inU3]

theorem card_inU3 : (inU3 U).card = Fintype.card U := by
  rw [inU3, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ]

/-- The triangles through `∞†`. -/
def tau3 (c : List (U ⊕ Fin 3)) : Bool :=
  decide (A0 ∈ c ∧ A1 ∉ c ∧ A2 ∉ c ∧ c.length = 3)

theorem tau3_agree {c c' : List (U ⊕ Fin 3)} (h : CycAgreeOn (↑(inU3 U) : Set _)ᶜ c c') :
    tau3 c = tau3 c' := by
  have hS : ∀ i : Fin 3, (Sum.inr i : U ⊕ Fin 3) ∈ (↑(inU3 U) : Set _)ᶜ := by
    intro i; simp [mem_inU3]
  unfold tau3
  apply decide_eq_decide.2
  rw [h.2.1 _ (hS 0), h.2.1 _ (hS 1), h.2.1 _ (hS 2), h.1]

theorem tau3_meets {c : List (U ⊕ Fin 3)} (h : tau3 c = true) :
    ∃ x ∈ c, x ∈ (↑(inU3 U) : Set _)ᶜ := by
  unfold tau3 at h
  simp only [decide_eq_true_eq] at h
  exact ⟨A0, h.1, by simp [mem_inU3]⟩

theorem tau3_shape {c : List (U ⊕ Fin 3)} (h : tau3 c = true) :
    A0 ∈ c ∧ c.length = 3 ∧ ∀ x ∈ c, x = A0 ∨ x ∈ inU3 U := by
  unfold tau3 at h
  simp only [decide_eq_true_eq] at h
  refine ⟨h.1, h.2.2.2, fun x hx => ?_⟩
  rcases x with a | i
  · exact Or.inr (by simp [mem_inU3])
  · fin_cases i
    · exact Or.inl rfl
    · exact absurd hx h.2.1
    · exact absurd hx h.2.2.1

/-- The edge map `U → U ⊕ Fin 3`. -/
abbrev ι3 : Sym2 U → Sym2 (U ⊕ Fin 3) := Sym2.map Sum.inl

/-- The complete-graph hom `U → U ⊕ Fin 3`. -/
def φ3 : (⊤ : SimpleGraph U) →g (⊤ : SimpleGraph (U ⊕ Fin 3)) where
  toFun := Sum.inl
  map_rel' := fun {a b} h => (top_adj _ _).2 (fun e => ((top_adj _ _).1 h) (Sum.inl_injective e))

@[simp] theorem coe_φ3 : ⇑(φ3 : (⊤ : SimpleGraph U) →g (⊤ : SimpleGraph (U ⊕ Fin 3))) = Sum.inl :=
  rfl

/-- The triangle `∞† a b` over the edge `ab`. -/
noncomputable def tri3 (f : Sym2 U) : List (U ⊕ Fin 3) :=
  [A0, Sum.inl (Quot.out f).1, Sum.inl (Quot.out f).2]

theorem out_eq (f : Sym2 U) : s((Quot.out f).1, (Quot.out f).2) = f := Quot.out_eq f

theorem toFinset_map' {X Y : Type*} [DecidableEq X] [DecidableEq Y] (f : X → Y) (l : List X) :
    (l.map f).toFinset = l.toFinset.image f := by
  ext; simp

theorem disj_parts {F F' : Finset (Sym2 U)} {X X' : Finset (Sym2 (U ⊕ Fin 3))}
    (hF : Disjoint F F') (hX : Disjoint X X') (hA : ∀ e ∈ X, ∃ i, Sum.inr i ∈ e)
    (hA' : ∀ e ∈ X', ∃ i, Sum.inr i ∈ e) :
    Disjoint (F.image ι3 ∪ X) (F'.image ι3 ∪ X') := by
  have hι : ∀ f : Sym2 U, ∀ i : Fin 3, (Sum.inr i : U ⊕ Fin 3) ∉ ι3 f := by
    intro f i h
    obtain ⟨a, -, ha⟩ := Sym2.mem_map.1 h
    exact Sum.inl_ne_inr ha
  rw [Finset.disjoint_left]
  intro e h1 h2
  rcases Finset.mem_union.1 h1 with h1 | h1 <;> rcases Finset.mem_union.1 h2 with h2 | h2
  · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨f', hf', hff⟩ := Finset.mem_image.1 h2
    rw [Sym2.map.injective Sum.inl_injective hff] at hf'
    exact Finset.disjoint_left.1 hF hf hf'
  · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨i, hi⟩ := hA' _ h2
    exact hι f i hi
  · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 h2
    obtain ⟨i, hi⟩ := hA _ h1
    exact hι f i hi
  · exact Finset.disjoint_left.1 hX h1 h2

/-- The vertices of `U` other than `x` and `y`. -/
def Sxy (x y : U) : Finset U := Finset.univ.filter (fun v => v ≠ x ∧ v ≠ y)

theorem card_Sxy {x y : U} (hxy : x ≠ y) : (Sxy x y).card = Fintype.card U - 2 := by
  have : Sxy x y = (Finset.univ.erase x).erase y := by
    ext v; simp [Sxy, and_comm]
  rw [this, Finset.card_erase_of_mem (by simp [Ne.symm hxy]), Finset.card_erase_of_mem
    (Finset.mem_univ _), Finset.card_univ]
  omega

/-- A cycle walk on exactly `U \ {x, y}`: its vertex list. -/
theorem cyc_list_facts {x y : U} (hxy : x ≠ y) {c : U} {C : (⊤ : SimpleGraph U).Walk c c}
    (hC : C.IsCycle) (hv : ∀ v, v ∈ C.support ↔ v ≠ x ∧ v ≠ y) :
    IsCycleList (walkList C) ∧ cyc (walkList C) = C.edges.toFinset ∧
      (walkList C).toFinset = Sxy x y ∧ (walkList C).length = Fintype.card U - 2 := by
  have h1 : 1 ≤ C.length := by have := hC.three_le_length; omega
  have hcl := isCycleList_walkList hC
  have hset : (walkList C).toFinset = Sxy x y := by
    ext v
    rw [List.mem_toFinset, mem_walkList C h1, hv]
    simp [Sxy]
  refine ⟨hcl, ?_, hset, ?_⟩
  · unfold cyc; rw [cycleEdges_walkList C h1]
  · rw [← List.toFinset_card_of_nodup hcl.1, hset, card_Sxy hxy]

/-- The edges of `G` with an end outside `U`. -/
theorem cover_lemma {E : Finset (Sym2 (U ⊕ Fin 3))} {x y : U} (hxy : x ≠ y)
    (h01 : s(A0, A1) ∈ E) (h02 : s(A2, A0) ∈ E) (h12 : s(A1, A2) ∈ E)
    (h0 : ∀ v : U, s(A0, Sum.inl v) ∈ E) (h1x : s(A1, Sum.inl x) ∈ E)
    (h1y : s(Sum.inl y, A1) ∈ E) (h2y : s(Sum.inl y, A2) ∈ E) (h2x : s(A2, Sum.inl x) ∈ E)
    (h1 : ∀ v : U, v ≠ x → v ≠ y → s(A1, Sum.inl v) ∈ E)
    (h2 : ∀ v : U, v ≠ x → v ≠ y → s(A2, Sum.inl v) ∈ E) :
    ∀ e : Sym2 (U ⊕ Fin 3), ¬ e.IsDiag → ∀ i : Fin 3, Sum.inr i ∈ e → e ∈ E := by
  intro e hd i hi
  rw [← Sym2.other_spec hi] at hd ⊢
  generalize Sym2.Mem.other hi = w at hd ⊢
  rw [Sym2.mk_isDiag_iff] at hd
  rcases w with v | j
  · fin_cases i
    · exact h0 v
    · by_cases hvx : v = x
      · subst hvx; exact h1x
      by_cases hvy : v = y
      · subst hvy; rw [Sym2.eq_swap]; exact h1y
      exact h1 v hvx hvy
    · by_cases hvx : v = x
      · subst hvx; exact h2x
      by_cases hvy : v = y
      · subst hvy; rw [Sym2.eq_swap]; exact h2y
      exact h2 v hvx hvy
  · fin_cases i <;> fin_cases j <;> simp at hd
    all_goals first | exact h01 | exact h02 | exact h12 | (rw [Sym2.eq_swap]; first
      | exact h01 | exact h02 | exact h12)

set_option maxHeartbeats 1000000 in
/-- **The start packing of V Lemma 43.** `|U| = u` even, `u ≥ 16`, `kk` empty or one length
`6 ≤ k ≤ u - 1`. There is a packing `P'` of `K_{U ⊕ Fin 3}` with lengths
`(u + 3, 5, kk, 3^{u/2}, 5^{(u-2)/2}, 5^{(u-2)/2})` whose leave lies in `U`, with `u/2` triangles
through `∞†` that avoid `∞₁`, `∞₂` (V: properties (i)-(iii)). -/
theorem odd_start (hu : Even (Fintype.card U)) (h16 : 16 ≤ Fintype.card U) (kk : List ℕ)
    (hkk : kk = [] ∨ ∃ k, kk = [k] ∧ 6 ≤ k ∧ k ≤ Fintype.card U - 1) :
    ∃ P : List (List (U ⊕ Fin 3)), IsPacking (completeEdges _) P ∧
      LeaveIn (↑(inU3 U) : Set _) P ∧
      P.map List.length = [Fintype.card U + 3, 5] ++ kk ++
        List.replicate (Fintype.card U / 2) 3 ++
        List.replicate ((Fintype.card U - 2) / 2) 5 ++
        List.replicate ((Fintype.card U - 2) / 2) 5 ∧
      P.countP tau3 = Fintype.card U / 2 := by
  classical
  set u := Fintype.card U with hudef
  obtain ⟨x⟩ : Nonempty U := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨y, hyx⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x
  have hxy : x ≠ y := Ne.symm hyx
  let k : ℕ := kk.headD 6
  have hk6 : 6 ≤ k ∧ k ≤ u - 1 := by
    rcases hkk with rfl | ⟨k', rfl, h1, h2⟩
    · simp only [k, List.headD_nil]; omega
    · simp only [k, List.headD_cons]; omega
  obtain ⟨I, a, b, c, d, e, H, P, C, C₁, C₂, C₃, Q, hI1, hI2, hH, hHl, hP, hPl, hC, hCl,
    hC1, hC2, hC3, hv1, hv2, hv3, hQ, hQl, hdisj⟩ :=
    SD.startDecomp42.{0} U k x y hu h16 hk6.1 hk6.2 hxy
  -- the pairwise disjointness of Lemma 42
  simp only [List.pairwise_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, imp_false, not_false_eq_true,
    true_and] at hdisj
  obtain ⟨⟨dIH, dIP, dIC, dI1, dI2, dI3, dIQ, -⟩, ⟨dHP, dHC, dH1, dH2, dH3, dHQ, -⟩,
    ⟨dPC, dP1, dP2, dP3, dPQ, -⟩, ⟨dC1, dC2, dC3, dCQ, -⟩, ⟨d12, d13, d1Q, -⟩, ⟨d23, d2Q, -⟩,
    ⟨d3Q, -⟩, -⟩ := hdisj
  -- the cycles `C₁, C₂, C₃` as vertex lists
  obtain ⟨c1l, cyc1, set1, len1⟩ := cyc_list_facts hxy hC1 hv1
  obtain ⟨c2l, cyc2, set2, len2⟩ := cyc_list_facts hxy hC2 hv2
  obtain ⟨c3l, cyc3, set3, len3⟩ := cyc_list_facts hxy hC3 hv3
  have hev3 : Even (walkList C₃).length := by
    rw [len3]; obtain ⟨r, hr⟩ := hu; exact ⟨r - 1, by omega⟩
  set m0 := matchP (walkList C₃) 0
  set m1 := matchP (walkList C₃) 1
  have hm0 : m0 ⊆ C₃.edges.toFinset := cyc3 ▸ matchP_sub _ 0
  have hm1 : m1 ⊆ C₃.edges.toFinset := cyc3 ▸ matchP_sub _ 1
  -- the Hamilton cycle `P₁ ∪ [y, ∞₂, ∞†, ∞₁, x]`
  let wH : (⊤ : SimpleGraph (U ⊕ Fin 3)).Walk (φ3 y) (φ3 x) :=
    Walk.cons (v := A2) (by simp) (Walk.cons (v := A0) (by simp)
      (Walk.cons (v := A1) (by simp) (Walk.cons (by simp) Walk.nil)))
  obtain ⟨qH, hqH⟩ : ∃ q, q = (P.map φ3).append wH := ⟨_, rfl⟩
  have hHam : walkList qH = P.support.map Sum.inl ++ [A2, A0, A1] := by
    rw [hqH, walkList_append _ _ (by simp [wH]), Walk.support_map]
    simp [wH]
  have hHamE : cycleEdges (walkList qH) =
      P.edges.map ι3 ++ [s(Sum.inl y, A2), s(A2, A0), s(A0, A1), s(A1, Sum.inl x)] := by
    rw [cycleEdges_walkList qH (by rw [hqH, Walk.length_append]; simp [wH]), hqH,
      Walk.edges_append, Walk.edges_map]
    simp [wH]
  have hHamC : IsCycleList (walkList qH) := by
    rw [hHam]
    refine ⟨?_, by simp⟩
    rw [List.nodup_append]
    refine ⟨hP.support_nodup.map Sum.inl_injective, by simp, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    simp at hb
  -- the 5-cycle `P₂ ∪ [y, ∞₁, ∞₂, x]`
  let wP : (⊤ : SimpleGraph (U ⊕ Fin 3)).Walk (φ3 y) (φ3 x) :=
    Walk.cons (v := A1) (by simp) (Walk.cons (v := A2) (by simp) (Walk.cons (by simp) Walk.nil))
  obtain ⟨qP, hqP⟩ : ∃ q, q = (Q.map φ3).append wP := ⟨_, rfl⟩
  have hPen : walkList qP = Q.support.map Sum.inl ++ [A1, A2] := by
    rw [hqP, walkList_append _ _ (by simp [wP]), Walk.support_map]
    simp [wP]
  have hPenE : cycleEdges (walkList qP) =
      Q.edges.map ι3 ++ [s(Sum.inl y, A1), s(A1, A2), s(A2, Sum.inl x)] := by
    rw [cycleEdges_walkList qP (by rw [hqP, Walk.length_append]; simp [wP]), hqP,
      Walk.edges_append, Walk.edges_map]
    simp [wP]
  have hPenC : IsCycleList (walkList qP) := by
    rw [hPen]
    refine ⟨?_, by simp⟩
    rw [List.nodup_append]
    refine ⟨hQ.support_nodup.map Sum.inl_injective, by simp, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    simp at hb
  -- the `k`-cycle
  have hC1len : 1 ≤ C.length := by have := hC.three_le_length; omega
  let Kc : List (U ⊕ Fin 3) := (walkList C).map Sum.inl
  have hKcC : IsCycleList Kc := (isCycleList_walkList hC).map Sum.inl_injective
  have hKcE : cycleEdges Kc = C.edges.map ι3 := by
    simp only [Kc]; rw [cycleEdges_map, cycleEdges_walkList C hC1len]
  let Kl : List (List (U ⊕ Fin 3)) := kk.map (fun _ => Kc)
  let FK : Finset (Sym2 U) := if kk = [] then ∅ else C.edges.toFinset
  have hKl : IsDecomp (FK.image ι3) Kl := by
    rcases hkk with rfl | ⟨k', rfl, -, -⟩
    · simp [Kl, FK, isDecomp_nil]
    · have h := isDecomp_single hKcC
      have he : (cycleEdges Kc).toFinset = C.edges.toFinset.image ι3 := by
        rw [hKcE, toFinset_map']
      rw [he] at h
      simpa [Kl, FK] using h
  have hKlen : Kl.map List.length = kk := by
    rcases hkk with rfl | ⟨k', rfl, -, -⟩
    · rfl
    · simp only [Kl, Kc, List.map_cons, List.map_nil, List.length_map, walkList_length, hCl, k,
        List.headD_cons]
  -- the perfect matching `I` and the triangles through `∞†`
  have hIF : IsOneFactor I := ⟨fun f hf => SimpleGraph.not_isDiag_of_mem_edgeSet _ (hI1 f hf), hI2⟩
  have hIcard : I.card * 2 = u := O4.card_oneFactor_mul_two hIF
  let Tl : List (List (U ⊕ Fin 3)) := I.toList.map tri3
  have htri : ∀ f ∈ I, IsCycleList (tri3 f) := by
    intro f hf
    have hd := hIF.1 f hf
    rw [← out_eq f, Sym2.mk_isDiag_iff] at hd
    refine ⟨?_, by simp [tri3]⟩
    simp [tri3, hd]
  have htriE : ∀ f, cycleEdges (tri3 f) =
      [s(A0, Sum.inl (Quot.out f).1), s(Sum.inl (Quot.out f).1, Sum.inl (Quot.out f).2),
        s(Sum.inl (Quot.out f).2, A0)] := by
    intro f; rfl
  have hTl : IsDecomp (I.image ι3 ∪ star A0 (inU3 U)) Tl := by
    refine O4.isDecomp_of_cover ?_ ?_ ?_
    · intro c hc
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hc
      exact htri f (Finset.mem_toList.1 hf)
    · intro e he
      rw [mem_edgesOf]
      rcases Finset.mem_union.1 he with he | he
      · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
        refine ⟨tri3 f, List.mem_map.2 ⟨f, Finset.mem_toList.2 hf, rfl⟩, ?_⟩
        rw [htriE]
        have : ι3 f = s(Sum.inl (Quot.out f).1, Sum.inl (Quot.out f).2) := by
          conv_lhs => rw [← out_eq f]
          rfl
        rw [this]; simp
      · obtain ⟨w, hw, rfl⟩ := mem_star.1 he
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hw
        obtain ⟨f, ⟨hf, hvf⟩, -⟩ := hI2 v
        refine ⟨tri3 f, List.mem_map.2 ⟨f, Finset.mem_toList.2 hf, rfl⟩, ?_⟩
        rw [htriE]
        rw [← out_eq f] at hvf
        rcases Sym2.mem_iff.1 hvf with rfl | rfl
        · simp
        · simp [Sym2.eq_swap]
    · have hd : Disjoint (I.image ι3) (star A0 (inU3 U)) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨w, -, hw⟩ := mem_star.1 h2
        have : A0 ∈ ι3 f := hw ▸ Sym2.mem_mk_left _ _
        obtain ⟨a, -, ha⟩ := Sym2.mem_map.1 this
        exact Sum.inl_ne_inr ha
      rw [Finset.card_union_of_disjoint hd, card_star, card_inU3,
        Finset.card_image_of_injective _ (Sym2.map.injective Sum.inl_injective)]
      have : Tl.map List.length = List.replicate I.card 3 := by
        refine List.eq_replicate_iff.2 ⟨by simp [Tl], fun l hl => ?_⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl
        obtain ⟨f, -, rfl⟩ := List.mem_map.1 hc
        rfl
      rw [this, List.sum_replicate, smul_eq_mul]
      omega
  have hTlen : Tl.map List.length = List.replicate (u / 2) 3 := by
    refine List.eq_replicate_iff.2 ⟨by simp [Tl]; omega, fun l hl => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 hc
    rfl
  -- `∞ᵢ ∨ (Cᵢ ∪ Iᵢ)` by V Lemma 20
  let S1 : Finset (U ⊕ Fin 3) := (Sxy x y).image Sum.inl
  have hS1 : ∀ w ∈ S1, ∃ v, w = Sum.inl v ∧ v ∈ walkList C₁ ∧ v ∈ walkList C₂ ∧
      v ∈ walkList C₃ := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    refine ⟨v, rfl, ?_, ?_, ?_⟩
    · rw [← List.mem_toFinset, set1]; exact hv
    · rw [← List.mem_toFinset, set2]; exact hv
    · rw [← List.mem_toFinset, set3]; exact hv
  have hcardS1 : S1.card = u - 2 := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, card_Sxy hxy]
  have hInS1 : ∀ {l : List U}, l.toFinset = Sxy x y → ∀ v, v ∈ l → Sum.inl v ∈ S1 := by
    intro l hl v hv
    exact Finset.mem_image.2 ⟨v, by rw [← hl]; exact List.mem_toFinset.2 hv, rfl⟩
  have five : ∀ (Ci : List U) (mi : Finset (Sym2 U)) (i : Fin 3), i ≠ 0 →
      IsCycleList Ci → Ci.toFinset = Sxy x y → Disjoint (cyc Ci) mi → mi ⊆ cyc (walkList C₃) →
      (∀ v, deg mi v = if v ∈ walkList C₃ then 1 else 0) →
      ∃ D : List (List (U ⊕ Fin 3)), IsDecomp ((cyc Ci ∪ mi).image ι3 ∪ star (Sum.inr i) S1) D ∧
        D.map List.length = List.replicate ((u - 2) / 2) 5 := by
    intro Ci mi i hi hCi hset hd hsub hdeg
    have hiS : (Sum.inr i : U ⊕ Fin 3) ∉ S1 := by simp [S1]
    have hGS : ∀ e ∈ (cyc Ci ∪ mi).image ι3, ∀ w ∈ e, w ∈ S1 := by
      intro e he w hw
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨v, hv, rfl⟩ := Sym2.mem_map.1 hw
      rcases Finset.mem_union.1 hf with hf | hf
      · exact hInS1 hset v (mem_of_mem_cycleEdges (mem_cyc.1 hf) hv)
      · exact hInS1 set3 v (mem_of_mem_cycleEdges (mem_cyc.1 (hsub hf)) hv)
    have hGl : NoLoop ((cyc Ci ∪ mi).image ι3) := by
      intro e he
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
      rw [Sym2.isDiag_map Sum.inl_injective]
      rcases Finset.mem_union.1 hf with hf | hf
      · exact not_isDiag_of_mem_cycleEdges hCi (mem_cyc.1 hf)
      · exact not_isDiag_of_mem_cycleEdges c3l (mem_cyc.1 (hsub hf))
    obtain ⟨D, hD, hD5⟩ := c5_fin (Sum.inr i) S1 hiS ((cyc Ci ∪ mi).image ι3) (mi.image ι3)
      hGS hGl
      (by
        intro w hw
        obtain ⟨v, rfl, -, -, hv3⟩ := hS1 w hw
        have hvC : v ∈ Ci := by rw [← List.mem_toFinset, hset, ← set3]; exact List.mem_toFinset.2 hv3
        rw [deg_image Sum.inl_injective, deg_union hd, deg_cyc hCi, if_pos hvC, hdeg, if_pos hv3])
      (Finset.image_subset_image Finset.subset_union_right)
      (by
        intro w hw
        obtain ⟨v, rfl, -, -, hv3⟩ := hS1 w hw
        rw [deg_image Sum.inl_injective, hdeg, if_pos hv3])
    refine ⟨D, hD, ?_⟩
    have hall : D.map List.length = List.replicate D.length 5 :=
      List.eq_replicate_iff.2 ⟨by simp, fun l hl => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl; exact hD5 c hc⟩
    have hs := hD.sum_length
    rw [hall, List.sum_replicate, smul_eq_mul] at hs
    have hdisjS : Disjoint ((cyc Ci ∪ mi).image ι3) (star (Sum.inr i) S1) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      obtain ⟨w, hw, rfl⟩ := mem_star.1 h2
      exact hiS (hGS _ h1 _ (Sym2.mem_mk_left _ _))
    have hcm : 2 * mi.card = u - 2 := by
      have := sum_deg mi (fun e he => not_isDiag_of_mem_cycleEdges c3l (mem_cyc.1 (hsub he)))
      rw [Finset.sum_congr rfl (fun v _ => hdeg v), Finset.sum_boole] at this
      rw [← this, ← len3]
      have : (Finset.univ.filter (fun v => v ∈ walkList C₃)) = (walkList C₃).toFinset := by
        ext v; simp
      rw [this, List.toFinset_card_of_nodup c3l.1]
      simp
    have hcc : (cyc Ci).card = u - 2 := by
      rw [card_cyc hCi, ← List.toFinset_card_of_nodup hCi.1, hset, card_Sxy hxy]
    rw [Finset.card_union_of_disjoint hdisjS, card_star, hcardS1,
      Finset.card_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
      Finset.card_union_of_disjoint hd, hcc] at hs
    rw [hall]
    congr 1
    obtain ⟨r, hr⟩ := hu
    omega
  have hd1 : Disjoint (cyc (walkList C₁)) m0 := by
    rw [cyc1]; exact Finset.disjoint_of_subset_right hm0 d13
  have hd2 : Disjoint (cyc (walkList C₂)) m1 := by
    rw [cyc2]; exact Finset.disjoint_of_subset_right hm1 d23
  obtain ⟨D1, hD1, hD1len⟩ := five (walkList C₁) m0 1 (by decide) c1l set1 hd1
    (matchP_sub _ 0) (deg_matchP c3l hev3 (by norm_num))
  obtain ⟨D2, hD2, hD2len⟩ := five (walkList C₂) m1 2 (by decide) c2l set2 hd2
    (matchP_sub _ 1) (deg_matchP c3l hev3 (by norm_num))
  -- the pieces and their edge sets
  have hHamD := isDecomp_single hHamC
  have hPenD := isDecomp_single hPenC
  obtain ⟨XH, hXH⟩ : ∃ X : Finset (Sym2 (U ⊕ Fin 3)),
      X = {s(Sum.inl y, A2), s(A2, A0), s(A0, A1), s(A1, Sum.inl x)} := ⟨_, rfl⟩
  obtain ⟨XP, hXP⟩ : ∃ X : Finset (Sym2 (U ⊕ Fin 3)),
      X = {s(Sum.inl y, A1), s(A1, A2), s(A2, Sum.inl x)} := ⟨_, rfl⟩
  have eHam : (cycleEdges (walkList qH)).toFinset = P.edges.toFinset.image ι3 ∪ XH := by
    rw [hHamE, List.toFinset_append, toFinset_map', hXH]; simp
  have ePen : (cycleEdges (walkList qP)).toFinset = Q.edges.toFinset.image ι3 ∪ XP := by
    rw [hPenE, List.toFinset_append, toFinset_map', hXP]; simp
  rw [eHam] at hHamD
  rw [ePen] at hPenD
  have eK : FK.image ι3 = FK.image ι3 ∪ (∅ : Finset (Sym2 (U ⊕ Fin 3))) := by simp
  rw [eK] at hKl
  have eD1 : (cyc (walkList C₁) ∪ m0).image ι3 ∪ star A1 S1 =
      (C₁.edges.toFinset ∪ m0).image ι3 ∪ star A1 S1 := by rw [cyc1]
  have eD2 : (cyc (walkList C₂) ∪ m1).image ι3 ∪ star A2 S1 =
      (C₂.edges.toFinset ∪ m1).image ι3 ∪ star A2 S1 := by rw [cyc2]
  rw [eD1] at hD1
  rw [eD2] at hD2
  -- the A-parts carry an `inr` vertex
  have aH : ∀ e ∈ XH, ∃ i, (Sum.inr i : U ⊕ Fin 3) ∈ e := by
    intro e he; rw [hXH] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> first | exact ⟨_, Sym2.mem_mk_right _ _⟩ |
      exact ⟨_, Sym2.mem_mk_left _ _⟩
  have aP : ∀ e ∈ XP, ∃ i, (Sum.inr i : U ⊕ Fin 3) ∈ e := by
    intro e he; rw [hXP] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> first | exact ⟨_, Sym2.mem_mk_right _ _⟩ |
      exact ⟨_, Sym2.mem_mk_left _ _⟩
  have aK : ∀ e ∈ (∅ : Finset (Sym2 (U ⊕ Fin 3))), ∃ i, (Sum.inr i : U ⊕ Fin 3) ∈ e := by simp
  have aS : ∀ (i : Fin 3) (S : Finset (U ⊕ Fin 3)), ∀ e ∈ star (Sum.inr i) S,
      ∃ j, (Sum.inr j : U ⊕ Fin 3) ∈ e := by
    intro i S e he
    obtain ⟨w, -, rfl⟩ := mem_star.1 he
    exact ⟨i, Sym2.mem_mk_left _ _⟩
  have lS1 : ∀ w ∈ S1, w.isLeft := by
    intro w hw; obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hw; rfl
  have lU : ∀ w ∈ inU3 U, w.isLeft := fun w hw => mem_inU3.1 hw
  have hxS : Sum.inl x ∉ S1 := by simp [S1, Sxy]
  have hyS : Sum.inl y ∉ S1 := by simp [S1, Sxy]
  -- an A-part edge set against a star
  have xs : ∀ (X : Finset (Sym2 (U ⊕ Fin 3))) (i : Fin 3) (S : Finset (U ⊕ Fin 3)),
      (∀ e ∈ X, ∀ w, s(Sum.inr i, w) = e → w ∈ S → False) →
        Disjoint X (star (Sum.inr i) S) := by
    intro X i S h
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨w, hw, rfl⟩ := mem_star.1 h2
    exact h _ h1 w rfl hw
  -- U-part disjointness from Lemma 42
  have dFK : ∀ F : Finset (Sym2 U), Disjoint F C.edges.toFinset → Disjoint F FK := by
    intro F h; simp only [FK]; split_ifs
    · exact Finset.disjoint_empty_right _
    · exact h
  have dFK' : ∀ F : Finset (Sym2 U), Disjoint C.edges.toFinset F → Disjoint FK F := by
    intro F h; exact (dFK F h.symm).symm
  have d01 : Disjoint m0 m1 := matchP_disjoint c3l
  have u1 : ∀ F, Disjoint F C₁.edges.toFinset → Disjoint F C₃.edges.toFinset →
      Disjoint F (C₁.edges.toFinset ∪ m0) := fun F h1 h3 =>
    Finset.disjoint_union_right.2 ⟨h1, Finset.disjoint_of_subset_right hm0 h3⟩
  have u2 : ∀ F, Disjoint F C₂.edges.toFinset → Disjoint F C₃.edges.toFinset →
      Disjoint F (C₂.edges.toFinset ∪ m1) := fun F h1 h3 =>
    Finset.disjoint_union_right.2 ⟨h1, Finset.disjoint_of_subset_right hm1 h3⟩
  -- the A-parts
  have sH0 : Disjoint XH (star A0 (inU3 U)) := xs XH 0 _ (by
    intro e he w hw hwS; rw [hXH] at he; subst hw
    rcases w with v | j
    · simp [Sym2.eq_iff] at he
    · simp [inU3] at hwS)
  have sH1 : Disjoint XH (star A1 S1) := xs XH 1 _ (by
    intro e he w hw hwS; rw [hXH] at he; subst hw
    rcases w with v | j
    · have hv : v ≠ x ∧ v ≠ y := by simpa [S1, Sxy] using hwS
      simp [Sym2.eq_iff, hv.1, hv.2] at he
    · simp [S1] at hwS)
  have sH2 : Disjoint XH (star A2 S1) := xs XH 2 _ (by
    intro e he w hw hwS; rw [hXH] at he; subst hw
    rcases w with v | j
    · have hv : v ≠ x ∧ v ≠ y := by simpa [S1, Sxy] using hwS
      simp [Sym2.eq_iff, hv.1, hv.2] at he
    · simp [S1] at hwS)
  have sP0 : Disjoint XP (star A0 (inU3 U)) := xs XP 0 _ (by
    intro e he w hw hwS; rw [hXP] at he; subst hw
    rcases w with v | j
    · simp [Sym2.eq_iff] at he
    · simp [inU3] at hwS)
  have sP1 : Disjoint XP (star A1 S1) := xs XP 1 _ (by
    intro e he w hw hwS; rw [hXP] at he; subst hw
    rcases w with v | j
    · have hv : v ≠ x ∧ v ≠ y := by simpa [S1, Sxy] using hwS
      simp [Sym2.eq_iff, hv.1, hv.2] at he
    · simp [S1] at hwS)
  have sP2 : Disjoint XP (star A2 S1) := xs XP 2 _ (by
    intro e he w hw hwS; rw [hXP] at he; subst hw
    rcases w with v | j
    · have hv : v ≠ x ∧ v ≠ y := by simpa [S1, Sxy] using hwS
      simp [Sym2.eq_iff, hv.1, hv.2] at he
    · simp [S1] at hwS)
  have sHP : Disjoint XH XP := by
    rw [hXH, hXP, Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff] at h2 <;> simp_all
  have ss : ∀ (i j : Fin 3), i ≠ j → ∀ (S S' : Finset (U ⊕ Fin 3)), (∀ w ∈ S', w.isLeft) →
      Disjoint (star (Sum.inr i) S) (star (Sum.inr j) S') := by
    intro i j hij S S' hS'
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨w, -, rfl⟩ := mem_star.1 h1
    obtain ⟨w', hw', h⟩ := mem_star.1 h2
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h, -⟩ | ⟨-, h⟩
    · exact hij (Sum.inr_injective h).symm
    · have := hS' w' hw'; rw [h] at this; simp at this
  -- the start packing
  let EH := P.edges.toFinset.image ι3 ∪ XH
  let EP := Q.edges.toFinset.image ι3 ∪ XP
  let EK := FK.image ι3 ∪ (∅ : Finset (Sym2 (U ⊕ Fin 3)))
  let ET := I.image ι3 ∪ star A0 (inU3 U)
  let E1 := (C₁.edges.toFinset ∪ m0).image ι3 ∪ star A1 S1
  let E2 := (C₂.edges.toFinset ∪ m1).image ι3 ∪ star A2 S1
  have d12' : Disjoint E1 E2 :=
    disj_parts (Finset.disjoint_union_left.2 ⟨u2 _ d12 d13, Finset.disjoint_union_right.2
      ⟨Finset.disjoint_of_subset_left hm0 d23.symm, d01⟩⟩) (ss 1 2 (by decide) _ _ lS1)
      (aS 1 S1) (aS 2 S1)
  have dT1 : Disjoint ET E1 := disj_parts (u1 _ dI1 dI3) (ss 0 1 (by decide) _ _ lS1)
    (aS 0 _) (aS 1 S1)
  have dT2 : Disjoint ET E2 := disj_parts (u2 _ dI2 dI3) (ss 0 2 (by decide) _ _ lS1)
    (aS 0 _) (aS 2 S1)
  have dKT : Disjoint EK ET := disj_parts (dFK' _ dIC.symm) (by simp) aK (aS 0 _)
  have dK1 : Disjoint EK E1 := disj_parts (dFK' _ (u1 _ dC1 dC3)) (by simp) aK (aS 1 S1)
  have dK2 : Disjoint EK E2 := disj_parts (dFK' _ (u2 _ dC2 dC3)) (by simp) aK (aS 2 S1)
  have dPK : Disjoint EP EK := disj_parts (dFK _ dCQ.symm) (by simp) aP aK
  have dPT : Disjoint EP ET := disj_parts dIQ.symm sP0 aP (aS 0 _)
  have dP1' : Disjoint EP E1 := disj_parts (u1 _ d1Q.symm d3Q.symm) sP1 aP (aS 1 S1)
  have dP2' : Disjoint EP E2 := disj_parts (u2 _ d2Q.symm d3Q.symm) sP2 aP (aS 2 S1)
  have dHP' : Disjoint EH EP := disj_parts dPQ sHP aH aP
  have dHK : Disjoint EH EK := disj_parts (dFK _ dPC) (by simp) aH aK
  have dHT : Disjoint EH ET := disj_parts dIP.symm sH0 aH (aS 0 _)
  have dH1' : Disjoint EH E1 := disj_parts (u1 _ dP1 dP3) sH1 aH (aS 1 S1)
  have dH2' : Disjoint EH E2 := disj_parts (u2 _ dP2 dP3) sH2 aH (aS 2 S1)
  let P0 := [walkList qH] ++ ([walkList qP] ++ (Kl ++ (Tl ++ (D1 ++ D2))))
  have hdec : IsDecomp (EH ∪ (EP ∪ (EK ∪ (ET ∪ (E1 ∪ E2))))) P0 :=
    hHamD.append (hPenD.append (hKl.append (hTl.append (hD1.append hD2 d12')
      (Finset.disjoint_union_right.2 ⟨dT1, dT2⟩))
      (Finset.disjoint_union_right.2 ⟨dKT, Finset.disjoint_union_right.2 ⟨dK1, dK2⟩⟩))
      (Finset.disjoint_union_right.2 ⟨dPK, Finset.disjoint_union_right.2 ⟨dPT,
        Finset.disjoint_union_right.2 ⟨dP1', dP2'⟩⟩⟩))
      (Finset.disjoint_union_right.2 ⟨dHP', Finset.disjoint_union_right.2 ⟨dHK,
        Finset.disjoint_union_right.2 ⟨dHT, Finset.disjoint_union_right.2 ⟨dH1', dH2'⟩⟩⟩⟩)
  refine ⟨P0, ?_, ?_, ?_, ?_⟩
  · -- a packing of `K_{U ⊕ Fin 3}`
    refine ⟨hdec.isCycle, hdec.nodup, fun e he => ?_⟩
    obtain ⟨c, hc, hec⟩ := mem_edgesOf.1 he
    exact mem_completeEdges.2 (not_isDiag_of_mem_cycleEdges (hdec.isCycle c hc) hec)
  · -- every edge at `∞†, ∞₁, ∞₂` is used
    intro e he w hw
    rw [mem_leave] at he
    rcases w with v | i
    · simp [mem_inU3]
    · exfalso
      apply he.2
      have mH : ∀ f ∈ XH, f ∈ EH ∪ (EP ∪ (EK ∪ (ET ∪ (E1 ∪ E2)))) := fun f hf =>
        Finset.mem_union_left _ (Finset.mem_union_right _ hf)
      have mP : ∀ f ∈ XP, f ∈ EH ∪ (EP ∪ (EK ∪ (ET ∪ (E1 ∪ E2)))) := fun f hf =>
        Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ hf))
      have mT : ∀ v : U, s(A0, Sum.inl v) ∈ EH ∪ (EP ∪ (EK ∪ (ET ∪ (E1 ∪ E2)))) := fun v =>
        Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_union_right _
            (mem_star.2 ⟨Sum.inl v, by simp [inU3], rfl⟩)))))
      have m1 : ∀ v : U, v ≠ x → v ≠ y →
          s(A1, Sum.inl v) ∈ EH ∪ (EP ∪ (EK ∪ (ET ∪ (E1 ∪ E2)))) :=
        fun v hx hy => Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (mem_star.2 ⟨Sum.inl v, by simp [S1, Sxy, hx, hy], rfl⟩))))))
      have m2 : ∀ v : U, v ≠ x → v ≠ y →
          s(A2, Sum.inl v) ∈ EH ∪ (EP ∪ (EK ∪ (ET ∪ (E1 ∪ E2)))) :=
        fun v hx hy => Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (mem_star.2 ⟨Sum.inl v, by simp [S1, Sxy, hx, hy], rfl⟩))))))
      refine hdec.cover e (cover_lemma hxy (mH _ (by rw [hXH]; simp)) (mH _ (by rw [hXH]; simp))
        (mP _ (by rw [hXP]; simp)) mT (mH _ (by rw [hXH]; simp)) (mP _ (by rw [hXP]; simp))
        (mH _ (by rw [hXH]; simp)) (mP _ (by rw [hXP]; simp)) m1 m2 e
        (mem_completeEdges.1 he.1) i hw)
  · -- the lengths
    simp only [P0, List.map_append, List.map_cons, List.map_nil, hKlen, hTlen, hD1len, hD2len,
      hHam, hPen, List.length_append, List.length_map, Walk.length_support, hPl, hQl,
      List.length_cons, List.length_nil]
    have : u - 1 + 1 + 3 = u + 3 := by omega
    rw [this]
    simp
  · -- the triangles through `∞†`
    have h1 : tau3 (walkList qH) = false := by
      unfold tau3; exact decide_eq_false (fun h => h.2.1 (by rw [hHam]; simp))
    have h2 : tau3 (walkList qP) = false := by
      unfold tau3; exact decide_eq_false (fun h => h.2.1 (by rw [hPen]; simp))
    have hK : Kl.countP tau3 = 0 := by
      rw [List.countP_eq_zero]
      intro c hc
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc
      simp [tau3, Kc]
    have hT : Tl.countP tau3 = Tl.length := by
      rw [List.countP_eq_length]
      intro c hc
      obtain ⟨f, -, rfl⟩ := List.mem_map.1 hc
      simp [tau3, tri3]
    have h5 : ∀ D : List (List (U ⊕ Fin 3)), (∀ c ∈ D, c.length = 5) → D.countP tau3 = 0 := by
      intro D hD
      rw [List.countP_eq_zero]
      intro c hc
      simp [tau3, hD c hc]
    have hD1' : ∀ c ∈ D1, c.length = 5 := fun c hc => by
      have := List.eq_replicate_iff.1 hD1len
      exact this.2 _ (List.mem_map.2 ⟨c, hc, rfl⟩)
    have hD2' : ∀ c ∈ D2, c.length = 5 := fun c hc => by
      have := List.eq_replicate_iff.1 hD2len
      exact this.2 _ (List.mem_map.2 ⟨c, hc, rfl⟩)
    simp only [P0, List.countP_append, List.countP_cons, List.countP_nil, h1, h2, hK, hT,
      h5 D1 hD1', h5 D2 hD2']
    simp [Tl]
    omega


/-! ## Ancestor-list facts and the length bookkeeping -/

/-- In an `n`-ancestor list `(M, 5^t, ..)` with `t ≥ 1`, `ν_n(M) = 0` and the last entry `n`,
every entry of `M` lies in `[3, n - 5]` and at most one is `≥ 6` (V: "it follows from (6) in the
definition of ancestor lists that any cycle length in `M` is at most `n - 5`"). -/
theorem entries5 {n t : ℕ} {M T : List ℕ} (ht : 1 ≤ t) (h5 : n ≠ 5)
    (hA : IsAncestor n (M ++ List.replicate t 5 ++ T)) (hM : nu n M = 0) (hT : ∀ m ∈ T, m = n) :
    (∀ m ∈ M, 3 ≤ m ∧ m + 5 ≤ n) ∧ M.countP (fun m => decide (6 ≤ m)) ≤ 1 := by
  set L := M ++ List.replicate t 5 ++ T with hL
  have hML : ∀ a ∈ M, a ∈ L := fun a ha =>
    List.mem_append_left _ (List.mem_append_left _ ha)
  have h5L : 1 ≤ nu 5 L := by
    unfold nu
    rw [hL, List.count_append, List.count_append, List.count_replicate_self]
    omega
  have hle : ∀ m ∈ M, 3 ≤ m ∧ m + 5 ≤ n := by
    intro m hm
    have hb := hA.1.1 m (hML m hm)
    have hne : m ≠ n := fun h => (List.count_eq_zero.1 hM) (by rw [← h]; exact hm)
    have hpos : 0 < nu m L := List.count_pos_iff.2 (hML m hm)
    refine ⟨hb.1, ?_⟩
    by_contra hc
    have h6 := hA.2.2.2.2.2.1
    have h7 := hA.2.2.2.2.2.2
    have : m = n - 1 ∨ m = n - 2 ∨ m = n - 3 ∨ m = n - 4 := by omega
    rcases this with h | h | h | h
    · have := (h6 (by rw [← h]; omega)).2; omega
    · have := (h6 (by rw [← h]; omega)).2; omega
    · have := h7 (by rw [← h]; omega); omega
    · have := h7 (by rw [← h]; omega); omega
  refine ⟨hle, ?_⟩
  have hmid := hA.2.1
  unfold nuMid at hmid
  have : M.countP (fun m => decide (6 ≤ m)) ≤ L.countP (fun m => decide (6 ≤ m ∧ m + 1 ≤ n)) := by
    rw [hL, List.countP_append, List.countP_append]
    have : M.countP (fun m => decide (6 ≤ m)) = M.countP (fun m => decide (6 ≤ m ∧ m + 1 ≤ n)) := by
      apply List.countP_congr
      intro m hm
      have := hle m hm
      simp only [decide_eq_true_eq]
      omega
    omega
  omega

/-- `M` splits into its entries `≤ 5` and at most one longer entry. -/
theorem split5 {n : ℕ} {M : List ℕ} (hle : ∀ m ∈ M, 3 ≤ m ∧ m + 5 ≤ n)
    (h1 : M.countP (fun m => decide (6 ≤ m)) ≤ 1) :
    let R := M.filter (fun m => decide (m ≤ 5))
    let K := M.filter (fun m => !decide (m ≤ 5))
    M.Perm (R ++ K) ∧ (∀ m ∈ R, m = 3 ∨ m = 4 ∨ m = 5) ∧
      (K = [] ∨ ∃ k, K = [k] ∧ 6 ≤ k ∧ k + 5 ≤ n) := by
  intro R K
  refine ⟨(List.filter_append_perm _ M).symm, ?_, ?_⟩
  · intro m hm
    obtain ⟨hm, h⟩ := List.mem_filter.1 hm
    have := (hle m hm).1
    simp only [decide_eq_true_eq] at h
    omega
  · have hlen : K.length ≤ 1 := by
      rw [show K.length = M.countP (fun m => decide (6 ≤ m)) by
        rw [← List.countP_eq_length_filter]
        apply List.countP_congr
        intro m _
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
        omega]
      exact h1
    match hK : K, hlen with
    | [], _ => exact Or.inl rfl
    | [k], _ =>
      have hk : k ∈ K := by rw [hK]; exact List.mem_singleton_self k
      obtain ⟨hkM, h⟩ := List.mem_filter.1 hk
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
      exact Or.inr ⟨k, rfl, by omega, (hle k hkM).2⟩

/-- The final length bookkeeping of V Lemmas 43 and 44. -/
theorem final_perm {a c : ℕ} {top : ℕ} {K R M F H : List ℕ} (hM : M.Perm (R ++ K))
    (hF : (List.replicate c 3 ++ F).Perm (H ++ K ++ List.replicate c 3 ++ List.replicate a 5 ++ R)) :
    (F ++ List.replicate c 5).Perm (M ++ List.replicate (a + c) 5 ++ H) := by
  rw [← Multiset.coe_eq_coe] at hM hF ⊢
  rw [List.replicate_add]
  simp only [← Multiset.coe_add] at hM hF ⊢
  have hF' : (F : Multiset ℕ) = ↑H + ↑K + ↑(List.replicate a 5) + ↑R := by
    apply add_left_cancel (a := (↑(List.replicate c 3) : Multiset ℕ))
    rw [hF]; abel
  rw [hF', hM]; abel

end Odd

section OddMain

/-- **V Lemma 43** (`nOddOneHamMany5s`). If `n` is odd and `(M, 5^{(3n-11)/2}, n)` is an
`n`-ancestor list with `ν_n(M) = 0`, then `K_n` has an `(M, 5^{(3n-11)/2}, n)`-decomposition.
`n ≥ 15`; for `n ∈ {15, 17}` V uses Lemma 28 (`Small28`, a hypothesis here). -/
theorem nOddOneHamMany5s {n : ℕ} (hn : Odd n) (h15 : 15 ≤ n) (hS : Small28 15 ∧ Small28 17)
    {M : List ℕ} (hA : IsAncestor n (M ++ List.replicate ((3 * n - 11) / 2) 5 ++ [n]))
    (hM : nu n M = 0) :
    MDecomp (Fin n) (M ++ List.replicate ((3 * n - 11) / 2) 5 ++ [n]) := by
  classical
  have hcount5 : (3 * n - 11) / 2 ≤ nu 5 (M ++ List.replicate ((3 * n - 11) / 2) 5 ++ [n]) := by
    unfold nu
    rw [List.count_append, List.count_append, List.count_replicate_self]
    omega
  by_cases hsm : n = 15 ∨ n = 17
  · have hnn : nu n (M ++ List.replicate ((3 * n - 11) / 2) 5 ++ [n]) = 1 := by
      unfold nu at hM ⊢
      rw [List.count_append, List.count_append, hM, List.count_replicate]
      simp
      omega
    rcases hsm with rfl | rfl
    · exact hS.1 _ hA hnn (by omega) (by omega)
    · exact hS.2 _ hA hnn (by omega) (by omega)
  obtain ⟨s, rfl⟩ : ∃ s, n = 2 * s + 19 := ⟨(n - 19) / 2, by obtain ⟨r, hr⟩ := hn; omega⟩
  rw [show (3 * (2 * s + 19) - 11) / 2 = 3 * s + 23 by omega] at hA ⊢
  obtain ⟨hle, h1⟩ := entries5 (T := [2 * s + 19]) (by omega) (by omega) hA hM (by simp)
  obtain ⟨hMp, hR, hK⟩ := split5 hle h1
  set R := M.filter (fun m => decide (m ≤ 5))
  set K := M.filter (fun m => !decide (m ≤ 5))
  let U := Fin (2 * s + 16)
  have hU : Fintype.card U = 2 * s + 16 := Fintype.card_fin _
  have hW : Fintype.card (U ⊕ Fin 3) = 2 * s + 19 := by
    rw [Fintype.card_sum, hU, Fintype.card_fin]
  have hWodd : Odd (Fintype.card (U ⊕ Fin 3)) := by rw [hW]; exact ⟨s + 9, by ring⟩
  have hK' : K = [] ∨ ∃ k, K = [k] ∧ 6 ≤ k ∧ k ≤ Fintype.card U - 1 := by
    rcases hK with h | ⟨k, h, h6, hk⟩
    · exact Or.inl h
    · exact Or.inr ⟨k, h, h6, by rw [hU]; omega⟩
  obtain ⟨P0, hP0, hL0, hl0, hc0⟩ :=
    odd_start (U := U) (by rw [hU]; exact ⟨s + 8, by ring⟩) (by rw [hU]; omega) K hK'
  rw [hU, show (2 * s + 16) / 2 = s + 8 by omega, show (2 * s + 16 - 2) / 2 = s + 7 by omega]
    at hl0
  rw [hU, show (2 * s + 16) / 2 = s + 8 by omega] at hc0
  rw [show 2 * s + 16 + 3 = 2 * s + 19 by ring] at hl0
  -- the edge count
  have hE : (completeEdges (U ⊕ Fin 3)).card = (2 * s + 19) * (s + 9) := by
    rw [card_completeEdges, hW]
    exact O4.choose_two_eq (by rw [show 2 * s + 19 - 1 = 2 * s + 18 by omega]; ring)
  have hsum := hA.1.2
  rw [show (2 * s + 19 - 1) / 2 = s + 9 by omega] at hsum
  have hMs : M.sum = R.sum + K.sum := by rw [hMp.sum_eq, List.sum_append]
  simp only [List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil, smul_eq_mul]
    at hsum
  have hP0s := hP0.sum_add_card_leave
  rw [hl0, hE] at hP0s
  simp only [List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil, smul_eq_mul]
    at hP0s
  have hUc : (inU3 U).card = 2 * s + 16 := by rw [card_inU3, hU]
  have hleave0 : (leave (completeEdges (U ⊕ Fin 3)) P0).card = R.sum + (2 * s + 16) := by
    generalize (2 * s + 19) * (s + 9) = X at hsum hP0s
    omega
  -- V Lemma 41, repeatedly
  obtain ⟨P1, hP1, hl1, he1, hL1⟩ := grow_list hWodd (inU3 U) (by omega) R P0 hP0 hL0 hR
    (by rw [hUc, hleave0]; omega)
  have hleave1 := leave_card_eq hP0 hP1 hl1
  -- V Lemma 25, repeatedly
  obtain ⟨P2, hP2, hl2, he2, hL2, hd2⟩ := equalize hWodd (inU3 U) 2 even_two _ P1 le_rfl hP1 hL1
    (by rw [hUc]; omega)
  -- the triangles through `∞†`
  have hc2 : P2.countP tau3 = s + 8 := by
    rw [← hc0]
    exact (countP_equivOn (he1.trans he2) tau3 (fun c c' h => tau3_agree h)
      (fun c h => tau3_meets h)).symm
  obtain ⟨D, hDl, hDd⟩ := apex_convert (Sum.inr 0) (inU3 U) (by simp [inU3])
    (fun e he => mem_completeEdges.1 he) hP2 (fun e he x hx => hL2 e he x hx) hd2 tau3
    (fun c _ hc => tau3_shape hc) (by rw [hc2, hUc]; ring)
  rw [hUc, show (2 * s + 16) / 2 = s + 8 by omega] at hDl
  refine ((MDecomp.of_odd hWodd hDd rfl).congr (Fintype.equivFinOfCardEq hW)).of_perm ?_
  rw [List.map_append, hDl]
  -- lengths
  have hsplit : (((P2.filter tau3).map List.length) ++ (P2.filter (fun c => !tau3 c)).map
      List.length).Perm (P2.map List.length) := by
    rw [← List.map_append]; exact (List.filter_append_perm _ _).map _
  have htri : (P2.filter tau3).map List.length = List.replicate (s + 8) 3 := by
    refine List.eq_replicate_iff.2 ⟨by rw [List.length_map, ← List.countP_eq_length_filter, hc2],
      fun l hl => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl
    exact (tau3_shape (List.mem_filter.1 hc).2).2.1
  rw [htri, hl2, hl1, hl0] at hsplit
  have := final_perm (a := (s + 7) + (s + 7)) (top := 2 * s + 19) (H := [2 * s + 19, 5]) hMp
    (by
      refine hsplit.trans ?_
      simp only [List.append_assoc, List.replicate_add]
      try exact List.Perm.refl _)
  refine this.trans ?_
  rw [show s + 7 + (s + 7) + (s + 8) = 3 * s + 22 by ring]
  refine List.perm_iff_count.2 (fun x => ?_)
  simp [List.count_append, List.count_replicate, List.count_cons]
  split_ifs <;> omega

end OddMain

end O5
end Alspach
