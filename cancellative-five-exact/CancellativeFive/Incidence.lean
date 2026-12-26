module

public import CancellativeFive.Cover

@[expose] public section

/-! Link incidence at 15 support points.

Abstract setting: a cancellative 5-uniform family `G` on a vertex set `S`,
with distinct edges sharing at most three vertices. For a pair `P`, the other
extensions of each link triple `T` of `P` are disjoint pairs avoiding `P ∪ T`
and every *full* link vertex (one whose link star covers all of `S ∖ P`).
Counting full vertices gives the per-pair bound
`U_P + (d−22)² ≤ 94 − 17(d−22)` and, summed, the joint variance bound
`∑_P (D(P)−22)² + ∑_T (D(T)−5)² ≤ 60515 − 260 m`. -/
set_option linter.unusedSectionVars false

namespace CancellativeFive.Incidence

open Finset

variable {V : Type*} [DecidableEq V]

/-- The incidence hypotheses. -/
structure Sys (G : Finset (Finset V)) (S : Finset V) : Prop where
  sub : ∀ E ∈ G, E ⊆ S
  five : ∀ E ∈ G, E.card = 5
  uniq : ∀ E ∈ G, ∀ F ∈ G, 4 ≤ (E ∩ F).card → E = F
  canc : ∀ A ∈ G, ∀ B ∈ G, ∀ C ∈ G, A ∪ B = A ∪ C → B = C

/-- Edges containing `A`. -/
def star (G : Finset (Finset V)) (A : Finset V) : Finset (Finset V) := G.filter (A ⊆ ·)

/-- The degree `D(A)`. -/
def D (G : Finset (Finset V)) (A : Finset V) : ℕ := (star G A).card

variable {G : Finset (Finset V)} {S : Finset V}

theorem mem_star {A E : Finset V} : E ∈ star G A ↔ E ∈ G ∧ A ⊆ E := mem_filter

/-- Packing of pairwise disjoint sets of equal size. -/
theorem pack {F : Finset (Finset V)} {U : Finset V} {c : ℕ}
    (hc : ∀ A ∈ F, A.card = c) (hU : ∀ A ∈ F, A ⊆ U)
    (hd : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) : c * F.card ≤ U.card := by
  have e := card_biUnion (s := F) (t := id) (fun A hA B hB h => hd A hA B hB h)
  simp only [id] at e
  rw [sum_congr rfl hc, sum_const, smul_eq_mul] at e
  have : F.biUnion id ⊆ U := fun a ha => by
    obtain ⟨A, hA, h⟩ := mem_biUnion.mp ha; exact hU A hA h
  have := card_le_card this
  rw [mul_comm]; omega

theorem rem_disj (hs : Sys G S) {A : Finset V} (hA : A.card = 3) {E F : Finset V}
    (hE : E ∈ star G A) (hF : F ∈ star G A) (hne : E ≠ F) : Disjoint (E \ A) (F \ A) := by
  rw [disjoint_left]; intro z hz hz'
  rw [mem_star] at hE hF
  apply hne; apply hs.uniq E hE.1 F hF.1
  have : insert z A ⊆ E ∩ F := by
    intro y hy; rw [mem_insert] at hy; rcases hy with rfl | hy
    · exact mem_inter.mpr ⟨(mem_sdiff.mp hz).1, (mem_sdiff.mp hz').1⟩
    · exact mem_inter.mpr ⟨hE.2 hy, hF.2 hy⟩
  have := card_le_card this
  rw [card_insert_of_notMem (mem_sdiff.mp hz).2, hA] at this
  exact this

/-- Extensions of a triple are disjoint pairs. -/
theorem star_pack (hs : Sys G S) {A : Finset V} (hA : A.card = 3) {Fam : Finset (Finset V)}
    (hFam : Fam ⊆ star G A) {U : Finset V} (hU : ∀ E ∈ Fam, E \ A ⊆ U) :
    2 * Fam.card ≤ U.card := by
  have inj : Set.InjOn (fun E => E \ A) ↑Fam := by
    intro E hE F hF e
    have a := (mem_star.mp (hFam hE)).2
    have b := (mem_star.mp (hFam hF)).2
    simp only at e
    rw [← sdiff_union_of_subset a, ← sdiff_union_of_subset b, e]
  have := pack (F := Fam.image (fun E => E \ A)) (U := U) (c := 2) ?_ ?_ ?_
  · rwa [card_image_of_injOn inj] at this
  · intro B hB; obtain ⟨E, hE, rfl⟩ := mem_image.mp hB
    have := mem_star.mp (hFam hE)
    rw [card_sdiff_of_subset this.2, hs.five E this.1, hA]
  · intro B hB; obtain ⟨E, hE, rfl⟩ := mem_image.mp hB; exact hU E hE
  · intro B hB C hC h
    obtain ⟨E, hE, rfl⟩ := mem_image.mp hB
    obtain ⟨F, hF, rfl⟩ := mem_image.mp hC
    exact rem_disj hs hA (hFam hE) (hFam hF) (fun e => h (e ▸ rfl))

theorem star3 (hs : Sys G S) {A : Finset V} (hA : A.card = 3) (hAS : A ⊆ S) :
    2 * D G A + 3 ≤ S.card := by
  have := star_pack hs hA (subset_refl _) (U := S \ A) fun E hE =>
    sdiff_subset_sdiff (hs.sub E (mem_star.mp hE).1) le_rfl
  rw [card_sdiff_of_subset hAS, hA] at this
  have := card_le_card hAS
  unfold D; omega

section Pair

variable {P : Finset V}

theorem mem_star_insert {v : V} {E : Finset V} :
    E ∈ star G (insert v P) ↔ E ∈ star G P ∧ v ∈ E := by
  simp only [mem_star, insert_subset_iff]; tauto

/-- Double counting of link vertex degrees. -/
theorem sum_inter (I : Finset V) :
    ∑ E ∈ star G P, (I ∩ E).card = ∑ v ∈ I, D G (insert v P) := by
  have h1 : ∀ E ∈ star G P, (I ∩ E).card = ∑ v ∈ I, if v ∈ E then 1 else 0 := by
    intro E _; rw [← card_filter, filter_mem_eq_inter]
  have h2 : ∀ v ∈ I, D G (insert v P) = ∑ E ∈ star G P, if v ∈ E then 1 else 0 := by
    intro v _
    rw [← card_filter]; unfold D; congr 1
    ext E; simp only [mem_filter, mem_star_insert]
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_comm]

theorem pair_card (hs : Sys G S) (hP : P.card = 2) {E : Finset V} (hE : E ∈ star G P) :
    (E \ P).card = 3 := by
  rw [mem_star] at hE
  rw [card_sdiff_of_subset hE.2, hs.five E hE.1, hP]

/-- Link vertex degrees are at most six. -/
theorem deg_le (hs : Sys G S) (hS : S.card = 15) (hP : P.card = 2) (hPS : P ⊆ S)
    {v : V} (hv : v ∈ S \ P) : D G (insert v P) ≤ 6 := by
  have := star3 hs (A := insert v P) (by rw [card_insert_of_notMem (mem_sdiff.mp hv).2, hP])
    (insert_subset (mem_sdiff.mp hv).1 hPS)
  omega

/-- A link vertex whose star covers every other point of `S ∖ P`. -/
def Full (G : Finset (Finset V)) (S P : Finset V) (v : V) : Prop :=
  ∀ w ∈ S, w ∉ P → w ≠ v → ∃ C ∈ G, insert w (insert v P) ⊆ C

theorem full_of_deg (hs : Sys G S) (hS : S.card = 15) (hP : P.card = 2) (hPS : P ⊆ S)
    {v : V} (hv : v ∈ S \ P) (h6 : 6 ≤ D G (insert v P)) : Full G S P v := by
  intro w hw hwP hwv
  by_contra hn
  push Not at hn
  have hA : (insert v P).card = 3 := by rw [card_insert_of_notMem (mem_sdiff.mp hv).2, hP]
  have hAS : insert v P ⊆ S := insert_subset (mem_sdiff.mp hv).1 hPS
  have hwA : w ∈ S \ insert v P := by
    rw [mem_sdiff, mem_insert]; exact ⟨hw, by tauto⟩
  have := star_pack hs hA (subset_refl _) (U := (S \ insert v P).erase w) fun E hE => by
    intro y hy
    have hE' := mem_star.mp hE
    rw [mem_erase]
    refine ⟨?_, sdiff_subset_sdiff (hs.sub E hE'.1) le_rfl hy⟩
    rintro rfl
    exact hn E hE'.1 (insert_subset (mem_sdiff.mp hy).1 hE'.2)
  rw [card_erase_of_mem hwA, card_sdiff_of_subset hAS, hA, hS] at this
  unfold D at h6; omega

/-- Full link vertices. -/
noncomputable def fulls (G : Finset (Finset V)) (S P : Finset V) : Finset V := by
  classical exact (S \ P).filter (Full G S P)

theorem mem_fulls_iff {v : V} : v ∈ fulls G S P ↔ v ∈ S \ P ∧ Full G S P v := by
  unfold fulls; classical exact mem_filter

theorem fulls_sub : fulls G S P ⊆ S \ P := fun _ h => (mem_fulls_iff.mp h).1

theorem mem_fulls {v : V} : v ∈ fulls G S P → Full G S P v := fun h => (mem_fulls_iff.mp h).2

/-- Each link edge has three vertices outside `P`, so the degrees sum to `3 d`. -/
theorem full_count (hs : Sys G S) (hS : S.card = 15) (hP : P.card = 2) (hPS : P ⊆ S) :
    3 * D G P ≤ 65 + (fulls G S P).card := by
  classical
  have e := sum_inter (G := G) (P := P) (S \ P)
  have e3 : ∀ E ∈ star G P, ((S \ P) ∩ E).card = 3 := by
    intro E hE
    have : (S \ P) ∩ E = E \ P := by
      ext y; simp only [mem_inter, mem_sdiff]
      constructor
      · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', h⟩
      · rintro ⟨h', h⟩; exact ⟨⟨hs.sub E (mem_star.mp hE).1 h', h⟩, h'⟩
    rw [this, pair_card hs hP hE]
  rw [sum_congr rfl e3, sum_const, smul_eq_mul] at e
  have le : ∀ v ∈ S \ P, D G (insert v P) ≤ 5 + if v ∈ fulls G S P then 1 else 0 := by
    intro v hv
    have := deg_le hs hS hP hPS hv
    split_ifs with h
    · omega
    · by_contra c
      exact h (mem_fulls_iff.mpr ⟨hv, full_of_deg hs hS hP hPS hv (by omega)⟩)
  have := sum_le_sum le
  rw [sum_add_distrib, sum_const, smul_eq_mul, sum_boole, card_sdiff_of_subset hPS, hS, hP] at this
  have fs : (S \ P).filter (· ∈ fulls G S P) = fulls G S P := by
    ext v; simp only [mem_filter]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨fulls_sub h, h⟩
  rw [fs, ← e] at this
  unfold D; simp only [Nat.cast_id] at this; omega

/-- Another extension of a link triple misses the link edge outside the triple. -/
theorem out_edge (hs : Sys G S) (hP : P.card = 2) {E F : Finset V} (hE : E ∈ star G P)
    (hF : F ∈ (star G (E \ P)).erase E) {y : V} (hy : y ∈ F \ (E \ P)) : y ∉ E := by
  intro yE
  have hF' := mem_erase.mp hF
  have hFs := mem_star.mp hF'.2
  have hEs := mem_star.mp hE
  apply hF'.1
  apply hs.uniq F hFs.1 E hEs.1
  have yT : y ∉ E \ P := (mem_sdiff.mp hy).2
  have : insert y (E \ P) ⊆ F ∩ E := by
    intro z hz; rw [mem_insert] at hz; rcases hz with rfl | hz
    · exact mem_inter.mpr ⟨(mem_sdiff.mp hy).1, yE⟩
    · exact mem_inter.mpr ⟨hFs.2 hz, (mem_sdiff.mp hz).1⟩
  have := card_le_card this
  rwa [card_insert_of_notMem yT, pair_card hs hP hE] at this

/-- **Matching bound.** For a link edge `E ⊇ P` and full vertices `I`, the other
extensions of `T = E ∖ P` are disjoint pairs in `S ∖ (E ∪ I)`. -/
theorem other_bound (hs : Sys G S) (hS : S.card = 15) (hP : P.card = 2)
    {E : Finset V} (hE : E ∈ star G P) {I : Finset V} (hI : I ⊆ fulls G S P) :
    2 * ((star G (E \ P)).erase E).card + I.card ≤ 10 + (I ∩ E).card := by
  have hEs := mem_star.mp hE
  have hT := pair_card hs hP hE
  have key := star_pack hs hT (erase_subset _ _) (U := (S \ E) \ I) fun F hF => by
    intro y hy
    have hF' := mem_erase.mp hF
    have hFs := mem_star.mp hF'.2
    have yE := out_edge hs hP hE hF hy
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hs.sub F hFs.1 (mem_sdiff.mp hy).1, yE⟩, fun yI => ?_⟩
    have full := mem_fulls (hI yI)
    have c2 : (F \ (E \ P)).card = 2 := by
      rw [card_sdiff_of_subset hFs.2, hs.five F hFs.1, hT]
    have c1 : ((F \ (E \ P)).erase y).card = 1 := by rw [card_erase_of_mem hy, c2]
    obtain ⟨w, hw⟩ := card_eq_one.mp c1
    have wm : w ∈ F \ (E \ P) := mem_of_mem_erase (hw ▸ mem_singleton_self w)
    have wy : w ≠ y := ne_of_mem_erase (hw ▸ mem_singleton_self w)
    have wE := out_edge hs hP hE hF wm
    obtain ⟨C, hC, hCs⟩ := full w (hs.sub F hFs.1 (mem_sdiff.mp wm).1)
      (fun h => wE (hEs.2 h)) wy
    apply hF'.1
    apply hs.canc C hC F hFs.1 E hEs.1
    have rest : ∀ z ∈ F \ (E \ P), z ∈ C := by
      intro z hz
      by_cases zy : z = y
      · exact hCs (mem_insert_of_mem (zy ▸ mem_insert_self y P))
      · have : z ∈ (F \ (E \ P)).erase y := mem_erase.mpr ⟨zy, hz⟩
        rw [hw, mem_singleton] at this
        rw [this]; exact hCs (mem_insert_self w _)
    ext z; simp only [mem_union]
    constructor
    · rintro (h | h)
      · exact .inl h
      · by_cases zT : z ∈ E \ P
        · exact .inr (mem_sdiff.mp zT).1
        · exact .inl (rest z (mem_sdiff.mpr ⟨h, zT⟩))
    · rintro (h | h)
      · exact .inl h
      · by_cases zP : z ∈ P
        · exact .inl (hCs (mem_insert_of_mem (mem_insert_of_mem zP)))
        · exact .inr (hFs.2 (mem_sdiff.mpr ⟨h, zP⟩))
  have IS : I ⊆ S := fun v hv => (mem_sdiff.mp (fulls_sub (hI hv))).1
  have a := card_sdiff_add_card_inter (S \ E) I
  have b := card_sdiff_add_card_inter I E
  have c : I \ E ⊆ (S \ E) ∩ I := fun v hv =>
    mem_inter.mpr ⟨mem_sdiff.mpr ⟨IS (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩,
      (mem_sdiff.mp hv).1⟩
  have c' := card_le_card c
  rw [card_sdiff_of_subset (hs.sub E hEs.1), hs.five E hEs.1, hS] at a
  omega

/-- Full vertices meet a link edge in at most three points. -/
theorem inter_le (hs : Sys G S) (hP : P.card = 2) {E : Finset V} (hE : E ∈ star G P)
    {I : Finset V} (hI : I ⊆ fulls G S P) : (I ∩ E).card ≤ 3 := by
  have : I ∩ E ⊆ E \ P := fun v hv =>
    mem_sdiff.mpr ⟨(mem_inter.mp hv).2, (mem_sdiff.mp (fulls_sub (hI (mem_inter.mp hv).1))).2⟩
  have := card_le_card this
  rwa [pair_card hs hP hE] at this

/-- Pairs of full vertices lie in at most one link edge. -/
theorem pair_pack (hs : Sys G S) (hP : P.card = 2) {I : Finset V} (hI : I ⊆ fulls G S P) :
    ∑ E ∈ star G P, (I ∩ E).card.choose 2 ≤ I.card.choose 2 := by
  have e := card_biUnion (s := star G P) (t := fun E => (I ∩ E).powersetCard 2) (by
    intro E hE F hF hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro Q hQ hQ'
    rw [mem_powersetCard] at hQ hQ'
    apply hne
    have hEs := mem_star.mp hE
    have hFs := mem_star.mp hF
    apply hs.uniq E hEs.1 F hFs.1
    have dj : Disjoint Q P := by
      rw [disjoint_left]; intro v hv hvP
      exact (mem_sdiff.mp (fulls_sub (hI (mem_inter.mp (hQ.1 hv)).1))).2 hvP
    have sub : Q ∪ P ⊆ E ∩ F := union_subset
      (fun v hv => mem_inter.mpr ⟨(mem_inter.mp (hQ.1 hv)).2, (mem_inter.mp (hQ'.1 hv)).2⟩)
      (subset_inter hEs.2 hFs.2)
    have := card_le_card sub
    rw [card_union_of_disjoint dj, hQ.2, hP] at this
    exact this)
  simp only [card_powersetCard] at e
  rw [← e, ← card_powersetCard]
  apply card_le_card
  intro Q hQ
  obtain ⟨E, _, hQ⟩ := mem_biUnion.mp hQ
  rw [mem_powersetCard] at hQ ⊢
  exact ⟨hQ.1.trans inter_subset_left, hQ.2⟩

/-- `U_P = ∑_{T in link P} (D(T) − 1)`. -/
def Up (G : Finset (Finset V)) (P : Finset V) : ℤ :=
  ∑ E ∈ star G P, ((D G (E \ P) : ℤ) - 1)

theorem up_term {E : Finset V} (hE : E ∈ star G P) :
    (D G (E \ P) : ℤ) - 1 = (((star G (E \ P)).erase E).card : ℤ) := by
  have : E ∈ star G (E \ P) := mem_star.mpr ⟨(mem_star.mp hE).1, sdiff_subset⟩
  have h := card_erase_of_mem this
  have h1 : 1 ≤ (star G (E \ P)).card := card_pos.mpr ⟨E, this⟩
  unfold D; rw [h]; push_cast [h1]; ring

/-- **Per-pair incidence bound at 15 points.** -/
theorem pair_bound (hs : Sys G S) (hS : S.card = 15) (hP : P.card = 2) (hPS : P ⊆ S)
    (hd : 1 ≤ D G P) : Up G P + ((D G P : ℤ) - 22) ^ 2 ≤ 94 - 17 * ((D G P : ℤ) - 22) := by
  set m : Finset V → ℕ := fun E => ((star G (E \ P)).erase E).card with hm
  have eU : Up G P = ((∑ E ∈ star G P, m E : ℕ) : ℤ) := by
    unfold Up; push_cast; exact sum_congr rfl fun E hE => up_term hE
  rw [eU]
  have fc := full_count hs hS hP hPS
  have f13 : (fulls G S P).card ≤ 13 := by
    have := card_le_card (fulls_sub (G := G) (S := S) (P := P))
    rwa [card_sdiff_of_subset hPS, hS, hP] at this
  have dP : (star G P).card = D G P := rfl
  have sumI : ∀ I ⊆ fulls G S P, ∑ E ∈ star G P, (I ∩ E).card ≤ 6 * I.card := by
    intro I hI
    rw [sum_inter]
    calc ∑ v ∈ I, D G (insert v P) ≤ ∑ _v ∈ I, 6 :=
          sum_le_sum fun v hv => deg_le hs hS hP hPS (fulls_sub (hI hv))
      _ = 6 * I.card := by rw [sum_const, smul_eq_mul, mul_comm]
  -- a linear bound on each term, summed
  have sumle : ∀ (a : ℕ) (b : Finset V → ℕ) (c : ℕ),
      (∀ E ∈ star G P, c * m E ≤ a + b E) →
      c * ∑ E ∈ star G P, m E ≤ a * D G P + ∑ E ∈ star G P, b E := by
    intro a b c h
    rw [mul_sum]
    calc ∑ E ∈ star G P, c * m E ≤ ∑ E ∈ star G P, (a + b E) := sum_le_sum h
      _ = a * D G P + ∑ E ∈ star G P, b E := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, dP, mul_comm]
  have ob := fun I hI E hE => other_bound hs hS hP (E := E) hE (I := I) hI
  have il := fun I hI E hE => inter_le hs hP (E := E) hE (I := I) hI
  by_cases h21 : D G P ≤ 21
  · have := sumle 5 (fun _ => 0) 1 fun E hE => by
      have := ob ∅ (empty_subset _) E hE
      simp only [card_empty, empty_inter] at this
      simp only [hm]; omega
    simp only [sum_const_zero, one_mul, add_zero] at this
    have c1 : ((∑ E ∈ star G P, m E : ℕ) : ℤ) ≤ 5 * (D G P : ℤ) := by exact_mod_cast this
    have c2 : (D G P : ℤ) ≤ 21 := by exact_mod_cast h21
    have c3 : (1 : ℤ) ≤ D G P := by exact_mod_cast hd
    nlinarith
  have cases : D G P = 22 ∨ D G P = 23 ∨ D G P = 24 ∨ D G P = 25 ∨ D G P = 26 := by omega
  rcases cases with e | e | e | e | e
  · obtain ⟨I, hI, hk⟩ := exists_subset_card_eq (s := fulls G S P) (n := 1) (by omega)
    have := sumle 4 (fun E => (I ∩ E).card) 1 fun E hE => by
      have := ob I hI E hE; simp only [hm]; omega
    have := sumI I hI
    have c : (∑ E ∈ star G P, m E : ℕ) ≤ 94 := by omega
    have c' : ((∑ E ∈ star G P, m E : ℕ) : ℤ) ≤ 94 := by exact_mod_cast c
    rw [e]; push_cast; linarith
  · obtain ⟨I, hI, hk⟩ := exists_subset_card_eq (s := fulls G S P) (n := 4) (by omega)
    have := sumle 3 (fun E => (I ∩ E).card.choose 2) 1 fun E hE => by
      have h1 := ob I hI E hE; have h2 := il I hI E hE; simp only [hm]
      rcases (by omega : (I ∩ E).card = 0 ∨ (I ∩ E).card = 1 ∨ (I ∩ E).card = 2 ∨
          (I ∩ E).card = 3) with h | h | h | h <;> rw [h] at h1 ⊢ <;> simp [Nat.choose] <;> omega
    have := pair_pack hs hP hI
    rw [hk] at this
    have c : (∑ E ∈ star G P, m E : ℕ) ≤ 75 := by simp [Nat.choose] at this; omega
    have c' : ((∑ E ∈ star G P, m E : ℕ) : ℤ) ≤ 75 := by exact_mod_cast c
    rw [e]; push_cast; linarith
  · obtain ⟨I, hI, hk⟩ := exists_subset_card_eq (s := fulls G S P) (n := 7) (by omega)
    have := sumle 6 (fun E => (I ∩ E).card.choose 2) 3 fun E hE => by
      have h1 := ob I hI E hE; have h2 := il I hI E hE; simp only [hm]
      rcases (by omega : (I ∩ E).card = 0 ∨ (I ∩ E).card = 1 ∨ (I ∩ E).card = 2 ∨
          (I ∩ E).card = 3) with h | h | h | h <;> rw [h] at h1 ⊢ <;> simp [Nat.choose] <;> omega
    have := pair_pack hs hP hI
    rw [hk] at this
    have c : (∑ E ∈ star G P, m E : ℕ) ≤ 55 := by simp [Nat.choose] at this; omega
    have c' : ((∑ E ∈ star G P, m E : ℕ) : ℤ) ≤ 55 := by exact_mod_cast c
    rw [e]; push_cast; linarith
  · obtain ⟨I, hI, hk⟩ := exists_subset_card_eq (s := fulls G S P) (n := 10) (by omega)
    have := sumle 1 (fun _ => 0) 1 fun E hE => by
      have h1 := ob I hI E hE; have h2 := il I hI E hE; simp only [hm]; omega
    simp only [sum_const_zero, one_mul, add_zero] at this
    have c' : ((∑ E ∈ star G P, m E : ℕ) : ℤ) ≤ 25 := by exact_mod_cast (e ▸ this)
    rw [e]; push_cast; linarith
  · obtain ⟨I, hI, hk⟩ := exists_subset_card_eq (s := fulls G S P) (n := 13) (by omega)
    have := sumle 0 (fun _ => 0) 1 fun E hE => by
      have h1 := ob I hI E hE; have h2 := il I hI E hE; simp only [hm]; omega
    simp only [sum_const_zero, one_mul, add_zero, zero_mul] at this
    have c' : ((∑ E ∈ star G P, m E : ℕ) : ℤ) ≤ 0 := by exact_mod_cast this
    rw [e]; push_cast; linarith

end Pair

/-- Double counting of incidences between `k`-sets and edges. -/
theorem dcount (hs : Sys G S) (k : ℕ) (f : Finset V → Finset V → ℤ) :
    ∑ A ∈ S.powersetCard k, ∑ E ∈ star G A, f A E = ∑ E ∈ G, ∑ A ∈ E.powersetCard k, f A E := by
  unfold star
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun E hE => ?_
  rw [← sum_filter]
  congr 1
  ext A; simp only [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', h⟩
  · rintro ⟨h', h⟩; exact ⟨⟨h'.trans (hs.sub E hE), h⟩, h'⟩

/-- Complementation in a 5-set exchanges pairs and triples. -/
theorem compl23 {E : Finset V} (hE : E.card = 5) (g : Finset V → ℤ) :
    ∑ P ∈ E.powersetCard 2, g (E \ P) = ∑ T ∈ E.powersetCard 3, g T := by
  apply sum_nbij' (fun P => E \ P) (fun T => E \ T)
  · intro P hP
    rw [mem_powersetCard] at hP ⊢
    exact ⟨sdiff_subset, by rw [card_sdiff_of_subset hP.1, hE, hP.2]⟩
  · intro T hT
    rw [mem_powersetCard] at hT ⊢
    exact ⟨sdiff_subset, by rw [card_sdiff_of_subset hT.1, hE, hT.2]⟩
  · intro P hP; rw [mem_powersetCard] at hP
    exact Finset.sdiff_sdiff_eq_self hP.1
  · intro T hT; rw [mem_powersetCard] at hT
    exact Finset.sdiff_sdiff_eq_self hT.1
  · intro P _; rfl

theorem sumD (hs : Sys G S) (k : ℕ) :
    ∑ A ∈ S.powersetCard k, (D G A : ℤ) = G.card * (Nat.choose 5 k : ℤ) := by
  have : ∀ A ∈ S.powersetCard k, (D G A : ℤ) = ∑ _E ∈ star G A, (1 : ℤ) := by
    intro A _; unfold D; simp
  rw [sum_congr rfl this, dcount hs]
  have : ∀ E ∈ G, ∑ _A ∈ E.powersetCard k, (1 : ℤ) = (Nat.choose 5 k : ℤ) := by
    intro E hE; simp [card_powersetCard, hs.five E hE]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]

theorem sumUp (hs : Sys G S) :
    ∑ P ∈ S.powersetCard 2, Up G P
      = ∑ T ∈ S.powersetCard 3, (D G T : ℤ) * ((D G T : ℤ) - 1) := by
  unfold Up
  rw [dcount hs 2 (fun P E => (D G (E \ P) : ℤ) - 1)]
  have : ∀ E ∈ G, ∑ P ∈ E.powersetCard 2, ((D G (E \ P) : ℤ) - 1)
      = ∑ T ∈ E.powersetCard 3, ((D G T : ℤ) - 1) := fun E hE =>
    compl23 (hs.five E hE) (fun T => (D G T : ℤ) - 1)
  rw [sum_congr rfl this, ← dcount hs 3 (fun T _ => (D G T : ℤ) - 1)]
  refine sum_congr rfl fun T _ => ?_
  rw [sum_const, nsmul_eq_mul]; rfl

/-- **Joint degree variance at 15 points.** -/
theorem variance15 (hs : Sys G S) (hS : S.card = 15)
    (cov : ∀ P ∈ S.powersetCard 2, 1 ≤ D G P) :
    ∑ P ∈ S.powersetCard 2, ((D G P : ℤ) - 22) ^ 2
      + ∑ T ∈ S.powersetCard 3, ((D G T : ℤ) - 5) ^ 2 ≤ 60515 - 260 * (G.card : ℤ) := by
  have c1 : Nat.choose 15 2 = 105 := by norm_num [Nat.choose]
  have c2 : Nat.choose 15 3 = 455 := by norm_num [Nat.choose]
  have c3 : Nat.choose 5 2 = 10 := by norm_num [Nat.choose]
  have c4 : Nat.choose 5 3 = 10 := by norm_num [Nat.choose]
  have pb : ∀ P ∈ S.powersetCard 2,
      Up G P + ((D G P : ℤ) - 22) ^ 2 ≤ 94 - 17 * ((D G P : ℤ) - 22) := by
    intro P hP
    rw [mem_powersetCard] at hP
    exact pair_bound hs hS hP.2 hP.1 (cov P (mem_powersetCard.mpr hP))
  have sP := sum_le_sum pb
  rw [sum_add_distrib] at sP
  have r1 : ∑ P ∈ S.powersetCard 2, (94 - 17 * ((D G P : ℤ) - 22))
      = 105 * 94 - 17 * (∑ P ∈ S.powersetCard 2, (D G P : ℤ) - 105 * 22) := by
    simp only [mul_sub, sum_sub_distrib, ← mul_sum, sum_const, card_powersetCard, hS,
      nsmul_eq_mul, c1]
    norm_num
  have r2 : ∑ T ∈ S.powersetCard 3, ((D G T : ℤ) - 5) ^ 2
      = ∑ T ∈ S.powersetCard 3, (D G T : ℤ) * ((D G T : ℤ) - 1)
        - 9 * ∑ T ∈ S.powersetCard 3, (D G T : ℤ) + 455 * 25 := by
    have : ∀ T ∈ S.powersetCard 3, ((D G T : ℤ) - 5) ^ 2
        = (D G T : ℤ) * ((D G T : ℤ) - 1) - 9 * (D G T : ℤ) + 25 := fun T _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
      card_powersetCard, hS, c2]
    norm_num
  rw [r1, sumUp hs, sumD hs 2] at sP
  rw [r2, sumD hs 3]
  rw [c3] at sP; rw [c4]
  norm_num at sP ⊢
  linarith

section Max

open CancellativeFive.Weighted

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The edges inside the support of a minimal-support maximiser form an incidence system. -/
theorem sys_of_max {H : Finset (Finset W)} (hc : Canc H) {x : W → ℝ} (hx : IsCovMax H x) :
    Sys (inSupp H x) (supp x) := by
  have mem : ∀ E, E ∈ inSupp H x ↔ E ∈ H ∧ E ⊆ supp x := fun E => by
    unfold inSupp; exact mem_filter
  have cov : ∀ i ∈ supp x, ∀ j ∈ supp x, i ≠ j → ∃ G ∈ H, i ∈ G ∧ j ∈ G :=
    fun i hi j hj hij => IsCovMax.pair hx hij hi hj
  refine ⟨fun E hE => ((mem E).mp hE).2, fun E hE => hc.1 E ((mem E).mp hE).1, ?_, ?_⟩
  · intro E hE F hF h4
    exact four_unique hc cov ((mem E).mp hE).1 ((mem F).mp hF).1 ((mem E).mp hE).2
      ((mem F).mp hF).2 h4
  · intro A hA B hB C hC h
    exact hc.2 A ((mem A).mp hA).1 B ((mem B).mp hB).1 C ((mem C).mp hC).1 h

theorem cov_of_max {H : Finset (Finset W)} {x : W → ℝ} (hx : IsCovMax H x) :
    ∀ P ∈ (supp x).powersetCard 2, 1 ≤ D (inSupp H x) P := by
  intro P hP
  rw [mem_powersetCard] at hP
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp hP.2
  obtain ⟨E, hE, hES, hi, hj⟩ := pair_cover_cov hx hij (hP.1 (mem_insert_self _ _))
    (hP.1 (mem_insert_of_mem (mem_singleton_self _)))
  unfold D
  apply card_pos.mpr
  refine ⟨E, mem_star.mpr ⟨?_, ?_⟩⟩
  · unfold inSupp; exact mem_filter.mpr ⟨hE, hES⟩
  · intro k hk; rw [mem_insert, mem_singleton] at hk; rcases hk with rfl | rfl <;> assumption

/-- The 15-point variance bound at a minimal-support maximiser. -/
theorem variance15_max {H : Finset (Finset W)} (hc : Canc H) {x : W → ℝ} (hx : IsCovMax H x)
    (ht : (supp x).card = 15) :
    ∑ P ∈ (supp x).powersetCard 2, ((D (inSupp H x) P : ℤ) - 22) ^ 2
      + ∑ T ∈ (supp x).powersetCard 3, ((D (inSupp H x) T : ℤ) - 5) ^ 2
      ≤ 60515 - 260 * ((inSupp H x).card : ℤ) :=
  variance15 (sys_of_max hc hx) ht (cov_of_max hx)

end Max

end CancellativeFive.Incidence
