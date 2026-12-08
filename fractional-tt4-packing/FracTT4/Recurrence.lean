module

public import FracTT4.Exact

@[expose] public section

/-! LP duality in the needed direction, the deletion recurrence
`f(n) ≥ f(n-7) + 3(n-7)/4` from `Local8`, the main bound `nu4Star_ge_of_local8`, and the
charged recurrence for the exact values (`Charged8`, `*_of_charged`). -/

namespace FracTT4
open Finset
open scoped BigOperators Classical
noncomputable section

variable {n m : ℕ}

private theorem mem_arcs (T : Tournament n) (X : Finset (Fin n)) (p : Fin n × Fin n) :
    p ∈ arcsIn T X ↔ p.1 ∈ X ∧ p.2 ∈ X ∧ T.adj p.1 p.2 := by
  simp [arcsIn, and_assoc]

private theorem mem_copies (T : Tournament n) (Q : Finset (Fin n)) :
    Q ∈ tt4 T ↔ IsTT4 T Q := by
  simp [tt4]

private theorem arcs_nonempty {T : Tournament n} {Q : Finset (Fin n)} (h : Q ∈ tt4 T) :
    (arcsIn T Q).Nonempty := by
  have hq := ((mem_copies T Q).mp h).1
  obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp (show 1 < Q.card by omega)
  by_cases huv : T.adj u v
  · exact ⟨(u,v), (mem_arcs ..).mpr ⟨hu,hv,huv⟩⟩
  · exact ⟨(v,u), (mem_arcs ..).mpr ⟨hv,hu,(T.tour v u hne.symm).mpr huv⟩⟩

private theorem weight_le_one {T : Tournament n} {w} (hw : IsPacking T w)
    {Q} (hQ : Q ∈ tt4 T) : w Q ≤ 1 := by
  classical
  obtain ⟨e, he⟩ := arcs_nonempty hQ
  have he' : e ∈ arcsIn T univ := by
    have h := (mem_arcs ..).mp he
    exact (mem_arcs ..).mpr ⟨mem_univ _,mem_univ _,h.2.2⟩
  refine le_trans ?_ (hw.2 e he')
  unfold load
  exact (by simpa only [ite_eq_left he] using
    (single_le_sum (f := fun Q => if e ∈ arcsIn T Q then w Q else 0)
      (fun i _ => by split_ifs <;> first | exact hw.1 i | exact le_rfl) hQ))

private theorem zero_packing (T : Tournament n) : IsPacking T 0 := by
  classical
  simp [IsPacking, load]

private theorem packing_bdd (T : Tournament n) :
    BddAbove {x : ℝ | ∃ w, IsPacking T w ∧ value T w = x} := by
  refine ⟨(tt4 T).card, ?_⟩
  rintro x ⟨w, hw, rfl⟩
  simpa [value] using (sum_le_sum (g := fun _ => (1 : ℝ)) fun _ hQ => weight_le_one hw hQ)

private theorem packing_le (T : Tournament n) {w} (hw : IsPacking T w) :
    value T w ≤ nu4Star T := le_csSup (packing_bdd T) ⟨w, hw, rfl⟩

theorem nu4Star_nonneg (T : Tournament n) : 0 ≤ nu4Star T := by
  simpa [value] using packing_le T (zero_packing T)

theorem nu4Star_attained (T : Tournament n) : ∃ w, IsPacking T w ∧ value T w = nu4Star T := by
  classical
  let D := Set.Icc (0 : Finset (Fin n) → ℝ) 1 ∩ {w | IsPacking T w}
  have hc (e : Fin n × Fin n) : Continuous (fun w : Finset (Fin n) → ℝ => load T w e) := by
    unfold load
    apply continuous_finsetSum
    intro Q _
    by_cases h : e ∈ arcsIn T Q
    · simpa only [ite_eq_left h] using (continuous_apply Q : Continuous fun w : Finset (Fin n) → ℝ => w Q)
    · simp only [ite_eq_right h]; exact continuous_const
  have hd : IsCompact D := by
    apply IsCompact.inter_right isCompact_Icc
    have h : {w | IsPacking T w} =
        (⋂ Q : Finset (Fin n), {w | 0 ≤ w Q}) ∩ ⋂ e ∈ arcsIn T univ, {w | load T w e ≤ 1} := by
      ext w
      simp [IsPacking]
    rw [h]
    exact (isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply _)).inter
      (isClosed_iInter fun e => isClosed_iInter fun _ => isClosed_le (hc e) continuous_const)
  have he : value T '' D = {x | ∃ w, IsPacking T w ∧ value T w = x} := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw.2, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      let w' Q := if Q ∈ tt4 T then w Q else 0
      have hv : value T w' = value T w := sum_congr rfl fun Q hQ => ite_eq_left hQ
      have hl (e) : load T w' e = load T w e := by
        apply sum_congr rfl
        intro Q hQ
        simp [w', hQ]
      refine ⟨w', ⟨⟨fun Q => ?_, fun Q => ?_⟩, ⟨fun Q => ?_, ?_⟩⟩, hv⟩
      · change 0 ≤ w' Q
        by_cases hQ : Q ∈ tt4 T <;> simp [w', hQ, hw.1]
      · change w' Q ≤ 1
        by_cases hQ : Q ∈ tt4 T
        · simpa [w', hQ] using weight_le_one hw hQ
        · simp [w', hQ]
      · by_cases hQ : Q ∈ tt4 T <;> simp [w', hQ, hw.1]
      · intro e he
        rw [hl]; exact hw.2 e he
  have hv : Continuous (value T) := by unfold value; fun_prop
  have hne : (value T '' D).Nonempty := by
    rw [he]; exact ⟨_, 0, zero_packing T, rfl⟩
  have h := (hd.image hv).sSup_mem hne
  rw [he] at h
  exact h

theorem nu4Star_le_card (T : Tournament n) : nu4Star T ≤ (tt4 T).card := by
  obtain ⟨w, hw, hv⟩ := nu4Star_attained T
  rw [← hv]
  exact sum_le_sum (g := fun _ => (1 : ℝ)) (fun _ hQ => weight_le_one hw hQ) |>.trans_eq (by simp)

private lemma dual_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : StrongDual ℝ ((ι → ℝ) × ℝ)) (z : ι → ℝ) (c : ℝ) :
    f (z, c) = ∑ p, z p * f (Pi.single p 1, 0) + c * f (0, 1) := by
  have e : ((z, c) : (ι → ℝ) × ℝ) =
      ∑ p, z p • ((Pi.single p 1 : ι → ℝ), (0 : ℝ)) + c • ((0 : ι → ℝ), (1 : ℝ)) := by
    refine Prod.ext ?_ ?_
    · funext q
      simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  rw [e, map_add, map_sum]
  simp only [map_smul, smul_eq_mul]

private theorem single_box {α : Type*} [DecidableEq α] {R : ℝ} (hR : 0 ≤ R) (p q : α) :
    0 ≤ (Pi.single p R : α → ℝ) q ∧ (Pi.single p R : α → ℝ) q ≤ R := by
  by_cases h : q = p <;> simp [h, hR]

/-- If every cover costs at least `b`, there is a nonnegative packing of value at least `b`.
The box separation proof uses one copy generator and one slack generator per coordinate.
Shifting every separating arc coefficient by `ε` absorbs the error on each nonempty copy. -/
private theorem packing_of_cover_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : κ → Finset ι) (hne : ∀ q, (A q).Nonempty) (b : ℝ)
    (hcover : ∀ y : ι → ℝ, (∀ p, 0 ≤ y p) → (∀ q, 1 ≤ ∑ p ∈ A q, y p) → b ≤ ∑ p, y p) :
    ∃ w : κ → ℝ, (∀ q, 0 ≤ w q) ∧ (∀ p, (∑ q, if p ∈ A q then w q else 0) ≤ 1) ∧
      b ≤ ∑ q, w q := by
  classical
  by_cases hb : b ≤ 0
  · exact ⟨0, by simp, by simp, by simpa using hb⟩
  have hb' : 0 < b := lt_of_not_ge hb
  let W : Type _ := (κ → ℝ) × (ι → ℝ)
  let V : Type _ := (ι → ℝ) × ℝ
  let g : W → V := fun w => (fun p => (∑ q, if p ∈ A q then w.1 q else 0) + w.2 p, ∑ q, w.1 q)
  have glin : IsLinearMap ℝ g := by
    constructor
    · intro a c
      refine Prod.ext ?_ ?_
      · funext p
        simp only [g, W, V, Prod.fst_add, Prod.snd_add, Pi.add_apply]
        rw [add_add_add_comm, ← sum_add_distrib]
        congr 1
        exact sum_congr rfl fun q _ => by split_ifs <;> simp
      · simp [g, W, V, sum_add_distrib]
    · intro c a
      refine Prod.ext ?_ ?_
      · funext p
        simp only [g, W, V, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum]
        congr 1
        exact sum_congr rfl fun q _ => by split_ifs <;> simp
      · simp [g, W, V, mul_sum, smul_eq_mul]
  let gL : W →ₗ[ℝ] V := IsLinearMap.mk' g glin
  let R : ℝ := Fintype.card ι + 1
  have hR : 0 < R := by positivity
  let top : W := (fun _ => R, fun _ => R)
  let D := Set.Icc (0 : W) top
  let K := g '' D
  let t : V := (fun _ => 1, b)
  by_cases ht : t ∈ K
  · obtain ⟨w, ⟨hw, _⟩, hgw⟩ := ht
    refine ⟨w.1, hw.1, fun p => ?_, ?_⟩
    · have h := congrFun (congrArg Prod.fst hgw) p
      change (∑ q, if p ∈ A q then w.1 q else 0) + w.2 p = 1 at h
      have hs : 0 ≤ w.2 p := hw.2 p
      linarith
    · exact (congrArg Prod.snd hgw).ge
  · exfalso
    have hkc : IsCompact K := isCompact_Icc.image gL.continuous_of_finiteDimensional
    obtain ⟨f, c, hft, hf⟩ := geometric_hahn_banach_point_closed
      ((convex_Icc (0 : W) top).is_linear_image glin) hkc.isClosed ht
    let y (p : ι) := f (Pi.single p 1, 0)
    let μ := f (0, 1)
    have ev (z : ι → ℝ) (s : ℝ) : f (z, s) = ∑ p, z p * y p + s * μ := dual_eval f z s
    have sep (w : W) (hw : w ∈ D) : c < f (g w) := hf _ ⟨w, hw, rfl⟩
    have hc : c < 0 := by
      have h := sep 0 ⟨le_rfl, fun _ => hR.le, fun _ => hR.le⟩
      change c < f (gL 0) at h
      simpa only [map_zero] using h
    let ε := -c / R
    have heps : 0 < ε := div_pos (neg_pos.mpr hc) hR
    have hcR : c = -(R * ε) := by dsimp [ε]; field_simp
    have hy (p : ι) : -ε < y p := by
      have h := sep (0, Pi.single p R)
        ⟨⟨fun _ => le_rfl, fun q => (single_box hR.le p q).1⟩,
         ⟨fun _ => hR.le, fun q => (single_box hR.le p q).2⟩⟩
      have hg : g (0, Pi.single p R) = (Pi.single p R, 0) := by
        ext q <;> simp [g]
      rw [hg, ev, hcR] at h
      simp [Pi.single_apply, ite_mul] at h
      nlinarith
    have hA (q : κ) : -ε < (∑ p ∈ A q, y p) + μ := by
      have h := sep (Pi.single q R, 0)
        ⟨⟨fun k => (single_box hR.le q k).1, fun _ => le_rfl⟩,
         ⟨fun k => (show (Pi.single q R : κ → ℝ) k ≤ R from (single_box hR.le q k).2), fun _ => hR.le⟩⟩
      have hg : g (Pi.single q R, 0) = (fun p => if p ∈ A q then R else 0, R) := by
        refine Prod.ext ?_ ?_
        · funext p
          simp only [g, Pi.zero_apply, add_zero]
          rw [sum_eq_single q (fun k _ hk => by simp [Pi.single_apply, hk]) (by simp)]
          simp
        · simp [g, Pi.single_apply]
      rw [hg, ev, hcR] at h
      simp only [ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum] at h
      nlinarith
    let z p := y p + ε
    have hz (p) : 0 ≤ z p := by dsimp [z]; linarith [hy p]
    have htarget : (∑ p, z p) + b * μ < 0 := by
      change f ((fun _ => 1), b) < c at hft
      rw [ev, hcR] at hft
      simp [z, sum_add_distrib, R] at hft ⊢
      nlinarith
    have hsum : 0 ≤ ∑ p, z p := sum_nonneg fun p _ => hz p
    have hd : 0 < -μ := by
      by_contra! h
      linarith [mul_nonneg hb'.le (show 0 ≤ μ by linarith)]
    have hbc := hcover (fun p => z p / (-μ)) (fun p => div_nonneg (hz p) hd.le) (fun q => by
      rw [← sum_div, le_div_iff₀ hd, one_mul]
      have hcard : (1 : ℝ) ≤ (A q).card := by exact_mod_cast (hne q).card_pos
      simp only [z, sum_add_distrib, sum_const, nsmul_eq_mul]
      nlinarith [hA q])
    rw [← sum_div, le_div_iff₀ hd] at hbc
    linarith

/-- The form of finite LP duality needed for deletion. -/
theorem nu4Star_ge_of_cover_bound (T : Tournament n) (b : ℝ)
    (h : ∀ y, IsCover T y → b ≤ inside T y univ) : b ≤ nu4Star T := by
  classical
  obtain ⟨w, hw, hl, hv⟩ := packing_of_cover_bound
    (ι := Fin n × Fin n) (κ := ↑(tt4 T)) (fun q => arcsIn T q.val)
    (fun q => arcs_nonempty q.property) b (fun y hy ha =>
      (h y ⟨hy, fun Q hQ => ha ⟨Q, hQ⟩⟩).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => hy e)))
  let w' Q := if hQ : Q ∈ tt4 T then w ⟨Q, hQ⟩ else 0
  have hx : IsPacking T w' := by
    refine ⟨fun Q => ?_, fun e _ => ?_⟩
    · dsimp [w']; split_ifs with hQ
      · exact hw ⟨Q, hQ⟩
      · exact le_rfl
    · rw [load, ← sum_attach]
      refine (le_of_eq ?_).trans (hl e)
      apply sum_congr rfl
      intro q _
      by_cases h : e ∈ arcsIn T q.val <;> simp [h, w', q.property]
  refine le_trans ?_ (packing_le T hx)
  rw [value, ← sum_attach]
  simpa [w'] using hv

private theorem packing_le_cover (T : Tournament n) {y} (hy : IsCover T y) :
    nu4Star T ≤ inside T y univ := by
  classical
  obtain ⟨w, hw, hv⟩ := nu4Star_attained T
  rw [← hv]
  calc
    value T w ≤ ∑ Q ∈ tt4 T, w Q * ∑ e ∈ arcsIn T Q, y e := by
      exact sum_le_sum fun Q hQ => le_mul_of_one_le_right (hw.1 Q) (hy.2 Q hQ)
    _ = ∑ e ∈ arcsIn T univ, y e * load T w e := by
      unfold load
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun Q _ => ?_
      have ha : (arcsIn T univ).filter (· ∈ arcsIn T Q) = arcsIn T Q := by
        ext e
        simp only [mem_filter, mem_arcs, mem_univ, true_and]
        tauto
      -- Put the arc-membership test outside the product before applying the filter.
      simp only [mul_ite, mul_zero]
      rw [← sum_filter, ha]
      apply sum_congr rfl
      intro e _; ring
    _ ≤ inside T y univ := by
      exact sum_le_sum fun e he => mul_le_of_le_one_right (hy.1 e) (hw.2 e he)

private def restrict (T : Tournament n) (e : Fin m ↪ Fin n) : Tournament m where
  adj a b := T.adj (e a) (e b)
  irrefl a := T.irrefl (e a)
  tour a b h := T.tour (e a) (e b) (e.injective.ne h)

private theorem map_arcs (T : Tournament n) (e : Fin m ↪ Fin n) (Q : Finset (Fin m)) :
    (arcsIn (restrict T e) Q).map (e.prodMap e) = arcsIn T (Q.map e) := by
  classical
  ext p
  simp only [mem_map, mem_arcs]
  constructor
  · rintro ⟨a, ⟨ha, hb, h⟩, rfl⟩
    exact ⟨⟨a.1, ha, rfl⟩, ⟨a.2, hb, rfl⟩, h⟩
  · rintro ⟨⟨a, ha, ea⟩, ⟨b, hb, eb⟩, h⟩
    refine ⟨(a, b), ⟨ha, hb, ?_⟩, Prod.ext ea eb⟩
    change T.adj (e a) (e b)
    rwa [ea, eb]

private theorem restrict_inside (T : Tournament n) (e : Fin m ↪ Fin n) (y : Fin n × Fin n → ℝ)
    (Q : Finset (Fin m)) :
    inside (restrict T e) (y ∘ e.prodMap e) Q = inside T y (Q.map e) := by
  unfold inside
  rw [← map_arcs, sum_map]
  rfl

private theorem restrict_cover (T : Tournament n) (e : Fin m ↪ Fin n) {y} (hy : IsCover T y) :
    IsCover (restrict T e) (y ∘ e.prodMap e) := by
  refine ⟨fun p => hy.1 _, fun Q hQ => ?_⟩
  change 1 ≤ inside (restrict T e) (y ∘ e.prodMap e) Q
  rw [restrict_inside]
  apply hy.2
  rw [mem_copies] at hQ ⊢
  refine ⟨by simpa using hQ.1, ?_⟩
  intro a ha b hb c hc
  obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
  obtain ⟨b', hb', rfl⟩ := mem_map.mp hb
  obtain ⟨c', hc', rfl⟩ := mem_map.mp hc
  exact hQ.2 a' ha' b' hb' c' hc'

private theorem enumerate_set {X : Finset (Fin n)} {m : ℕ} (hX : X.card = m) :
    ∃ e : Fin m ↪ Fin n, univ.map e = X := by
  classical
  let eqv := (X.equivFinOfCardEq hX).symm
  let e := eqv.toEmbedding.trans (Function.Embedding.subtype (· ∈ X))
  refine ⟨e, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact (eqv i).property
  · intro hx
    exact mem_map.mpr ⟨eqv.symm ⟨x, hx⟩, mem_univ _, by simp [e]⟩

private def cross (T : Tournament n) (S : Finset (Fin n)) (v : Fin n) :
    Finset (Fin n × Fin n) := by
  classical
  exact (arcsIn T (insert v S)).filter (fun p => p.1 = v ∨ p.2 = v)

private theorem cross_mem {T : Tournament n} {S : Finset (Fin n)} {v : Fin n} {p : Fin n × Fin n} :
    p ∈ cross T S v ↔ T.adj p.1 p.2 ∧
      ((p.1 = v ∧ p.2 ∈ S) ∨ (p.2 = v ∧ p.1 ∈ S)) := by
  classical
  simp only [cross, mem_filter, mem_arcs, mem_insert]
  by_cases h₁ : p.1 = v <;> by_cases h₂ : p.2 = v
  · have hn : ¬ T.adj p.1 p.2 := (h₁.trans h₂.symm) ▸ T.irrefl p.1
    simp [hn]
  all_goals simp [h₁, h₂, and_comm]

private theorem local_cross (h8 : Local8) (T : Tournament n) {y} (hy : IsCover T y)
    {S : Finset (Fin n)} (hS : S.card = 7)
    (hmin : ∀ X : Finset (Fin n), X.card = 7 → inside T y S ≤ inside T y X)
    {v : Fin n} (hv : v ∉ S) : (3 / 4 : ℝ) ≤ ∑ p ∈ cross T S v, y p := by
  classical
  obtain ⟨e, he⟩ := enumerate_set (m := 8) (X := insert v S) (by simp [card_insert_of_notMem hv, hS])
  obtain ⟨i, _, hi⟩ := mem_map.mp (show v ∈ univ.map e by simp [he])
  have hm (j : Fin 8) : (univ.erase j).map e = (insert v S).erase (e j) := by
    rw [map_erase, he]
  have key := h8 (restrict T e) (y ∘ e.prodMap e) i (restrict_cover T e hy) (fun j => by
    rw [restrict_inside, restrict_inside, hm, hm, hi, erase_insert hv]
    apply hmin
    rw [← hm]
    simp [card_erase_of_mem])
  unfold link at key
  have he' : ((arcsIn (restrict T e) univ).filter (fun p => p.1 = i ∨ p.2 = i)).map (e.prodMap e)
      = cross T S v := by
    unfold cross
    rw [← he, ← map_arcs, filter_map]
    congr 1
    ext p
    simp [← hi, e.injective.eq_iff]
  rwa [← he', sum_map]

private theorem cross_sum_le (T : Tournament n) {y} (hy : IsCover T y) (S : Finset (Fin n)) :
    inside T y Sᶜ + (∑ v ∈ Sᶜ, ∑ p ∈ cross T S v, y p) ≤ inside T y univ := by
  classical
  let A := arcsIn T Sᶜ
  let R := Sᶜ
  let C := R.biUnion (cross T S)
  have hC (v w : Fin n) (hv : v ∈ R) (hw : w ∈ R) (hvw : v ≠ w) :
      Disjoint (cross T S v) (cross T S w) := by
    rw [disjoint_left]
    have hv' : v ∉ S := mem_compl.mp hv
    have hw' : w ∉ S := mem_compl.mp hw
    intro p hp hq
    have hp' := cross_mem.mp hp
    have hq' := cross_mem.mp hq
    grind
  have hdis : Disjoint A C := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨v, hv, hk⟩ := mem_biUnion.mp hq
    have h := (mem_arcs T R p).mp hp
    have h₁ := mem_compl.mp h.1
    have h₂ := mem_compl.mp h.2.1
    exact (cross_mem.mp hk).2.elim (fun hh => h₂ hh.2) (fun hh => h₁ hh.2)
  have hsub : A ∪ C ⊆ arcsIn T univ := by
    intro p hp
    apply (mem_arcs ..).mpr
    refine ⟨mem_univ _, mem_univ _, ?_⟩
    rcases mem_union.mp hp with hp | hp
    · exact ((mem_arcs ..).mp hp).2.2
    · obtain ⟨_, _, hp⟩ := mem_biUnion.mp hp
      exact (cross_mem.mp hp).1
  have h := sum_le_sum_of_subset_of_nonneg (f := y) hsub (fun p _ _ => hy.1 p)
  rw [sum_union hdis] at h
  unfold C at h
  rw [sum_biUnion (fun v hv w hw hvw => hC v w hv hw hvw)] at h
  exact h

private theorem delete_seven (h8 : Local8) (k : ℕ) (T : Tournament (k + 7))
    (b : ℝ) (hbelow : ∀ U : Tournament k, b ≤ nu4Star U) :
    b + (3 / 4 : ℝ) * k ≤ nu4Star T := by
  classical
  apply nu4Star_ge_of_cover_bound
  intro y hy
  let sets := (univ : Finset (Fin (k + 7))).powersetCard 7
  have hsets : sets.Nonempty := by
    apply powersetCard_nonempty.mpr
    simp
  obtain ⟨S, hS, hmin⟩ := sets.exists_min_image (inside T y) hsets
  have hs : S.card = 7 := (mem_powersetCard.mp hS).2
  have hr : Sᶜ.card = k := by rw [card_compl, Fintype.card_fin, hs]; omega
  obtain ⟨e, he⟩ := enumerate_set hr
  have hleft : b ≤ inside T y Sᶜ := by
    rw [← he, ← restrict_inside]
    exact (hbelow _).trans (packing_le_cover _ (restrict_cover T e hy))
  have hright : (3 / 4 : ℝ) * k ≤ ∑ v ∈ Sᶜ, ∑ p ∈ cross T S v, y p := by
    calc
      _ = ∑ _v ∈ Sᶜ, (3 / 4 : ℝ) := by simp [hr, mul_comm]
      _ ≤ _ := sum_le_sum fun v hv => local_cross h8 T hy hs
        (fun X hX => hmin X (mem_powersetCard.mpr ⟨subset_univ _, hX⟩)) (mem_compl.mp hv)
  exact (add_le_add hleft hright).trans (cross_sum_le T hy S)

/-- Deleting a minimum-inside seven-set charges at least `3/4` per remaining vertex. -/
theorem f_delete_seven (h8 : Local8) (k : ℕ) :
    f k + (3 / 4 : ℝ) * k ≤ f (k + 7) := by
  let : Nonempty (Tournament (k + 7)) :=
    ⟨⟨(· < ·), lt_irrefl, fun u v huv => ⟨fun h => not_lt_of_ge h.le,
      fun h => lt_of_le_of_ne (le_of_not_gt h) huv⟩⟩⟩
  apply le_ciInf
  intro T
  apply delete_seven h8 k T
  intro U
  exact ciInf_le (⟨0, by rintro _ ⟨V, rfl⟩; exact nu4Star_nonneg V⟩ :
    BddBelow (Set.range (nu4Star (n := k)))) U

private theorem part_sum (n : ℕ) : (∑ i : Fin 7, part n i) = n := by
  classical
  simp only [part, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h : (∑ i : Fin 7, if (i : ℕ) < n % 7 then 1 else 0) = n % 7 := by
    rw [← sum_filter]
    simp [Fin.card_filter_val_lt, Nat.min_eq_right (show n % 7 ≤ 7 by omega)]
  rw [h]
  omega

private theorem part_step (n : ℕ) (i : Fin 7) : part (n + 7) i = part n i + 1 := by
  have h : (n + 7) % 7 = n % 7 := by omega
  have h' : (n + 7) / 7 = n / 7 + 1 := by omega
  simp only [part, h, h']
  omega

private theorem turan_step (n : ℕ) : turan7 (n + 7) = turan7 n + 6 * n + 21 := by
  have he (p : Fin 7 → ℕ) :
      (∑ i : Fin 7, ∑ j : Fin 7, if i < j then (p i + 1) * (p j + 1) else 0) =
      (∑ i : Fin 7, ∑ j : Fin 7, if i < j then p i * p j else 0) + 6 * (∑ i, p i) + 21 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [Fin.lt_def, Fin.val_succ]; ring
  simpa [turan7, part_step, part_sum] using he (part n)

private theorem choose_step (n : ℕ) : (n + 7).choose 2 = n.choose 2 + 7 * n + 21 := by
  have h (m : ℕ) : (m + 1).choose 2 = m.choose 2 + m := by
    rw [Nat.choose_succ_succ]; simp [add_comm]
  have := h n
  have := h (n + 1)
  have := h (n + 2)
  have := h (n + 3)
  have := h (n + 4)
  have := h (n + 5)
  have := h (n + 6)
  norm_num [Nat.add_assoc] at *
  omega

/-- The main bound, conditional only on the public eight-vertex lemma. -/
theorem nu4Star_ge_of_local8 (local8 : Local8) (T : Tournament n) :
    (3 / 4 : ℝ) * ((n.choose 2 : ℝ) - turan7 n) ≤ nu4Star T := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 7
    · have hz : n.choose 2 = turan7 n := by interval_cases n <;> decide
      simpa [hz] using nu4Star_nonneg T
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
      have h := delete_seven local8 k T _ (fun U => ih k (by omega) U)
      rw [choose_step, turan_step]
      push_cast
      linarith


end
end FracTT4


namespace FracTT4
open Finset
noncomputable section
open scoped Classical

/-- The charged local statement that the exported duals are intended to prove. -/
def Charged8 : Prop :=
  ∀ (T : Tournament 8) (y : Fin 8 × Fin 8 → ℝ) (v : Fin 8), IsCover T y →
    (∀ u, inside T y (univ.erase v) ≤ inside T y (univ.erase u)) →
    9 * link T y v + inside T y (univ.erase v) ≥ 9

private theorem charged_cross (h8 : Charged8) {n : ℕ} (T : Tournament n) {y}
    (hy : IsCover T y) {S : Finset (Fin n)} (hs : S.card = 7)
    (hmin : ∀ X : Finset (Fin n), X.card = 7 → inside T y S ≤ inside T y X)
    {v : Fin n} (hv : v ∉ S) : 9 ≤ 9 * (∑ p ∈ cross T S v, y p) + inside T y S := by
  obtain ⟨e, he⟩ := enumerate_set (m := 8) (X := insert v S) (by simp [card_insert_of_notMem hv, hs])
  obtain ⟨i, _, hi⟩ := mem_map.mp (show v ∈ univ.map e by simp [he])
  have hm (j : Fin 8) : (univ.erase j).map e = (insert v S).erase (e j) := by
    rw [map_erase, he]
  have key := h8 (restrict T e) (y ∘ e.prodMap e) i (restrict_cover T e hy) (fun j => by
    rw [restrict_inside, restrict_inside, hm, hm, hi, erase_insert hv]
    apply hmin
    rw [← hm]
    simp [card_erase_of_mem])
  rw [restrict_inside, hm, hi, erase_insert hv] at key
  unfold link at key
  have he' : ((arcsIn (restrict T e) univ).filter (fun p => p.1 = i ∨ p.2 = i)).map (e.prodMap e)
      = cross T S v := by
    unfold cross
    rw [← he, ← map_arcs, filter_map]
    congr 1
    ext p
    simp [← hi, e.injective.eq_iff]
  rwa [← he', sum_map]

private theorem charged_split {n : ℕ} (T : Tournament n) {y} (hy : IsCover T y)
    (S : Finset (Fin n)) : inside T y Sᶜ + (inside T y S + ∑ v ∈ Sᶜ, ∑ p ∈ cross T S v, y p)
      ≤ inside T y univ := by
  let R := Sᶜ
  let A := arcsIn T R
  let B := arcsIn T S
  let C := R.biUnion (cross T S)
  have hC (v w : Fin n) (hv : v ∈ R) (hw : w ∈ R) (hvw : v ≠ w) :
      Disjoint (cross T S v) (cross T S w) := by
    rw [disjoint_left]
    have hv' : v ∉ S := mem_compl.mp hv
    have hw' : w ∉ S := mem_compl.mp hw
    intro p hp hq
    have hp' := cross_mem.mp hp
    have hq' := cross_mem.mp hq
    grind
  have hBC : Disjoint B C := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨v, hv, hk⟩ := mem_biUnion.mp hq
    have hn : v ∉ S := mem_compl.mp hv
    obtain ⟨ha, hb, _⟩ := (mem_arcs T S p).mp hp
    rcases (cross_mem.mp hk).2 with h | h
    · exact hn (h.1 ▸ ha)
    · exact hn (h.1 ▸ hb)
  have hAB : Disjoint A (B ∪ C) := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨ha, hb, _⟩ := (mem_arcs T R p).mp hp
    rcases mem_union.mp hq with h | h
    · exact (mem_compl.mp ha) ((mem_arcs T S p).mp h).1
    · obtain ⟨v, _, hk⟩ := mem_biUnion.mp h
      exact (cross_mem.mp hk).2.elim (fun hh => (mem_compl.mp hb) hh.2)
        (fun hh => (mem_compl.mp ha) hh.2)
  have hsub : A ∪ (B ∪ C) ⊆ arcsIn T univ := by
    intro p hp
    apply (mem_arcs ..).mpr
    refine ⟨mem_univ _, mem_univ _, ?_⟩
    rcases mem_union.mp hp with ha | hb
    · exact ((mem_arcs ..).mp ha).2.2
    rcases mem_union.mp hb with hb | hc
    · exact ((mem_arcs ..).mp hb).2.2
    · obtain ⟨_, _, hc⟩ := mem_biUnion.mp hc
      exact (cross_mem.mp hc).1
  have z := sum_le_sum_of_subset_of_nonneg (f := y) hsub (fun p _ _ => hy.1 p)
  rw [sum_union hAB, sum_union hBC] at z
  unfold C at z
  rw [sum_biUnion (fun v hv w hw hvw => hC v w hv hw hvw)] at z
  exact z

private theorem charged_delete (h8 : Charged8) (k : ℕ) (hk : k ≤ 9) (T : Tournament (k + 7))
    (b : ℝ) (hbelow : ∀ U : Tournament k, b ≤ nu4Star U) : b + k ≤ nu4Star T := by
  apply nu4Star_ge_of_cover_bound
  intro y hy
  let sets := (univ : Finset (Fin (k + 7))).powersetCard 7
  have hsets : sets.Nonempty := by
    apply powersetCard_nonempty.mpr
    simp
  obtain ⟨S, hS, hmin⟩ := sets.exists_min_image (inside T y) hsets
  have hs : S.card = 7 := (mem_powersetCard.mp hS).2
  have hr : Sᶜ.card = k := by rw [card_compl, Fintype.card_fin, hs]; omega
  obtain ⟨e, he⟩ := enumerate_set hr
  have hleft : b ≤ inside T y Sᶜ := by
    rw [← he, ← restrict_inside]
    exact (hbelow _).trans (packing_le_cover _ (restrict_cover T e hy))
  have hnn : 0 ≤ inside T y S := sum_nonneg (fun p _ => hy.1 p)
  have hmul : (k : ℝ) * inside T y S ≤ 9 * inside T y S :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hnn
  have hsum : (∑ _v ∈ Sᶜ, (9 : ℝ)) ≤
      ∑ v ∈ Sᶜ, (9 * (∑ p ∈ cross T S v, y p) + inside T y S) :=
    sum_le_sum fun v hv => charged_cross h8 T hy hs
      (fun X hX => hmin X (mem_powersetCard.mpr ⟨subset_univ _, hX⟩)) (mem_compl.mp hv)
  simp only [sum_add_distrib, ← mul_sum, sum_const, hr, nsmul_eq_mul] at hsum
  have hright : (k : ℝ) ≤ inside T y S + ∑ v ∈ Sᶜ, ∑ p ∈ cross T S v, y p := by
    linarith
  exact (add_le_add hleft hright).trans (charged_split T hy S)

theorem nu4Star_ge_exact_of_charged {n : ℕ} (h8 : Charged8) (hn : n ≤ 16) (T : Tournament n) :
    (n.choose 2 : ℝ) - turan7 n ≤ nu4Star T := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 7
    · have hz : n.choose 2 = turan7 n := by interval_cases n <;> decide +kernel
      simpa [hz] using nu4Star_nonneg T
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
      have step := charged_delete h8 k (by omega) T _ (fun U => ih k (by omega) (by omega) U)
      rw [choose_step, turan_step]
      push_cast
      linarith

theorem nu4Star_exact_attained_of_charged {n : ℕ} (h8 : Charged8) (hn : n ≤ 16) :
    ∃ T : Tournament n, nu4Star T = (n.choose 2 : ℝ) - turan7 n := by
  obtain ⟨T, hT⟩ := Exact.upper_exact hn
  exact ⟨T, le_antisymm hT (nu4Star_ge_exact_of_charged h8 hn T)⟩

theorem f_exact_of_charged {n : ℕ} (h8 : Charged8) (hn : n ≤ 16) :
    f n = (n.choose 2 : ℝ) - turan7 n := by
  obtain ⟨T, hT⟩ := nu4Star_exact_attained_of_charged h8 hn
  have : Nonempty (Tournament n) := ⟨T⟩
  have hl := nu4Star_ge_exact_of_charged h8 hn
  unfold f
  exact le_antisymm (hT ▸ ciInf_le ⟨_, by rintro _ ⟨U, rfl⟩; exact hl U⟩ T) (le_ciInf hl)

end
end FracTT4
