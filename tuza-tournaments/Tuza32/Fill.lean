module

public import Tuza32.FillTD
public import Tuza32.Schedule
public import Tuza32.Witness
public import Tuza32.N64

@[expose] public section

/-!
# The filled designs `F(n)` for every even `n` from the class start

Paper: tuza32-w11-opus-lower/RESULT.md §2, §4 with tuza32-w12-sol-read/REVIEW.md. `FillTD.lean`
glues the pieces into a triangle decomposition of `fGraph n`; here:

* the u-condition of the union (from the fillers' u-condition; GDD triangles avoid `u`);
* the type counts: filler `D_{s+2}` + `t` copies of `D_14` + the GDD part. A GDD triangle with a
  point `p` of the hole `S` has the type `keyL s p` of that label, the others are `(1,1,1)`;
  every `S` point lies in `6t` GDD triangles (`2·#{b ∋ p} = deg p = 12t`) and the GDD has
  `24t² + 4ts − 24t` triangles (`6|B| = Σ deg`). `classCheck r` checks per class that these
  add up to `table r` for every type;
* `fdesign`: `FSpec n` for every even `n ≥ classStart (n % 12)`.
-/

namespace Tuza32.Fill

open Tuza32 Tuza32.Spec Tuza32.Designs Finset

set_option linter.unusedSectionVars false

/-! ## Double counting -/

section Count

variable {α : Type*} [Fintype α] [DecidableEq α]

instance gddDec {ι : Type*} [DecidableEq ι] (g : α → ι) : DecidableRel (gdd g).Adj :=
  fun x y => inferInstanceAs (Decidable (g x ≠ g y))

/-- In a triangle decomposition, `p` lies in half as many blocks as it has neighbours. -/
theorem two_mul_star {G : SimpleGraph α} [DecidableRel G.Adj] {B : Finset (Finset α)}
    (h : IsTriangleDecomposition G B) (p : α) :
    2 * (B.filter (p ∈ ·)).card = (G.neighborFinset p).card := by
  have hN : G.neighborFinset p = (B.filter (p ∈ ·)).biUnion (fun b => b.erase p) := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, mem_biUnion, mem_filter, mem_erase]
    constructor
    · intro hy
      obtain ⟨b, ⟨hb, hp, hyb⟩, -⟩ := h.2 p y hy
      exact ⟨b, ⟨hb, hp⟩, (G.ne_of_adj hy).symm, hyb⟩
    · rintro ⟨b, ⟨hb, hp⟩, hyp, hyb⟩
      exact (h.1 b hb).2 p hp y hyb (Ne.symm hyp)
  rw [hN, card_biUnion]
  · rw [sum_congr rfl (fun b hb => by
      rw [card_erase_of_mem (mem_filter.1 hb).2, (h.1 b (mem_filter.1 hb).1).1]),
      sum_const, smul_eq_mul]
    omega
  · intro b hb b' hb' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy hy'
    rw [mem_erase] at hy hy'
    have hb1 := mem_filter.1 (Finset.mem_coe.1 hb)
    have hb2 := mem_filter.1 (Finset.mem_coe.1 hb')
    have hadj : G.Adj p y := (h.1 b hb1.1).2 p hb1.2 y hy.2 (Ne.symm hy.1)
    obtain ⟨c, -, hu⟩ := h.2 p y hadj
    exact hne ((hu b ⟨hb1.1, hb1.2, hy.2⟩).trans (hu b' ⟨hb2.1, hb2.2, hy'.2⟩).symm)

theorem sum_star {B : Finset (Finset α)} (h3 : ∀ b ∈ B, b.card = 3) :
    ∑ p, (B.filter (p ∈ ·)).card = 3 * B.card := by
  calc ∑ p, (B.filter (p ∈ ·)).card = ∑ p, ∑ b ∈ B, (if p ∈ b then 1 else 0) := by
        simp only [card_filter]
    _ = ∑ b ∈ B, ∑ p, (if p ∈ b then 1 else 0) := sum_comm
    _ = ∑ b ∈ B, 3 := sum_congr rfl (fun b hb => by
        rw [← h3 b hb, ← card_filter]; congr 1; ext; simp)
    _ = 3 * B.card := by rw [sum_const, smul_eq_mul, mul_comm]

theorem sum_swap (B : Finset (Finset α)) (P : α → Prop) [DecidablePred P] (f : α → ℤ) :
    ∑ b ∈ B, ∑ p ∈ b.filter P, f p =
      ∑ p ∈ univ.filter P, f p * ((B.filter (p ∈ ·)).card : ℤ) := by
  calc ∑ b ∈ B, ∑ p ∈ b.filter P, f p
      = ∑ b ∈ B, ∑ p ∈ univ.filter P, (if p ∈ b then f p else 0) := by
        refine sum_congr rfl (fun b _ => ?_)
        rw [← sum_filter]
        congr 1
        ext p; simp [and_comm]
    _ = ∑ p ∈ univ.filter P, ∑ b ∈ B, (if p ∈ b then f p else 0) := sum_comm
    _ = _ := by
        refine sum_congr rfl (fun p _ => ?_)
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

end Count

theorem card_fin_range {N lo hi : ℕ} (h : hi ≤ N) :
    (univ.filter (fun q : Fin N => lo ≤ q.val ∧ q.val < hi)).card = hi - lo := by
  rw [← Nat.card_Ico lo hi]
  apply card_bij (fun q _ => q.val)
  · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq; simp [hq.1, hq.2]
  · intro a _ b _ e; exact Fin.ext e
  · intro v hv
    simp only [Finset.mem_Ico] at hv
    exact ⟨⟨v, by omega⟩, by simp [hv.1, hv.2], rfl⟩

variable {t s n : ℕ}

theorem gdd_deg (p : Fin (12 * t + s)) :
    ((gdd (grp12 t)).neighborFinset p).card = if p.val < 12 * t then 12 * t + s - 12 else 12 * t := by
  rw [SimpleGraph.neighborFinset_eq_filter]
  have hp := p.isLt
  have key : ∀ lo hi, hi ≤ 12 * t + s → lo ≤ hi → (∀ q : Fin (12 * t + s),
      (gdd (grp12 t)).Adj p q ↔ ¬ (lo ≤ q.val ∧ q.val < hi)) →
      (univ.filter ((gdd (grp12 t)).Adj p)).card = 12 * t + s - (hi - lo) := by
    intro lo hi hhi hlh H
    rw [Finset.filter_congr (fun q _ => H q)]
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (12 * t + s))))
      (fun q : Fin (12 * t + s) => lo ≤ q.val ∧ q.val < hi)
    rw [card_fin_range hhi, card_univ, Fintype.card_fin] at this
    omega
  split_ifs with h1
  · refine (key (12 * (p.val / 12)) (12 * (p.val / 12) + 12) (by omega) (by omega) (fun q => ?_)).trans
      (by omega)
    have := q.isLt
    rw [gdd_adj, grp12_eq, grp12_eq]
    split_ifs <;> omega
  · refine (key (12 * t) (12 * t + s) le_rfl (by omega) (fun q => ?_)).trans (by omega)
    have := q.isLt
    rw [gdd_adj, grp12_eq, grp12_eq]
    split_ifs <;> omega

theorem card_gdd (ht : 1 ≤ t) {B0 : Finset (Finset (Fin (12 * t + s)))}
    (hG : IsTriangleDecomposition (gdd (grp12 t)) B0) :
    (B0.card : ℤ) = 24 * t ^ 2 + 4 * t * s - 24 * t := by
  have h3 := sum_star (B := B0) (fun b hb => (hG.1 b hb).1)
  have h2 : 2 * ∑ p, (B0.filter (p ∈ ·)).card =
      ∑ p : Fin (12 * t + s), (if p.val < 12 * t then 12 * t + s - 12 else 12 * t) := by
    rw [mul_sum]
    exact sum_congr rfl (fun p _ => by rw [two_mul_star hG p, gdd_deg])
  have c1 : (univ.filter (fun p : Fin (12 * t + s) => p.val < 12 * t)).card = 12 * t := by
    have e : univ.filter (fun p : Fin (12 * t + s) => p.val < 12 * t) =
        univ.filter (fun p : Fin (12 * t + s) => 0 ≤ p.val ∧ p.val < 12 * t) := by
      ext p; simp
    rw [e, card_fin_range (by omega)]
    omega
  have c2 : (univ.filter (fun p : Fin (12 * t + s) => ¬ p.val < 12 * t)).card = s := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (12 * t + s))))
      (fun p : Fin (12 * t + s) => p.val < 12 * t)
    rw [c1, card_univ, Fintype.card_fin] at this
    omega
  rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, c1, c2, h3] at h2
  have e3 : 12 * t * (12 * t + s - 12) + 12 * t * 12 = 12 * t * (12 * t + s) := by
    rw [← Nat.mul_add]; congr 1; omega
  have h4 : 6 * B0.card + 144 * t = 12 * t * (12 * t + s) + s * (12 * t) := by omega
  have h5 : (6 * B0.card + 144 * t : ℤ) = 12 * t * (12 * t + s) + s * (12 * t) := by
    exact_mod_cast h4
  have h6 : (6 : ℤ) * B0.card = 6 * (24 * t ^ 2 + 4 * t * s - 24 * t) := by
    linear_combination h5
  exact mul_left_cancel₀ (by norm_num : (6 : ℤ) ≠ 0) h6

/-! ## Types of the pieces -/

/-- The type of a GDD triangle through the `S` label `v`. -/
def keyL (s v : ℕ) : Key :=
  if pidx v < nSpec (s + 2) then K [pidx v] false [1, 1] else K [] false [1, 1, 1]

/-- Number of `S` labels of type `k`. -/
def cntS (s : ℕ) (k : Key) : ℕ := ((range s).filter (fun i => keyL s (i + 2) = k)).card

theorem ttype_S (h : n = 12 * t + s + 2) (hs : SOK s) (b : Finset (Fin (s + 2))) :
    ttype n (b.map (eS t s n h)) = ttype (s + 2) b := by
  unfold ttype
  rw [tkey_eq h hs, Finset.map_val, Multiset.map_map]
  rfl

theorem dd_map {L : Multiset ℕ} {f : ℕ → ℕ} (hf : Function.Injective f) :
    (L.map f).dedup.map (fun j => (L.map f).count j) = L.dedup.map (fun j => L.count j) := by
  rw [Multiset.dedup_map_of_injective hf, Multiset.map_map]
  congr 1
  funext j
  exact Multiset.count_map_eq_count' f L hf j

theorem ttype_D (h : n = 12 * t + s + 2) (hs : SOK s) (g : Fin t) (b : Finset (Fin 14)) :
    ttype n (b.map (eD t s n h g)) = ttype 14 b := by
  have hsp := hs.sp; have hdp := hs.dp; have hev := hs.even; have hg := g.isLt
  have hX := nSpec_eq h hs
  have h14 : nSpec 14 = 0 := by decide
  unfold ttype
  rw [Finset.map_val, Multiset.map_map]
  set ms := b.val.map Fin.val with hms
  have hlt : ∀ v ∈ ms, v < 14 := by
    intro v hv; obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hv; exact x.isLt
  have hcomp : b.val.map (Fin.val ∘ (eD t s n h g)) = ms.map (dv s g.val) := by
    rw [hms, Multiset.map_map]; rfl
  rw [hcomp]
  have l : Multiset.filter (fun v => 2 ≤ v ∧ pidx v < nSpec 14) ms = 0 :=
    Multiset.filter_eq_nil.2 (fun v _ hv => by rw [h14] at hv; omega)
  have r : Multiset.filter (fun v => 2 ≤ v ∧ pidx v < nSpec n) (ms.map (dv s g.val)) = 0 :=
    Multiset.filter_eq_nil.2 (fun v hv hv' => by
      obtain ⟨w, -, rfl⟩ := Multiset.mem_map.1 hv
      rw [hX] at hv'; unfold dv pidx at hv'; split_ifs at hv' <;> omega)
  have hu : (1 ∈ ms.map (dv s g.val)) ↔ 1 ∈ ms := by
    rw [Multiset.mem_map]
    constructor
    · rintro ⟨w, hw, e⟩
      have : w = 1 := by unfold dv at e; split_ifs at e <;> omega
      rwa [← this]
    · intro h1; exact ⟨1, h1, by unfold dv; simp⟩
  have e1 : Multiset.filter (fun v => 2 ≤ v ∧ nSpec n ≤ pidx v) (ms.map (dv s g.val)) =
      (Multiset.filter (fun v => 2 ≤ v ∧ nSpec 14 ≤ pidx v) ms).map (dv s g.val) := by
    rw [Multiset.filter_map]
    congr 1
    apply Multiset.filter_congr
    intro v hv
    have := hlt v hv
    simp only [Function.comp_apply, h14, hX]
    unfold dv pidx; split_ifs <;> omega
  have hf : (Multiset.filter (fun v => 2 ≤ v ∧ nSpec n ≤ pidx v) (ms.map (dv s g.val))).map (cid n)
      = ((Multiset.filter (fun v => 2 ≤ v ∧ nSpec 14 ≤ pidx v) ms).map (cid 14)).map
          (· + ((s - 2 * nSpec (s + 2)) / 4 + 3 * g.val)) := by
    rw [e1, Multiset.map_map, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro v hv
    have hv2 := (Multiset.mem_filter.1 hv).2.1
    have hv14 := hlt v (Multiset.mem_filter.1 hv).1
    show cid n (dv s g.val v) = cid 14 v + ((s - 2 * nSpec (s + 2)) / 4 + 3 * g.val)
    have e2 : dv s g.val v = s + 12 * g.val + v := by unfold dv; rw [if_neg (by omega)]
    rw [e2, cid_dip h hs (by omega) (by unfold pidx; omega), cid14 hv2]
    omega
  unfold tkey
  simp only []
  rw [l, r, decide_eq_decide.2 hu, hf, dd_map (fun a b e => by simpa using e)]

theorem ttype_G_aux (h : n = 12 * t + s + 2) (hs : SOK s) (b : Finset (Fin (12 * t + s))) :
    ttype n (b.map (eG t s n h)) = tkey n (b.image (fun p => gv t s p.val)).val := by
  unfold ttype
  rw [Finset.map_val, Multiset.map_map, Finset.image_val_of_injOn]
  · rfl
  · intro p _ q _ e
    have e' : gv t s p.val = gv t s q.val := e
    have := p.isLt; have := q.isLt
    unfold gv at e'
    apply Fin.ext
    split_ifs at e' <;> omega

/-- `tkey` of a set of labels whose dipole labels lie in different clusters. -/
theorem tkey_finset {m : ℕ} (c : Finset ℕ) (h2 : ∀ v ∈ c, 2 ≤ v)
    (hinj : ∀ v ∈ c, ∀ w ∈ c, nSpec m ≤ pidx v → nSpec m ≤ pidx w → cid m v = cid m w → v = w) :
    tkey m c.val = ((c.filter (fun v => 2 ≤ v ∧ pidx v < nSpec m)).val.map pidx, false,
      Multiset.replicate (c.filter (fun v => 2 ≤ v ∧ nSpec m ≤ pidx v)).card 1) := by
  unfold tkey
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
  · rw [Finset.filter_val]
  · simp only [decide_eq_false_iff_not, Finset.mem_val]
    intro h1; have := h2 1 h1; omega
  · have nd : ((c.val.filter (fun v => 2 ≤ v ∧ nSpec m ≤ pidx v)).map (cid m)).Nodup := by
      apply Multiset.Nodup.map_on _ (Multiset.Nodup.filter _ c.nodup)
      intro x hx y hy e
      rw [Multiset.mem_filter] at hx hy
      exact hinj x hx.1 y hy.1 hx.2.2 hy.2.2 e
    rw [Multiset.dedup_eq_self.2 nd,
      Multiset.map_congr rfl (fun j hj => Multiset.count_eq_one_of_mem nd hj),
      Multiset.map_const', Multiset.card_map]
    rfl

/-- The GDD block key: a block through the `S` point `p₀` has the type of its label, a block
with no `S` point has type `(1,1,1)`. -/
theorem gdd_block_key (h : n = 12 * t + s + 2) (hs : SOK s) {b : Finset (Fin (12 * t + s))}
    (h3 : b.card = 3) (hpair : ∀ p ∈ b, ∀ q ∈ b, p ≠ q → grp12 t p ≠ grp12 t q) :
    (∀ p0 ∈ b, 12 * t ≤ p0.val → ttype n (b.map (eG t s n h)) = keyL s (gv t s p0.val)) ∧
    ((∀ p ∈ b, p.val < 12 * t) → ttype n (b.map (eG t s n h)) = K [] false [1, 1, 1]) := by
  have hsp := hs.sp; have hdp := hs.dp; have hev := hs.even
  have hX := nSpec_eq h hs
  rw [ttype_G_aux h hs]
  set c := b.image (fun p => gv t s p.val) with hc
  have hmem : ∀ v, v ∈ c ↔ ∃ p ∈ b, gv t s p.val = v := by intro v; simp [hc]
  have h2 : ∀ v ∈ c, 2 ≤ v := by
    intro v hv; obtain ⟨p, -, rfl⟩ := (hmem v).1 hv; unfold gv; split_ifs <;> omega
  have hinj : ∀ v ∈ c, ∀ w ∈ c, nSpec n ≤ pidx v → nSpec n ≤ pidx w → cid n v = cid n w →
      v = w := by
    intro v hv w hw hpv hpw e
    obtain ⟨p, hp, rfl⟩ := (hmem v).1 hv
    obtain ⟨q, hq, rfl⟩ := (hmem w).1 hw
    rw [hX] at hpv hpw
    rw [cid_dip h hs (h2 _ hv) hpv, cid_dip h hs (h2 _ hw) hpw] at e
    by_contra hne
    have hpq : p ≠ q := fun e' => hne (by rw [e'])
    have hg := hpair p hp q hq hpq
    rw [grp12_eq, grp12_eq] at hg
    have := p.isLt; have := q.isLt
    simp only [gv, pidx] at e hpv hpw hne
    split_ifs at e hpv hpw hne hg <;> omega
  have hcard : c.card = 3 := by
    rw [hc, card_image_of_injective _ (fun p q e => by
      have e' : gv t s p.val = gv t s q.val := e
      have := p.isLt; have := q.isLt; unfold gv at e'
      apply Fin.ext; split_ifs at e' <;> omega), h3]
  have hsplit := card_filter_add_card_filter_not (s := c) (fun v => 2 ≤ v ∧ pidx v < nSpec n)
  have hdip : c.filter (fun v => 2 ≤ v ∧ nSpec n ≤ pidx v) =
      c.filter (fun v => ¬ (2 ≤ v ∧ pidx v < nSpec n)) := by
    apply Finset.filter_congr; intro v hv; have := h2 v hv; omega
  rw [tkey_finset c h2 hinj, hdip]
  constructor
  · intro p0 hp0b hp0S
    have honly : ∀ q ∈ b, 12 * t ≤ q.val → q = p0 := by
      intro q hq hqS
      by_contra hne
      have := hpair q hq p0 hp0b hne
      rw [grp12_eq, grp12_eq, if_neg (by omega), if_neg (by omega)] at this
      exact this rfl
    have hout : ∀ q ∈ b, q ≠ p0 → q.val < 12 * t := by
      intro q hq hne; by_contra hlt; exact hne (honly q hq (by omega))
    have hp0lt := p0.isLt
    unfold keyL
    split_ifs with hspec
    · have hF : c.filter (fun v => 2 ≤ v ∧ pidx v < nSpec n) = {gv t s p0.val} := by
        ext v
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hv, -, hv2⟩
          obtain ⟨q, hq, rfl⟩ := (hmem v).1 hv
          by_contra hne
          have hq' : q ≠ p0 := fun e => hne (by rw [e])
          have := hout q hq hq'
          rw [hX] at hv2
          unfold gv pidx at hv2; rw [if_pos this] at hv2; omega
        · rintro rfl
          refine ⟨(hmem _).2 ⟨p0, hp0b, rfl⟩, h2 _ ((hmem _).2 ⟨p0, hp0b, rfl⟩), ?_⟩
          rw [hX]; exact hspec
      rw [hF] at hsplit ⊢
      rw [card_singleton, hcard] at hsplit
      rw [show (c.filter fun v => ¬(2 ≤ v ∧ pidx v < nSpec n)).card = 2 by omega]
      rfl
    · have hF : c.filter (fun v => 2 ≤ v ∧ pidx v < nSpec n) = ∅ := by
        ext v
        simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hv _ hv2
        obtain ⟨q, hq, rfl⟩ := (hmem v).1 hv
        rw [hX] at hv2
        by_cases hq0 : q = p0
        · subst hq0; exact hspec hv2
        · have := hout q hq hq0
          unfold gv pidx at hv2; rw [if_pos this] at hv2; omega
      rw [hF] at hsplit ⊢
      rw [card_empty, hcard] at hsplit
      rw [show (c.filter fun v => ¬(2 ≤ v ∧ pidx v < nSpec n)).card = 3 by omega]
      rfl
  · intro hout
    have hF : c.filter (fun v => 2 ≤ v ∧ pidx v < nSpec n) = ∅ := by
      ext v
      simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hv _ hv2
      obtain ⟨q, hq, rfl⟩ := (hmem v).1 hv
      rw [hX] at hv2
      have := hout q hq
      unfold gv pidx at hv2; rw [if_pos this] at hv2; omega
    rw [hF] at hsplit ⊢
    rw [card_empty, hcard] at hsplit
    rw [show (c.filter fun v => ¬(2 ≤ v ∧ pidx v < nSpec n)).card = 3 by omega]
    rfl

/-! ## Counts of the pieces -/

theorem count_image {β γ : Type*} [DecidableEq β] [DecidableEq γ] (B : Finset (Finset β))
    (e : β ↪ γ) (P : Finset γ → Prop) [DecidablePred P] :
    ((B.image (Finset.map e)).filter P).card = (B.filter (fun b => P (b.map e))).card := by
  rw [filter_image, card_image_of_injective _ (Finset.map_injective e)]

/-- `p` is a point of the hole `S`. -/
abbrev inS (t : ℕ) {m : ℕ} (p : Fin m) : Prop := 12 * t ≤ p.val

/-- GDD part: `(1,1,1)` gets `24t² − 2ts − 24t`, and each `S` label type `6t` per label. -/
theorem gdd_count (h : n = 12 * t + s + 2) (hs : SOK s) (ht : 1 ≤ t)
    {B0 : Finset (Finset (Fin (12 * t + s)))} (hG : IsTriangleDecomposition (gdd (grp12 t)) B0)
    (k : Key) :
    (((B0.image (Finset.map (eG t s n h))).filter (fun b => ttype n b = k)).card : ℤ) =
      (if k = K [] false [1, 1, 1] then 24 * (t : ℤ) ^ 2 - 2 * t * s - 24 * t else 0) +
        6 * t * (cntS s k : ℤ) := by
  rw [count_image, natCast_card_filter]
  have hpair : ∀ b ∈ B0, ∀ p ∈ b, ∀ q ∈ b, p ≠ q → grp12 t p ≠ grp12 t q :=
    fun b hb p hp q hq hpq => (hG.1 b hb).2 p hp q hq hpq
  have hstar : ∀ p : Fin (12 * t + s), inS t p → ((B0.filter (p ∈ ·)).card : ℤ) = 6 * t := by
    intro p hp
    have h2 := two_mul_star hG p
    rw [gdd_deg, if_neg (by simp only [inS] at hp; omega)] at h2
    have : (B0.filter (p ∈ ·)).card = 6 * t := by omega
    exact_mod_cast this
  have hblock : ∀ b ∈ B0, (if ttype n (b.map (eG t s n h)) = k then (1 : ℤ) else 0) =
      (if K [] false [1, 1, 1] = k then 1 else 0) * (1 - ((b.filter (inS t)).card : ℤ)) +
        ∑ p ∈ b.filter (inS t), (if keyL s (gv t s p.val) = k then 1 else 0) := by
    intro b hb
    have key := gdd_block_key h hs (hG.1 b hb).1 (hpair b hb)
    by_cases hS : ∃ p ∈ b, 12 * t ≤ p.val
    · obtain ⟨p0, hp0b, hp0S⟩ := hS
      rw [key.1 p0 hp0b hp0S]
      have hF : b.filter (inS t) = {p0} := by
        ext q
        simp only [mem_filter, mem_singleton, inS]
        constructor
        · rintro ⟨hq, hqS⟩
          by_contra hne
          have := hpair b hb q hq p0 hp0b hne
          rw [grp12_eq, grp12_eq, if_neg (by omega), if_neg (by omega)] at this
          exact this rfl
        · rintro rfl; exact ⟨hp0b, hp0S⟩
      rw [hF, card_singleton, sum_singleton]
      simp only [Nat.cast_one, sub_self, mul_zero, zero_add]
    · rw [key.2 (fun q hq => by by_contra hlt; exact hS ⟨q, hq, by omega⟩)]
      have hF : b.filter (inS t) = ∅ := by
        ext q
        simp only [mem_filter, Finset.notMem_empty, iff_false, not_and, inS]
        intro hq hqS; exact hS ⟨q, hq, hqS⟩
      rw [hF, card_empty, sum_empty]
      simp only [Nat.cast_zero, sub_zero, mul_one, add_zero]
  rw [sum_congr rfl hblock, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul,
    mul_one, sum_swap B0 (inS t) (fun p => (if keyL s (gv t s p.val) = k then (1 : ℤ) else 0))]
  have hcS : (univ.filter (inS t) : Finset (Fin (12 * t + s))).card = s := by
    have e : univ.filter (inS t) = univ.filter (fun p : Fin (12 * t + s) =>
        12 * t ≤ p.val ∧ p.val < 12 * t + s) := by
      ext p; have := p.isLt; simp only [mem_filter, mem_univ, true_and, inS]; omega
    rw [e, card_fin_range le_rfl]; omega
  have hs1 : ∑ b ∈ B0, ((b.filter (inS t)).card : ℤ) = 6 * t * s := by
    have e := sum_swap B0 (inS t) (fun _ => (1 : ℤ))
    simp only [sum_const, nsmul_eq_mul, mul_one, one_mul] at e
    rw [e, sum_congr rfl (fun p hp => hstar p (mem_filter.1 hp).2), sum_const, nsmul_eq_mul, hcS]
    ring
  have hs2 : ∑ p ∈ univ.filter (inS t), (if keyL s (gv t s p.val) = k then (1 : ℤ) else 0) *
      ((B0.filter (p ∈ ·)).card : ℤ) = 6 * t * (cntS s k : ℤ) := by
    rw [sum_congr rfl (fun p hp => show _ = (if keyL s (gv t s p.val) = k then (1 : ℤ) else 0) *
      (6 * t) by rw [hstar p (mem_filter.1 hp).2]), ← sum_mul, mul_comm, sum_boole]
    congr 2
    unfold cntS
    apply card_bij (fun p _ => p.val - 12 * t)
    · intro p hp
      simp only [mem_filter, mem_univ, true_and, inS] at hp
      have := p.isLt
      simp only [mem_filter, mem_range]
      refine ⟨by omega, ?_⟩
      have e : gv t s p.val = p.val - 12 * t + 2 := by unfold gv; rw [if_neg (by omega)]
      rw [← e]; exact hp.2
    · intro p hp q hq e
      simp only [mem_filter, mem_univ, true_and, inS] at hp hq
      exact Fin.ext (by omega)
    · intro i hi
      simp only [mem_filter, mem_range] at hi
      refine ⟨⟨i + 12 * t, by omega⟩, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and, inS]
      refine ⟨by omega, ?_⟩
      have e : gv t s (i + 12 * t) = i + 2 := by unfold gv; rw [if_neg (by omega)]; omega
      rw [e]; exact hi.2
  rw [hs1, hs2, card_gdd ht hG]
  rcases eq_or_ne k (K [] false [1, 1, 1]) with e | e
  · rw [if_pos e.symm, if_pos e]; ring
  · rw [if_neg (Ne.symm e), if_neg e]; ring

/-! ## The per-class identity -/

/-- Per class: every type is in the table, and `table r` at `t` = filler + `t` × `D_14` + GDD. -/
def classCheck (r : ℕ) : Bool :=
  let T := table r
  let s := schS r
  let ks := T.map Prod.fst
  decide ks.Nodup && (table 2).all (fun e => decide (e.1 ∈ ks)) &&
  (List.range s).all (fun i => decide (keyL s (i + 2) ∈ ks)) &&
  decide (K [] false [1, 1, 1] ∈ ks) &&
  T.all (fun e => decide (e.2.2.1 = evalTab (table 2) 1 e.1 +
      (if e.1 = K [] false [1, 1, 1] then -2 * (s : ℤ) - 24 else 0) + 6 * (cntS s e.1 : ℤ) ∧
    e.2.2.2 = if e.1 = K [] false [1, 1, 1] then 24 else 0))

theorem classCheck0 : classCheck 0 = true := by decide +kernel
theorem classCheck2 : classCheck 2 = true := by decide +kernel
theorem classCheck4 : classCheck 4 = true := by decide +kernel
theorem classCheck6 : classCheck 6 = true := by decide +kernel
theorem classCheck8 : classCheck 8 = true := by decide +kernel
theorem classCheck10 : classCheck 10 = true := by decide +kernel

theorem classCheck_even (r : ℕ) (hr : r % 2 = 0) (h12 : r < 12) : classCheck r = true := by
  have : r = 0 ∨ r = 2 ∨ r = 4 ∨ r = 6 ∨ r = 8 ∨ r = 10 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [classCheck0, classCheck2, classCheck4, classCheck6, classCheck8, classCheck10]

theorem ident {r : ℕ} (hc : classCheck r = true) (t : ℤ) (k : Key) :
    evalTab (table r) t k = evalTab (table r) 0 k + t * evalTab (table 2) 1 k +
      ((if k = K [] false [1, 1, 1] then 24 * t ^ 2 - 2 * t * (schS r : ℤ) - 24 * t else 0) +
        6 * t * (cntS (schS r) k : ℤ)) := by
  simp only [classCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨hnd, h2⟩, hL⟩, h111⟩, hval⟩ := hc
  by_cases hk : k ∈ (table r).map Prod.fst
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk
    rw [evalTab_of_mem hnd he, evalTab_of_mem hnd he]
    obtain ⟨hb, hcc⟩ := hval e he
    rw [hb, hcc]
    split_ifs <;> ring
  · rw [evalTab_of_not_mem hk, evalTab_of_not_mem hk]
    have h2' : evalTab (table 2) 1 k = 0 := evalTab_of_not_mem (fun hm => hk (by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm; exact h2 e he))
    have h3 : k ≠ K [] false [1, 1, 1] := fun e => hk (e ▸ h111)
    have h4 : cntS (schS r) k = 0 := by
      unfold cntS
      rw [card_eq_zero, filter_eq_empty_iff]
      intro i hi he
      exact hk (he ▸ hL i (List.mem_range.2 (mem_range.1 hi)))
    rw [h2', if_neg h3, h4]
    simp

/-! ## The u-condition and the main gluing theorem -/

theorem glue_ucond (h : n = 12 * t + s + 2) (hs : SOK s)
    {BS : Finset (Finset (Fin (s + 2)))} (hF : FSpec (s + 2) BS)
    {B14 : Finset (Finset (Fin 14))} (h14 : FSpec 14 B14)
    {B0 : Finset (Finset (Fin (12 * t + s)))} :
    UCond n (univ.biUnion (pieceB h BS B14 B0)) := by
  have hsp := hs.sp; have hdp := hs.dp; have hev := hs.even
  intro b hb z hz hz1 v hv w hw hvw hv1 hw1
  obtain ⟨o, -, hbo⟩ := mem_biUnion.1 hb
  match o, hbo with
  | none, hbo =>
    obtain ⟨c, -, rfl⟩ := mem_image.1 hbo
    obtain ⟨z', -, rfl⟩ := mem_map.1 hz
    exfalso
    have := z'.isLt
    change gv t s z'.val = 1 at hz1
    unfold gv at hz1; split_ifs at hz1 <;> omega
  | some none, hbo =>
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hbo
    obtain ⟨z', hz', rfl⟩ := mem_map.1 hz
    obtain ⟨v', hv', rfl⟩ := mem_map.1 hv
    obtain ⟨w', hw', rfl⟩ := mem_map.1 hw
    have := hF.ucond c hc z' hz' hz1 v' hv' w' hw' (fun e => hvw (by rw [e])) hv1 hw1
    change cid n v'.val ≠ cid n w'.val
    rwa [cid_eq h hs]
  | some (some g), hbo =>
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hbo
    obtain ⟨z', hz', rfl⟩ := mem_map.1 hz
    obtain ⟨v', hv', rfl⟩ := mem_map.1 hv
    obtain ⟨w', hw', rfl⟩ := mem_map.1 hw
    have hg := g.isLt
    have hz1' : z'.val = 1 := by
      change dv s g.val z'.val = 1 at hz1; unfold dv at hz1; split_ifs at hz1 <;> omega
    have hv1' : v'.val ≠ 1 := fun e => hv1 (by change dv s g.val v'.val = 1; rw [e]; rfl)
    have hw1' : w'.val ≠ 1 := fun e => hw1 (by change dv s g.val w'.val = 1; rw [e]; rfl)
    have hvz : v' ≠ z' := fun e => hv1' (by rw [e, hz1'])
    have hwz : w' ≠ z' := fun e => hw1' (by rw [e, hz1'])
    have av : Req 14 (min v'.val z'.val) (max v'.val z'.val) :=
      (h14.td.1 c hc).2 v' hv' z' hz' hvz
    have aw : Req 14 (min w'.val z'.val) (max w'.val z'.val) :=
      (h14.td.1 c hc).2 w' hw' z' hz' hwz
    have hv2 : 2 ≤ v'.val := by
      have := av.1; rw [hz1'] at this; rcases le_total v'.val 1 with hl | hl
      · rw [min_eq_left hl] at this; omega
      · omega
    have hw2 : 2 ≤ w'.val := by
      have := aw.1; rw [hz1'] at this; rcases le_total w'.val 1 with hl | hl
      · rw [min_eq_left hl] at this; omega
      · omega
    have := h14.ucond c hc z' hz' hz1' v' hv' w' hw' (fun e => hvw (by rw [e])) hv1' hw1'
    rw [cid14 hv2, cid14 hw2] at this
    have hvl := v'.isLt; have hwl := w'.isLt
    change cid n (dv s g.val v'.val) ≠ cid n (dv s g.val w'.val)
    have ev : dv s g.val v'.val = s + 12 * g.val + v'.val := by unfold dv; rw [if_neg (by omega)]
    have ew : dv s g.val w'.val = s + 12 * g.val + w'.val := by unfold dv; rw [if_neg (by omega)]
    rw [ev, ew, cid_dip h hs (by omega) (by unfold pidx; omega),
      cid_dip h hs (by omega) (by unfold pidx; omega)]
    omega

/-- **Gluing.** Filler `F(s+2)`, `D_14 = F(14)` and a GDD `12^t s^1` give `F(12t+s+2)`. -/
theorem glue {r : ℕ} (h : n = 12 * t + s + 2) (ht : 1 ≤ t) (hs : SOK s) (hr : n % 12 = r)
    (hsr : schS r = s) (hc : classCheck r = true)
    {BS : Finset (Finset (Fin (s + 2)))} (hF : FSpec (s + 2) BS)
    {B14 : Finset (Finset (Fin 14))} (h14 : FSpec 14 B14)
    {B0 : Finset (Finset (Fin (12 * t + s)))} (hG : IsTriangleDecomposition (gdd (grp12 t)) B0) :
    FSpec n (univ.biUnion (pieceB h BS B14 B0)) := by
  refine ⟨glue_td h hs hF.td h14.td hG, glue_ucond h hs hF h14, fun k => ?_⟩
  rw [filter_biUnion, card_biUnion (by
    intro o _ o' _ hne
    exact (pieces_disj h hF.td h14.td hG hne).mono (filter_subset _ _) (filter_subset _ _))]
  rw [Fintype.sum_option, Fintype.sum_option]
  push_cast
  have cG := gdd_count h hs ht hG k
  have cS : (((pieceB h BS B14 B0 (some none)).filter (fun b => ttype n b = k)).card : ℤ) =
      want (s + 2) k := by
    rw [← hF.counts k]
    show (((BS.image (Finset.map (eS t s n h))).filter _).card : ℤ) = _
    rw [count_image]
    congr 2
    apply filter_congr
    intro b _
    rw [ttype_S h hs]
  have cD : ∀ g : Fin t, (((pieceB h BS B14 B0 (some (some g))).filter
      (fun b => ttype n b = k)).card : ℤ) = want 14 k := by
    intro g
    rw [← h14.counts k]
    show (((B14.image (Finset.map (eD t s n h g))).filter _).card : ℤ) = _
    rw [count_image]
    congr 2
    apply filter_congr
    intro b _
    rw [ttype_D h hs]
  have cG' : (((pieceB h BS B14 B0 none).filter (fun b => ttype n b = k)).card : ℤ) =
      (if k = K [] false [1, 1, 1] then 24 * (t : ℤ) ^ 2 - 2 * t * s - 24 * t else 0) +
        6 * t * (cntS s k : ℤ) := cG
  rw [cG', cS, sum_congr rfl (fun g _ => cD g), sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have w1 : want n k = evalTab (table r) (t : ℤ) k := by
    have e : (n - 2 - s) / 12 = t := by omega
    unfold want tOf; rw [hr, hsr, e]
  have w2 : want (s + 2) k = evalTab (table r) 0 k := by
    have e : (s + 2 - 2 - s) / 12 = 0 := by omega
    unfold want tOf
    rw [show (s + 2) % 12 = r by omega, hsr, e, Nat.cast_zero]
  have w3 : want 14 k = evalTab (table 2) 1 k := by
    rfl
  rw [w1, w2, w3, ident hc (t : ℤ) k, hsr]
  ring

/-- `F(2)`: no edges. -/
theorem fspec2 : FSpec 2 ∅ := by
  refine ⟨⟨by simp, fun x y hxy => ?_⟩, by simp [UCond], fun k => ?_⟩
  · exfalso
    have h' : Req 2 (min x.val y.val) (max x.val y.val) := hxy
    have hx := x.isLt; have hy := y.isLt
    have h1 := h'.1; have h2 := h'.2.1; have h3 := h'.2.2.1
    rcases le_total x.val y.val with hl | hl
    · rw [min_eq_left hl] at h1 h2; rw [max_eq_right hl] at h2 h3; omega
    · rw [min_eq_right hl] at h1 h2; rw [max_eq_left hl] at h2 h3; omega
  · rw [Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    show (0 : ℤ) = evalTab (table 2) ((tOf 2 : ℕ) : ℤ) k
    rw [show tOf 2 = 0 from rfl, Nat.cast_zero]
    simp [evalTab, table]

theorem fspec_filler (r : ℕ) (hr : r % 2 = 0) (h12 : r < 12) :
    ∃ BS : Finset (Finset (Fin (schS r + 2))), FSpec (schS r + 2) BS := by
  have : r = 0 ∨ r = 2 ∨ r = 4 ∨ r = 6 ∨ r = 8 ∨ r = 10 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨_, Witness.fspec24⟩, ⟨_, fspec2⟩, ⟨_, Witness.fspec28⟩, ⟨_, Witness.fspec18⟩,
    ⟨_, Witness.fspec20⟩, ⟨_, Witness.fspec22⟩]

/-- **(2) The filled designs.** For every even `n ≥ classStart (n % 12)` other than 64, `F(n)`
exists: a triangle decomposition of `K_n` minus the cluster leave (`fGraph n`) with the
u-condition and the type counts of `table (n % 12)` at `t = tOf n`. -/
theorem fdesign_general (n : ℕ) (hn : n % 2 = 0) (hstart : classStart (n % 12) ≤ n)
    (h64 : n ≠ 64) : ∃ B : Finset (Finset (Fin n)), FSpec n B := by
  obtain ⟨hnt, ht3, B0, hB0⟩ := hasGDD12_even n hn hstart h64
  obtain ⟨BS, hBS⟩ := fspec_filler (n % 12) (by omega) (by omega)
  exact ⟨_, glue hnt (by omega) (sok_schS _ (by omega) (by omega)) rfl rfl
    (classCheck_even _ (by omega) (by omega)) hBS Witness.fspec14 hB0⟩

/-- **(2) + (4): `F(n)` for every even `n` from the class start** (`n = 64` from `n64.json`). -/
theorem fdesign (n : ℕ) (hn : n % 2 = 0) (hstart : classStart (n % 12) ≤ n) :
    ∃ B : Finset (Finset (Fin n)), FSpec n B := by
  by_cases h64 : n = 64
  · subst h64; exact ⟨_, Witness.fspec64⟩
  · exact fdesign_general n hn hstart h64

/-- **(4) The frozen small designs**: the fillers and the witnesses 14, 26, 30, 42, and 64. -/
theorem fdesign_small (n : ℕ) (hn : n ∈ ([14, 18, 20, 22, 24, 26, 28, 30, 42, 64] : List ℕ)) :
    ∃ B : Finset (Finset (Fin n)), FSpec n B := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, Witness.fspec14⟩
  · exact ⟨_, Witness.fspec18⟩
  · exact ⟨_, Witness.fspec20⟩
  · exact ⟨_, Witness.fspec22⟩
  · exact ⟨_, Witness.fspec24⟩
  · exact ⟨_, Witness.fspec26⟩
  · exact ⟨_, Witness.fspec28⟩
  · exact ⟨_, Witness.fspec30⟩
  · exact ⟨_, Witness.fspec42⟩
  · exact ⟨_, Witness.fspec64⟩

end Tuza32.Fill
