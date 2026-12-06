module

public import Tuza32.HoleR
public import Tuza32.DesignSpec

@[expose] public section

/-!
# A checker for explicit `F(n)` designs given as data

`checkF n ts` is the sliced bitmask checker of HoleR.lean (`checkG`) with the GDD pairs replaced by the
pairs of `Spec.fGraph n`; `designF_td` turns a passing list of triples into a triangle
decomposition. `fspec_of_checks` adds the u-condition and the type counts (both checked on the
list) and gives `Spec.FSpec n (blocks n ts)`.
-/

namespace Tuza32

open Spec

set_option linter.unusedSectionVars false

/-- Every pair of `fGraph n` (as `(a, b)`, `a < b`) occurs exactly once among the edges. -/
def DesignF (n : Nat) (ts : List Triangle) : Prop :=
  ∀ p : Edge, (edges ts).count p = if Req n p.1 p.2 then 1 else 0

def requiredEdgesF (n lo hi : Nat) : List Edge :=
  ((List.range n).filter fun a => rowTest n lo hi (a, 0)).flatMap fun a =>
    ((List.range n).filter fun b => decide (Req n a b)).map (a, ·)

def scanF (n lo : Nat) : List Edge → Nat → Option Nat
  | [], mask => some mask
  | p :: ps, mask =>
    let k := key n lo p
    if decide (Req n p.1 p.2) && !(mask.testBit k) then
      scanF n lo ps (mask ||| (2^k))
    else none

def checkRowsF (n lo hi : Nat) (ts : List Triangle) : Bool :=
  match scanF n lo ((edges ts).filter (rowTest n lo hi)) 0 with
  | none => false
  | some mask => mask == maskOf n lo (requiredEdgesF n lo hi)

def checkF (n : Nat) (ts : List Triangle) : Bool :=
  (List.range (n/16+1)).all fun i => checkRowsF n (16*i) (16*(i+1)) ts

theorem mem_requiredEdgesF {n lo hi : Nat} {p : Edge} :
    p ∈ requiredEdgesF n lo hi ↔ Req n p.1 p.2 ∧ InRows n lo hi p := by
  rcases p with ⟨a, b⟩
  simp only [requiredEdgesF, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, decide_eq_true_eq, rowTest_iffG, Prod.mk.injEq]
  constructor
  · rintro ⟨x, ⟨_, hs⟩, y, ⟨_, hr⟩, rfl, rfl⟩
    exact ⟨hr, hs⟩
  · rintro ⟨hr, hs⟩
    exact ⟨a, ⟨Nat.lt_trans hr.2.1 hr.2.2.1, hs⟩, b, ⟨hr.2.2.1, hr⟩, rfl, rfl⟩

theorem scanF_spec {n lo start last : Nat} {ps : List Edge}
    (h : scanF n lo ps start = some last) :
    (∀ p ∈ ps, Req n p.1 p.2) ∧
    ∀ k, (last.testBit k).toNat =
      (start.testBit k).toNat + (ps.map (key n lo)).count k := by
  induction ps generalizing start with
  | nil =>
    simp only [scanF, Option.some.injEq] at h
    subst last
    simp
  | cons p ps ih =>
    simp only [scanF] at h
    split at h
    next htake =>
      have htake' : Req n p.1 p.2 ∧ start.testBit (key n lo p) = false := by
        simpa using htake
      obtain ⟨valid, count⟩ := ih h
      refine ⟨?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hin
        · exact htake'.1
        · exact valid q hin
      · intro k
        rw [count k, Nat.testBit_or, Nat.testBit_two_pow, List.map_cons, List.count_cons]
        by_cases heq : key n lo p = k
        · subst k
          simp [htake'.2, Nat.one_add]
        · simp [heq]
    next => contradiction

theorem checkRowsF_sound {n lo hi : Nat} {ts : List Triangle} {p : Edge}
    (h : checkRowsF n lo hi ts = true) (hp : InRows n lo hi p) :
    (edges ts).count p = if Req n p.1 p.2 then 1 else 0 := by
  let ps := (edges ts).filter (rowTest n lo hi)
  have hf : ps.count p = (edges ts).count p :=
    count_filterG _ (rowTest_iffG.mpr hp) _
  rw [← hf]
  change (match scanF n lo ps 0 with
    | none => false
    | some mask => mask == maskOf n lo (requiredEdgesF n lo hi)) = true at h
  split at h
  next => contradiction
  next seen hscan =>
    have hmask : seen = maskOf n lo (requiredEdgesF n lo hi) := eq_of_beq h
    obtain ⟨valid, count⟩ := scanF_spec hscan
    by_cases hr : Req n p.1 p.2
    · have hm : key n lo p ∈ (requiredEdgesF n lo hi).map (key n lo) :=
        List.mem_map.mpr ⟨p, mem_requiredEdgesF.mpr ⟨hr, hp⟩, rfl⟩
      have hbounds (q : Edge) (hq : q ∈ ps) : lo ≤ q.1 ∧ q.2 < n :=
        ⟨row_lowerG (rowTest_iffG.mp (List.mem_filter.mp hq).2), (valid q hq).2.2.1⟩
      have hz := count (key n lo p)
      rw [hmask, maskOf, fold_bitG, count_keyG ⟨row_lowerG hp, hr.2.2.1⟩ ps hbounds] at hz
      simpa [hr, hm] using hz.symm
    · have hzero : ps.count p = 0 := List.count_eq_zero.mpr (fun hm => hr (valid p hm))
      simpa [hr] using hzero

theorem checkF_sound {n : Nat} {ts : List Triangle} (h : checkF n ts = true) :
    DesignF n ts := by
  intro p
  let i := min n p.1 / 16
  have hm := Nat.min_le_left n p.1
  have hidx : i < n/16+1 := by dsimp [i]; omega
  have hp : InRows n (16*i) (16*(i+1)) p := by
    dsimp [InRows, i]
    constructor <;> omega
  exact checkRowsF_sound (List.all_eq_true.mp h i (List.mem_range.mpr hidx)) hp

theorem reqF_of_mem {n : Nat} {ts : List Triangle} (hD : DesignF n ts) {p : Edge}
    (hp : p ∈ edges ts) : Req n p.1 p.2 := by
  by_contra h
  have := hD p
  rw [if_neg h] at this
  exact (List.count_pos_iff.2 hp).ne' this

/-- `fGraph` adjacency on values. -/
theorem fGraph_adj {n : Nat} {x y : Fin n} :
    (fGraph n).Adj x y ↔ Req n (min x.val y.val) (max x.val y.val) := Iff.rfl

theorem triF_facts {n : Nat} {ts : List Triangle} (hD : DesignF n ts) {a b c : Nat}
    (h : (a, b, c) ∈ ts) :
    Req n (min a b) (max a b) ∧ Req n (min a c) (max a c) ∧ Req n (min b c) (max b c) := by
  have e : ∀ p ∈ edgesOf (a, b, c), Req n p.1 p.2 := fun p hp =>
    reqF_of_mem hD (by rw [edges_eq]; exact List.mem_flatMap.2 ⟨_, h, hp⟩)
  exact ⟨e (min a b, max a b) (by simp [edgesOf]), e (min a c, max a c) (by simp [edgesOf]),
    e (min b c, max b c) (by simp [edgesOf])⟩

/-- **Bridge.** A list of triples with `DesignF n` decomposes `fGraph n`. -/
theorem designF_td {n : Nat} {ts : List Triangle} (hD : DesignF n ts) :
    Designs.IsTriangleDecomposition (fGraph n) (blocks n ts) := by
  refine ⟨fun b hb => ?_, fun x y hxy => ?_⟩
  · obtain ⟨⟨a, b', c⟩, htr, rfl⟩ := Finset.mem_image.1 hb
    rw [List.mem_toFinset] at htr
    obtain ⟨hab, hac, hbc⟩ := triF_facts hD htr
    have ha : a < n := by have := hab.2.2.1; have := hab.2.1; omega
    have hb : b' < n := by have := hab.2.2.1; have := hab.2.1; omega
    have hc : c < n := by have := hac.2.2.1; have := hac.2.1; omega
    have nab : a ≠ b' := by have := hab.2.1; omega
    have nac : a ≠ c := by have := hac.2.1; omega
    have nbc : b' ≠ c := by have := hbc.2.1; omega
    refine ⟨Finset.card_eq_three.2 ⟨⟨a, ha⟩, ⟨b', hb⟩, ⟨c, hc⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro e; exact nab (congrArg Fin.val e)
    · intro e; exact nac (congrArg Fin.val e)
    · intro e; exact nbc (congrArg Fin.val e)
    · ext x; simp [mem_blk, Fin.ext_iff]
    · intro x hx y hy hxy
      rw [mem_blk] at hx hy
      rw [fGraph_adj]
      have hxy' : x.val ≠ y.val := fun e => hxy (Fin.ext e)
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy] <;>
        first
        | exact absurd (hx.trans hy.symm) hxy'
        | exact hab | exact hac | exact hbc
        | (rw [min_comm, max_comm]; first | exact hab | exact hac | exact hbc)
  · have hreq : Req n (min x.val y.val) (max x.val y.val) := hxy
    have hne : x.val ≠ y.val := by have := hreq.2.1; omega
    have hc := hD (min x.val y.val, max x.val y.val)
    rw [if_pos hreq] at hc
    have hmem : (min x.val y.val, max x.val y.val) ∈ edges ts := List.count_pos_iff.1 (by omega)
    rw [edges_eq] at hmem
    obtain ⟨⟨a, b, c⟩, htr, hp⟩ := List.mem_flatMap.1 hmem
    obtain ⟨hx, hy⟩ := mem_of_edgesOf hp
    refine ⟨blk _ (a, b, c), ⟨Finset.mem_image.2 ⟨_, List.mem_toFinset.2 htr, rfl⟩,
      mem_blk.2 hx, mem_blk.2 hy⟩, ?_⟩
    rintro b' ⟨hb', hxb, hyb⟩
    obtain ⟨⟨a', b'', c'⟩, htr', rfl⟩ := Finset.mem_image.1 hb'
    rw [List.mem_toFinset] at htr'
    by_contra hne'
    have hdiff : (a', b'', c') ≠ (a, b, c) := fun e => hne' (by rw [e])
    have hp' := pair_mem_edgesOf (mem_blk.1 hxb) (mem_blk.1 hyb) hne
    have := count_flatMap_two edgesOf _ htr' htr hdiff hp' hp
    rw [← edges_eq] at this
    omega

/-! ### Types and the u-condition on the list -/

/-- The labels of a triple. -/
def tri3 (tr : Triangle) : Multiset Nat := ↑[tr.1, tr.2.1, tr.2.2]

/-- Triples are strictly increasing, and the list is strictly increasing in a code. -/
def code (n : Nat) (tr : Triangle) : Nat := (tr.1 * n + tr.2.1) * n + tr.2.2

/-- `f` strictly increasing along the list. -/
def incr {α : Type} (f : α → Nat) : List α → Bool
  | [] => true
  | [_] => true
  | x :: y :: l => decide (f x < f y) && incr f (y :: l)

theorem incr_tail {α : Type} {f : α → Nat} {x : α} {l : List α} (h : incr f (x :: l) = true) :
    incr f l = true := by
  cases l with
  | nil => rfl
  | cons y l => simp only [incr, Bool.and_eq_true] at h; exact h.2

theorem incr_head {α : Type} {f : α → Nat} : ∀ {x : α} {l : List α}, incr f (x :: l) = true →
    ∀ y ∈ l, f x < f y
  | _, [], _, y, hy => by simp at hy
  | x, z :: l, h, y, hy => by
    simp only [incr, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h.1
    · exact Nat.lt_trans h.1 (incr_head h.2 y hy)

theorem incr_pairwise {α : Type} {f : α → Nat} : ∀ {l : List α}, incr f l = true →
    l.Pairwise (fun x y => f x < f y)
  | [], _ => List.Pairwise.nil
  | x :: l, h => List.Pairwise.cons (incr_head h) (incr_pairwise (incr_tail h))

def sortedCheck (n : Nat) (ts : List Triangle) : Bool :=
  ts.all (fun tr => decide (tr.1 < tr.2.1 ∧ tr.2.1 < tr.2.2 ∧ tr.2.2 < n)) &&
  incr (code n) ts

theorem blk_val {n : Nat} {tr : Triangle} (h : tr.1 < tr.2.1 ∧ tr.2.1 < tr.2.2 ∧ tr.2.2 < n) :
    (blk n tr).val.map Fin.val = tri3 tr := by
  refine (Multiset.Nodup.ext ((Finset.nodup _).map Fin.val_injective) ?_).2 ?_
  · show ([tr.1, tr.2.1, tr.2.2] : List Nat).Nodup
    refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_singleton _⟩⟩
    · intro hm
      rcases List.mem_cons.1 hm with e | hm
      · omega
      · rw [List.mem_singleton] at hm; omega
    · intro hm; rw [List.mem_singleton] at hm; omega
  · intro v
    simp only [Multiset.mem_map, Finset.mem_val, mem_blk, tri3, Multiset.mem_coe, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hv
      have : v < n := by omega
      exact ⟨⟨v, this⟩, hv, rfl⟩

theorem lex_inj {n x y c c' : Nat} (hc : c < n) (hc' : c' < n) (h : x * n + c = y * n + c') :
    x = y ∧ c = c' := by
  rcases Nat.lt_trichotomy x y with hxy | rfl | hxy
  · exfalso
    have : (x + 1) * n ≤ y * n := Nat.mul_le_mul (hxy : x + 1 ≤ y) (le_refl n)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  · omega
  · exfalso
    have : (y + 1) * n ≤ x * n := Nat.mul_le_mul (hxy : y + 1 ≤ x) (le_refl n)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

theorem code_inj {n : Nat} {x y : Triangle} (hx : x.1 < n ∧ x.2.1 < n ∧ x.2.2 < n)
    (hy : y.1 < n ∧ y.2.1 < n ∧ y.2.2 < n) (h : code n x = code n y) : x = y := by
  obtain ⟨a, b, c⟩ := x
  obtain ⟨a', b', c'⟩ := y
  have h0 : (a * n + b) * n + c = (a' * n + b') * n + c' := h
  obtain ⟨h1, h2⟩ := lex_inj hx.2.2 hy.2.2 h0
  obtain ⟨h3, h4⟩ := lex_inj hx.2.1 hy.2.1 h1
  exact Prod.ext h3 (Prod.ext h4 h2)

theorem sorted_facts {n : Nat} {ts : List Triangle} (h : sortedCheck n ts = true) :
    (∀ tr ∈ ts, tr.1 < tr.2.1 ∧ tr.2.1 < tr.2.2 ∧ tr.2.2 < n) ∧ ts.Nodup := by
  simp only [sortedCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  have hp : (ts.map (code n)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact incr_pairwise h.2
  exact List.Nodup.of_map _ (hp.imp (fun h => ne_of_lt h))

/-- Counting on blocks is counting on the list. -/
theorem card_filter_blocks {n : Nat} {ts : List Triangle} (h : sortedCheck n ts = true)
    (P : Finset (Fin n) → Prop) [DecidablePred P] :
    ((blocks n ts).filter P).card = ts.countP (fun tr => decide (P (blk n tr))) := by
  obtain ⟨hv, hnd⟩ := sorted_facts h
  have hinj : Set.InjOn (blk n) {tr | tr ∈ ts} := by
    intro x hx y hy hxy
    have e1 := blk_val (hv x hx)
    have e2 := blk_val (hv y hy)
    rw [hxy, e2] at e1
    have hx' := hv x hx
    have hy' := hv y hy
    obtain ⟨a, b, c⟩ := x
    obtain ⟨a', b', c'⟩ := y
    simp only [tri3, Multiset.coe_eq_coe] at e1 hx' hy'
    have hs : ∀ v, v ∈ [a', b', c'] ↔ v ∈ [a, b, c] := fun v => e1.mem_iff
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    have := hs a; have := hs b; have := hs c; have := hs a'; have := hs b'; have := hs c'
    simp only [Prod.mk.injEq]
    omega
  rw [blocks, Finset.filter_image, Finset.card_image_of_injOn]
  · have e : ts.toFinset.filter (fun a => P (blk n a)) =
        (ts.filter (fun a => decide (P (blk n a)))).toFinset := by
      ext x; simp
    rw [e, List.toFinset_card_of_nodup (hnd.filter _), List.countP_eq_length_filter]
  · intro x hx y hy hxy
    exact hinj (List.mem_toFinset.1 (Finset.mem_filter.1 hx).1)
      (List.mem_toFinset.1 (Finset.mem_filter.1 hy).1) hxy

/-- Every type met is in the table, the table types are distinct, and each listed count is met. -/
def countCheck (n : Nat) (ts : List Triangle) : Bool :=
  let ks := ts.map (fun tr => tkey n (tri3 tr))
  let tab := table (n % 12)
  ks.all (fun k => decide (k ∈ tab.map Prod.fst)) && decide ((tab.map Prod.fst).Nodup) &&
  tab.all (fun e => decide ((ks.count e.1 : ℤ) = e.2.1 + e.2.2.1 * (tOf n : ℤ) + e.2.2.2 * (tOf n : ℤ) ^ 2))

theorem evalTab_of_mem {L : List (Key × ℤ × ℤ × ℤ)} {t : ℤ} {e : Key × ℤ × ℤ × ℤ}
    (hnd : (L.map Prod.fst).Nodup) (he : e ∈ L) :
    evalTab L t e.1 = e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 := by
  induction L with
  | nil => simp at he
  | cons f L ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [evalTab, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.1 he with rfl | he'
    · rw [if_pos rfl]
      have : (L.map fun e' => if e'.1 = e.1 then e'.2.1 + e'.2.2.1 * t + e'.2.2.2 * t ^ 2
          else 0).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
        rw [if_neg]
        intro hge
        exact hnd.1 ⟨g, hg, hge⟩
      rw [this, add_zero]
    · have hne : f.1 ≠ e.1 := fun h => hnd.1 ⟨e, he', h.symm⟩
      rw [if_neg hne, zero_add]
      exact ih hnd.2 he'

theorem evalTab_of_not_mem {L : List (Key × ℤ × ℤ × ℤ)} {t : ℤ} {k : Key}
    (hk : k ∉ L.map Prod.fst) : evalTab L t k = 0 := by
  unfold evalTab
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
  rw [if_neg]
  intro h
  exact hk (List.mem_map.2 ⟨g, hg, h⟩)

theorem counts_of_check {n : Nat} {ts : List Triangle} (h : countCheck n ts = true) (k : Key) :
    ((ts.map (fun tr => tkey n (tri3 tr))).count k : ℤ) = want n k := by
  simp only [countCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hin, hnd⟩, hval⟩ := h
  unfold want
  by_cases hk : k ∈ (table (n % 12)).map Prod.fst
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk
    rw [evalTab_of_mem hnd he]
    exact hval e he
  · rw [evalTab_of_not_mem hk]
    have : (ts.map (fun tr => tkey n (tri3 tr))).count k = 0 :=
      List.count_eq_zero.2 (fun hm => hk (hin k hm))
    rw [this]; rfl

/-- u-condition on the list. -/
def ucCheck (n : Nat) (ts : List Triangle) : Bool :=
  ts.all fun tr =>
    (tr.1 = 1 → cid n tr.2.1 ≠ cid n tr.2.2) ∧ (tr.2.1 = 1 → cid n tr.1 ≠ cid n tr.2.2) ∧
    (tr.2.2 = 1 → cid n tr.1 ≠ cid n tr.2.1)

/-- **Explicit designs.** The three list checks give `FSpec`. -/
theorem fspec_of_checks {n : Nat} {ts : List Triangle} (h1 : checkF n ts = true)
    (h2 : sortedCheck n ts = true) (h3 : ucCheck n ts = true) (h4 : countCheck n ts = true) :
    FSpec n (blocks n ts) := by
  obtain ⟨hv, -⟩ := sorted_facts h2
  refine ⟨designF_td (checkF_sound h1), ?_, ?_⟩
  · intro b hb z hz hz1 v hv' w hw hvw hv1 hw1
    obtain ⟨⟨a, b', c⟩, htr, rfl⟩ := Finset.mem_image.1 hb
    rw [List.mem_toFinset] at htr
    have hu := List.all_eq_true.1 h3 _ htr
    simp only [decide_eq_true_eq] at hu
    rw [mem_blk] at hz hv' hw
    have hvw' : v.val ≠ w.val := fun e => hvw (Fin.ext e)
    simp only at hz hv' hw hu
    rcases hz with hz | hz | hz <;> rcases hv' with h5 | h5 | h5 <;>
      rcases hw with h6 | h6 | h6 <;> rw [h5, h6] <;>
      first
      | (exfalso; omega)
      | (have := hu.1 (by omega); first | exact this | exact Ne.symm this)
      | (have := hu.2.1 (by omega); first | exact this | exact Ne.symm this)
      | (have := hu.2.2 (by omega); first | exact this | exact Ne.symm this)
  · intro k
    rw [card_filter_blocks h2, ← counts_of_check h4 k, List.count_eq_countP, List.countP_map]
    congr 1
    apply List.countP_congr
    intro tr htr
    simp only [Function.comp, ttype, blk_val (hv tr htr), decide_eq_true_eq, beq_iff_eq]

end Tuza32
