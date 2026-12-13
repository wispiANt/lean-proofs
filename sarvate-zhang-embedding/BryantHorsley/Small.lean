module

public import BryantHorsley.DoyenWilson
public import BryantHorsley.AHM

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace BryantHorsley

open Finset
open BryantHorsley.Graph

private theorem highDegreeBlock {V : Type*} [Fintype V] (A : PSTS V) (x : V)
    (hu : 3 ≤ Fintype.card V) (hx : degree A.leave x = Fintype.card V - 3) :
    ∃ T ∈ A.blocks, x ∈ T ∧ ∀ y, A.leave.Adj x y ↔ y ∉ T := by
  classical
  have hc := A.leave_degree_add x
  have hc' : (A.through x).card = 1 := by omega
  obtain ⟨T, hT⟩ := Finset.card_eq_one.mp hc'
  have ht : T ∈ A.through x := by simp [hT]
  obtain ⟨htA, hxt⟩ := PSTS.mem_through.mp ht
  refine ⟨T, htA, hxt, fun y => ?_⟩
  rw [PSTS.leave_adj]
  constructor
  · exact fun h hy => h.2 ⟨T, htA, hxt, hy⟩
  · intro hy
    refine ⟨fun e => hy (e ▸ hxt), ?_⟩
    rintro ⟨S, hs, hxs, hys⟩
    have hst : S ∈ A.through x := PSTS.mem_through.mpr ⟨hs, hxs⟩
    rw [hT, Finset.mem_singleton] at hst
    exact hy (hst ▸ hys)

private theorem crossOfHighDegreeBlock {V : Type*} (A : PSTS V) (hm : A.Maximal)
    {T : Finset V} {a : V} (ht : T ∈ A.blocks)
    (ha : ∀ y, A.leave.Adj a y ↔ y ∉ T) : A.leave = cross A.leave T := by
  classical
  ext x y
  change A.leave.Adj x y ↔ A.leave.Adj x y ∧ (x ∈ T ↔ y ∉ T)
  refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
  by_cases hx : x ∈ T <;> by_cases hy : y ∈ T
  · exact (h.2 ⟨T, ht, hx, hy⟩).elim
  · tauto
  · tauto
  · exact ((A.maximal_iff_no_triangle.mp hm) ⟨a, x, y, (ha x).mpr hx, h, ((ha y).mpr hy).symm⟩).elim

private theorem edgeCount_mod_three {V : Type*} [Fintype V] (A : PSTS V)
    (hu : Fintype.card V % 3 = 0 ∨ Fintype.card V % 3 = 1) : edgeCount A.leave % 3 = 0 := by
  have h := A.leave_edge_add
  rw [Nat.choose_two_right] at h
  let n := Fintype.card V
  change edgeCount A.leave + 3 * A.blocks.card = n * (n - 1) / 2 at h
  have hm : (n * (n - 1)) % 6 = 0 := by
    rw [Nat.mul_mod n (n - 1) 6]
    have h₁ := Nat.mod_lt n (by decide : 0 < 6)
    have h₂ := Nat.mod_lt (n - 1) (by decide : 0 < 6)
    have hp : (n % 6) % 3 = n % 3 := by omega
    change n % 3 = 0 ∨ n % 3 = 1 at hu
    have hs : n = 0 ∨ (n - 1) % 6 = (n % 6 + 5) % 6 := by omega
    rcases hs with hs | hs
    · simp [hs]
    rw [hs]
    interval_cases hn : n % 6 <;> norm_num at hp hu ⊢ <;> omega
  omega

/-- Lemma 7.2, with the bound on the even-order parameter as printed in the lemma. -/
theorem lemma7_2 {V : Type*} [Fintype V] (A : PSTS V) (hm : A.Maximal)
    (hu₃ : 3 ≤ Fintype.card V)
    (hu : Fintype.card V % 3 = 0 ∨ Fintype.card V % 3 = 1)
    (hd : maxDegree A.leave = Fintype.card V - 3) :
    ∃ (a b c : V) (T : Finset V),
      T ∈ A.blocks ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∀ x, x ∈ T ↔ x = a ∨ x = b ∨ x = c) ∧
      (∀ y, A.leave.Adj a y ↔ y ∉ T) ∧
      A.leave = cross A.leave T ∧ degree A.leave a = Fintype.card V - 3 ∧
      (Fintype.card V % 2 = 1 → Fintype.card V % 6 = 3 ∧
        edgeCount A.leave = 2 * (Fintype.card V - 3)) ∧
      (Fintype.card V % 2 = 0 → ∃ t ≤ (Fintype.card V - 3) / 6,
        degree A.leave b = Fintype.card V - 3 - 6 * t ∧
        degree A.leave c = Fintype.card V - 3 - 6 * t ∧
        edgeCount A.leave = 3 * Fintype.card V - 9 - 12 * t) := by
  classical
  let u := Fintype.card V
  have hv : (univ : Finset V).Nonempty := Finset.card_pos.mp (by simp; omega)
  obtain ⟨a, -, hda⟩ := Finset.exists_mem_eq_sup univ hv (degree A.leave)
  change maxDegree A.leave = _ at hda
  rw [hd] at hda
  obtain ⟨T, ht, ha, hNa⟩ := highDegreeBlock A a hu₃ hda.symm
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by simp [Finset.card_erase_of_mem ha, A.triple ht] : 0 < (T.erase a).card)
  obtain ⟨hba, hb⟩ := Finset.mem_erase.mp hb
  obtain ⟨c, hc, hca, hcb⟩ := A.exists_third ht hba.symm
  have hT := A.eq_triple ht hba.symm hca.symm hcb.symm ha hb hc
  have hmem (x : V) : x ∈ T ↔ x = a ∨ x = b ∨ x = c := by rw [hT]; simp
  have hcross := crossOfHighDegreeBlock A hm ht hNa
  refine ⟨a, b, c, T, ht, hba.symm, hca.symm, hcb.symm, hmem, hNa, hcross, hda.symm, ?_⟩
  have hside {x y : V} (h : A.leave.Adj x y) : x ∈ T ↔ y ∉ T := by
    have h' : (cross A.leave T).Adj x y := hcross ▸ h
    exact h'.2
  have hr (S : Finset V) (hs : cross A.leave S = A.leave) :
      edgeCount A.leave = ∑ x ∈ S, degree A.leave x := by
    simpa only [hs] using cross_count A.leave S
  have hrc := hr Tᶜ ((cross_compl A.leave T).trans hcross.symm)
  have htcard : Tᶜ.card = u - 3 := by rw [Finset.card_compl, A.triple ht]
  have hedge := edgeCount_mod_three A hu
  have hd' (x : V) : degree A.leave x ≤ u - 3 := by
    rw [← hd]
    exact Finset.le_sup (f := degree A.leave) (Finset.mem_univ x)
  let N := neighborsWithin A.leave univ
  have hN (x y : V) : y ∈ N x ↔ A.leave.Adj x y := by simp [N]
  have hin {x : V} (hx : x ∉ T) : N x ⊆ T := by
    intro y hy
    exact (hside ((hN x y).mp hy).symm).mpr hx
  have han {x : V} (hx : x ∉ T) : a ∈ N x := (hN _ _).mpr ((hNa _).mpr hx).symm
  constructor
  · intro hodd
    have hh (x : V) (hx : x ∈ Tᶜ) : degree A.leave x = 2 := by
      have hnot := Finset.mem_compl.mp hx
      have hle := Finset.card_le_card (hin hnot)
      have hpos := Finset.card_pos.mpr ⟨a, han hnot⟩
      have hp := A.leave_degree_parity x
      rw [A.triple ht] at hle
      change 0 < degree A.leave x at hpos
      change degree A.leave x ≤ 3 at hle
      omega
    rw [Finset.sum_const_nat hh, htcard, mul_comm] at hrc
    omega
  · intro heven
    have hbc (x : V) : A.leave.Adj b x ↔ A.leave.Adj c x := by
      by_cases hx : x ∈ T
      · have hn (y : V) (hy : y ∈ T) : ¬ A.leave.Adj y x := fun h => (hside h).mp hy hx
        exact ⟨fun h => (hn b hb h).elim, fun h => (hn c hc h).elim⟩
      · have hle := Finset.card_le_card (hin hx)
        have hpos := Finset.card_pos.mpr ⟨a, han hx⟩
        have hp := A.leave_degree_parity x
        rw [A.triple ht] at hle
        change 0 < degree A.leave x at hpos
        change degree A.leave x ≤ 3 at hle
        have hcases : (N x).card = 1 ∨ (N x).card = 3 := by
          change degree A.leave x = 1 ∨ degree A.leave x = 3
          omega
        rcases hcases with hs | hs
        · obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hs
          have hza : a = z := Finset.mem_singleton.mp (hz ▸ han hx)
          have he : N x = {a} := by simpa [hza] using hz
          have hh (y : V) : A.leave.Adj y x ↔ y = a := by
            rw [← A.leave.adj_comm, ← hN, he, Finset.mem_singleton]
          simp only [hh, hba, hca]
        · have he := Finset.eq_of_subset_of_card_le (hin hx) (by rw [hs, A.triple ht])
          have hh (y : V) : A.leave.Adj y x ↔ y ∈ T := by
            rw [← A.leave.adj_comm, ← hN, he]
          simp only [hh, hb, hc]
    have eqD : degree A.leave b = degree A.leave c := by
      change (N b).card = (N c).card
      congr 1
      ext x
      exact (hN _ _).trans ((hbc x).trans (hN _ _).symm)
    have he := hr T hcross.symm
    rw [hT] at he
    simp [hba.symm, hca.symm, hcb.symm, hda.symm, ← eqD] at he
    have hp := A.leave_degree_parity b
    refine ⟨(u - 3 - degree A.leave b) / 6, ?_, ?_, ?_, ?_⟩ <;>
      have hbmax := hd' b <;> change u % 2 = 0 at heven <;>
      change degree A.leave b % 2 = (u - 1) % 2 at hp <;> omega

#print axioms lemma7_2


private abbrev Blocks (n : ℕ) := List (Finset (Fin n))

private def pairs (n : ℕ) : Blocks n :=
  (List.finRange n).flatMap fun x =>
    ((List.finRange n).filter (x < ·)).map fun y => {x,y}

private def triples (n : ℕ) : Blocks n :=
  (List.finRange n).flatMap fun x =>
    ((List.finRange n).filter (x < ·)).flatMap fun y =>
      ((List.finRange n).filter (y < ·)).map fun z => {x,y,z}

private theorem mem_triples {n : ℕ} {t : Finset (Fin n)} (ht : t.card = 3) :
    t ∈ triples n := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp ht
  unfold triples
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  by_cases h : x < y <;> by_cases k : y < z <;> by_cases l : x < z
  · exact ⟨x, y, h, z, k, rfl⟩
  · omega
  · exact ⟨x, z, l, y, by omega, by ext w; simp only [mem_insert, mem_singleton]; tauto⟩
  · exact ⟨z, x, by omega, y, h, by ext w; simp only [mem_insert, mem_singleton]; tauto⟩
  · exact ⟨y, x, by omega, z, l, by ext w; simp only [mem_insert, mem_singleton]; tauto⟩
  · exact ⟨y, z, k, x, by omega, by ext w; simp only [mem_insert, mem_singleton]; tauto⟩
  · omega
  · exact ⟨z, y, by omega, x, by omega, by ext w; simp only [mem_insert, mem_singleton]; tauto⟩

private def fits {n : ℕ} (s t : Finset (Fin n)) : Bool := decide ((s ∩ t).card ≤ 1)
private def hits {n : ℕ} (q t : Finset (Fin n)) : Bool := decide (q ⊆ t)

private theorem pack_fits {n : ℕ} {A : PSTS (Fin n)} {s t : Finset (Fin n)}
    (hs : s ∈ A.blocks) (ht : t ∈ A.blocks) (hne : s ≠ t) : fits s t = true := by
  simp only [fits, decide_eq_true_eq]
  by_contra! h
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (s ∩ t).card)
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx]; omega : 0 < ((s ∩ t).erase x).card)
  have hx' := Finset.mem_inter.mp hx
  have hy' := Finset.mem_inter.mp (Finset.mem_erase.mp hy).2
  exact hne (A.pair_unique hs ht (Finset.mem_erase.mp hy).1.symm hx'.1 hy'.1 hx'.2 hy'.2)

/-- Enumeration with a mandatory-pair option. Taking a block removes all
conflicting candidates; leaving an optional pair uncovered removes blocks through it. -/
private def search {n : ℕ} : List (Finset (Fin n) × Bool) → Blocks n → Blocks n → List (Blocks n)
  | [], cs, picked => cs.sublists.map (fun rest => picked ++ rest)
  | (q, required) :: qs, cs, picked =>
      if picked.any (hits q) then search qs cs picked
      else
        (if required then [] else search qs (cs.filter (fun t => !(hits q t))) picked) ++
          (cs.filter (hits q)).flatMap (fun t => search qs (cs.filter (fits t)) (t :: picked))

private theorem search_complete {n : ℕ} (A : PSTS (Fin n))
    (qs : List (Finset (Fin n) × Bool)) (cs picked : Blocks n)
    (hp : ∀ t ∈ picked, t ∈ A.blocks)
    (hc : ∀ t ∈ A.blocks, t ∈ picked ∨ t ∈ cs)
    (hr : ∀ q, (q, true) ∈ qs → ∃ t ∈ A.blocks, q ⊆ t) :
    ∃ bs ∈ search qs cs picked, bs.toFinset = A.blocks := by
  induction qs generalizing cs picked with
  | nil =>
    let rest := cs.filter (fun t => t ∈ A.blocks)
    refine ⟨picked ++ rest, List.mem_map.mpr ⟨rest, ?_, rfl⟩, ?_⟩
    · exact List.mem_sublists.mpr (List.filter_sublist (p := fun t => decide (t ∈ A.blocks)))
    · ext t
      simp only [List.mem_toFinset, List.mem_append, rest, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.elim (hp t) And.right, fun h => (hc t h).elim Or.inl (fun h' => Or.inr ⟨h', h⟩)⟩
  | cons qr qs ih =>
    rcases qr with ⟨q, r⟩
    have htail (s : Finset (Fin n)) (hs : (s, true) ∈ qs) := hr s (List.mem_cons_of_mem _ hs)
    simp only [search]
    split
    · exact ih cs picked hp hc htail
    · rename_i hnot
      by_cases hex : ∃ t ∈ A.blocks, q ⊆ t
      · obtain ⟨t, ht, hqt⟩ := hex
        have htp : t ∉ picked := by
          intro h
          exact hnot (List.any_eq_true.mpr ⟨t, h, by simp [hits, hqt]⟩)
        have htcs := (hc t ht).resolve_left htp
        obtain ⟨bs, hbs, he⟩ := ih (cs.filter (fits t)) (t :: picked) (by
          intro s hs
          rcases List.mem_cons.mp hs with rfl | hs
          · exact ht
          · exact hp s hs) (by
          intro s hs
          by_cases e : s = t
          · subst s; simp
          rcases hc s hs with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr (List.mem_filter.mpr ⟨h, pack_fits ht hs (Ne.symm e)⟩)) htail
        exact ⟨bs, List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
          ⟨t, List.mem_filter.mpr ⟨htcs, by simp [hits, hqt]⟩, hbs⟩)), he⟩
      · have hrf : r = false := by
          cases r
          · rfl
          · exact (hex (hr q (by simp))).elim
        obtain ⟨bs, hbs, he⟩ := ih (cs.filter (fun t => !(hits q t))) picked hp (by
          intro s hs
          exact (hc s hs).imp_right (fun h => List.mem_filter.mpr ⟨h, by
            simp [hits, show ¬ q ⊆ s from fun h' => hex ⟨s, hs, h'⟩]⟩)) htail
        exact ⟨bs, List.mem_append.mpr (Or.inl (by simpa [hrf] using hbs)), he⟩

private def maximalList {n : ℕ} (bs : Blocks n) : Bool :=
  (triples n).all fun t => bs.any fun s => !(fits t s)

private theorem maximalList_of_maximal {n : ℕ} (A : PSTS (Fin n)) (hm : A.Maximal)
    {bs : Blocks n} (hbs : bs.toFinset = A.blocks) : maximalList bs = true := by
  apply List.all_eq_true.mpr
  intro t ht
  by_contra hf
  have hfit (s : Finset (Fin n)) (hs : s ∈ A.blocks) : (t ∩ s).card ≤ 1 := by
    rw [← hbs, List.mem_toFinset] at hs
    by_contra! hc
    exact hf (List.any_eq_true.mpr ⟨s, hs, by simp [fits, hc.not_ge]⟩)
  unfold triples at ht
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at ht
  obtain ⟨x, _, y, ⟨_, hxy⟩, z, ⟨_, hyz⟩, rfl⟩ := ht
  have hxz := hxy.trans hyz
  apply A.maximal_iff_no_triangle.mp hm
  have free {p q : Fin n} (hp : p ∈ ({x,y,z} : Finset (Fin n)))
      (hq : q ∈ ({x,y,z} : Finset (Fin n))) (hne : p ≠ q) : A.leave.Adj p q := by
    refine ⟨hne, ?_⟩
    rintro ⟨s, hs, hps, hqs⟩
    have hsub : ({p,q} : Finset (Fin n)) ⊆ {x,y,z} ∩ s := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Finset.mem_inter.mpr ⟨hp, hps⟩
      · obtain rfl := Finset.mem_singleton.mp hw
        exact Finset.mem_inter.mpr ⟨hq, hqs⟩
    have hh := Finset.card_le_card hsub
    simp [hne] at hh
    exact (by have := hfit s hs; omega)
  exact ⟨x,y,z, free (by simp) (by simp) hxy.ne, free (by simp) (by simp) hyz.ne,
    free (by simp) (by simp) hxz.ne.symm⟩

private def smallFamilies (n : ℕ) : List (Blocks n) :=
  (search ((pairs n).map (·, false)) (triples n) []).filter maximalList

private theorem mem_smallFamilies {n : ℕ} (A : PSTS (Fin n)) (hm : A.Maximal) :
    ∃ bs ∈ smallFamilies n, bs.toFinset = A.blocks := by
  obtain ⟨bs, hb, he⟩ := search_complete A ((pairs n).map (·, false)) (triples n) []
    (by simp) (fun t ht => Or.inr (mem_triples (A.triple ht))) (by simp)
  exact ⟨bs, List.mem_filter.mpr ⟨hb, maximalList_of_maximal A hm he⟩, he⟩

private def normBlock : Finset (Fin 9) := {0,1,2}
private def outerPairs : Blocks 9 := (pairs 9).filter (fun q => decide (Disjoint q normBlock))

private def nineCandidates : Blocks 9 :=
  (triples 9).filter (fun t => !(decide (0 ∈ t)) && fits normBlock t)

private def nineFamilies : List (Blocks 9) :=
  (search (outerPairs.map (·, true)) nineCandidates [normBlock]).filter maximalList

private theorem mem_nineFamilies (A : PSTS (Fin 9)) (hm : A.Maximal)
    (ht : normBlock ∈ A.blocks) (hn : ∀ y, A.leave.Adj 0 y ↔ y ∉ normBlock) :
    ∃ bs ∈ nineFamilies, bs.toFinset = A.blocks := by
  have hcross := crossOfHighDegreeBlock A hm ht hn
  obtain ⟨bs, hb, he⟩ := search_complete A (outerPairs.map (·, true))
    nineCandidates [normBlock] (by simpa) (by
      intro t h
      by_cases e : t = normBlock
      · simp [e]
      · have hzero : (0 : Fin 9) ∉ t := by
          intro h0
          obtain ⟨y, hy, hyne, _⟩ := A.exists_third h (by decide : (0 : Fin 9) ≠ 1)
          have hyin : y ∈ normBlock := by
            by_contra hyout
            exact ((hn y).mpr hyout).2 ⟨t, h, h0, hy⟩
          exact e (A.pair_unique h ht hyne.symm h0 hy (by decide) hyin)
        exact Or.inr (List.mem_filter.mpr ⟨mem_triples (A.triple h), by
          simp [hzero, pack_fits ht h (Ne.symm e)]⟩)) (by
      intro q hq
      have hq' : q ∈ outerPairs := by simpa using hq
      unfold outerPairs at hq'
      obtain ⟨hp, hn⟩ := List.mem_filter.mp hq'
      have hdis : Disjoint q normBlock := of_decide_eq_true hn
      unfold pairs at hp
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
      obtain ⟨x, _, y, ⟨_, hxy⟩, rfl⟩ := hp
      have hx : x ∉ normBlock := fun hx => Finset.disjoint_left.mp hdis (by simp) hx
      have hy : y ∉ normBlock := fun hy => Finset.disjoint_left.mp hdis (by simp) hy
      have hcov : A.Covered x y := by
        by_contra ha
        have hl : (cross A.leave normBlock).Adj x y := hcross ▸ (show A.leave.Adj x y from ⟨hxy.ne, ha⟩)
        exact hx (hl.2.mpr hy)
      obtain ⟨t, ht, hxt, hyt⟩ := hcov
      exact ⟨t, ht, by simp [Finset.insert_subset_iff, hxt, hyt]⟩)
  exact ⟨bs, List.mem_filter.mpr ⟨hb, maximalList_of_maximal A hm he⟩, he⟩


/-- Coverage by exactly one block, checked by scanning only the given blocks. -/
private def targetOK {m : ℕ} (ts : Blocks m) : Bool :=
  ts.all (fun t => t.card == 3) && (pairs m).all (fun q => (ts.filter (hits q)).length == 1)

private theorem and_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

private theorem exists_target {m : ℕ} {ts : Blocks m} (h : targetOK ts = true) :
    ∃ C : PSTS (Fin m), C.blocks = ts.toFinset ∧ C.Complete := by
  obtain ⟨hcard, hpair⟩ := and_true h
  have hp (x y : Fin m) (hne : x ≠ y) : ∃ t, ts.filter (hits {x,y}) = [t] := by
    have hk : ({x,y} : Finset (Fin m)) ∈ pairs m := by
      unfold pairs
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq]
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨x, y, h, rfl⟩
      · exact ⟨y, x, h, Finset.pair_comm y x⟩
    exact List.length_eq_one_iff.mp (by simpa using List.all_eq_true.mp hpair _ hk)
  have hits_iff (x y : Fin m) (t : Finset (Fin m)) : hits {x,y} t = true ↔ x ∈ t ∧ y ∈ t := by
    simp [hits, Finset.insert_subset_iff]
  let C : PSTS (Fin m) := ⟨ts.toFinset, (fun t ht => by
    simpa using List.all_eq_true.mp hcard t (List.mem_toFinset.mp ht)), (by
    intro s t x y hs ht hxy hxs hys hxt hyt
    obtain ⟨b, hb⟩ := hp x y hxy
    have eq (r : Finset (Fin m)) (hr : r ∈ ts.toFinset) (hx : x ∈ r) (hy : y ∈ r) : r = b := by
      have : r ∈ ts.filter (hits {x,y}) := List.mem_filter.mpr
        ⟨List.mem_toFinset.mp hr, (hits_iff _ _ _).mpr ⟨hx,hy⟩⟩
      simpa [hb] using this
    exact (eq s hs hxs hys).trans (eq t ht hxt hyt).symm)⟩
  refine ⟨C, rfl, fun x y hxy => ?_⟩
  obtain ⟨t, ht⟩ := hp x y hxy
  have ht' : t ∈ ts.filter (hits {x,y}) := by simp [ht]
  obtain ⟨hb, hp⟩ := List.mem_filter.mp ht'
  exact ⟨t, List.mem_toFinset.mpr hb, (hits_iff _ _ _).mp hp⟩

private def digits (n m code : ℕ) [NeZero m] (i : Fin n) : Fin m := Fin.ofNat m (code / m ^ i.val)

private def certOK {n m : ℕ} [NeZero m] (pool : List (Blocks m)) (bs : Blocks n)
    (cert : ℕ × ℕ) : Bool :=
  let f := digits n m cert.2
  decide (cert.1 < pool.length) && (decide (((List.finRange n).map f).Nodup) &&
    bs.all (fun t => decide (t.image f ∈ pool[cert.1]?.getD [])))

private def verify {α β : Type} (ok : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => ok a b && verify ok as bs
  | _, _ => false

private theorem verify_mem {α β : Type} {ok : α → β → Bool} {as : List α} {bs : List β}
    (h : verify ok as bs = true) {a : α} (ha : a ∈ as) : ∃ b ∈ bs, ok a b = true := by
  induction as generalizing bs with
  | nil => simp at ha
  | cons x xs ih =>
    cases bs with
    | nil => simp [verify] at h
    | cons y ys =>
      obtain ⟨hx, hrest⟩ := and_true h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨y, by simp, hx⟩
      · obtain ⟨b, hb, hok⟩ := ih hrest ha
        exact ⟨b, List.mem_cons_of_mem _ hb, hok⟩

private theorem embed_of_certificate {n m : ℕ} [NeZero m] {pool : List (Blocks m)}
    (hpool : pool.all targetOK = true) (A : PSTS (Fin n)) {bs : Blocks n}
    (he : bs.toFinset = A.blocks) {cert : ℕ × ℕ} (h : certOK pool bs cert = true) :
    ∃ C : PSTS (Fin m), C.Complete ∧ Nonempty (A.Embedding C) := by
  let f := digits n m cert.2
  obtain ⟨hi₀, hm⟩ := and_true h
  have hlt : cert.1 < pool.length := of_decide_eq_true hi₀
  obtain ⟨hi, hmap⟩ := and_true hm
  have hnd : ((List.finRange n).map f).Nodup := of_decide_eq_true hi
  have hinj : Function.Injective f := by
    rw [List.nodup_map_iff_inj_on] at hnd
    · exact fun i j e => hnd i (by simp) j (by simp) e
    · exact List.nodup_finRange _
  let F : Fin n ↪ Fin m := ⟨f, hinj⟩
  let ts := pool[cert.1]?.getD []
  have hmap' (t : Finset (Fin n)) (ht : t ∈ A.blocks) : t.image f ∈ ts.toFinset := by
    have ht' := List.mem_toFinset.mp (he.symm ▸ ht)
    exact List.mem_toFinset.mpr (of_decide_eq_true (List.all_eq_true.mp hmap t ht'))
  have ht : ts ∈ pool := by
    simp only [ts, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem _
  obtain ⟨C, hC, hcomplete⟩ := exists_target (List.all_eq_true.mp hpool _ ht)
  refine ⟨C, hcomplete, ⟨⟨F, ?_⟩⟩⟩
  intro t ht
  rw [hC, Finset.map_eq_image]
  exact hmap' t ht
/-- The 30 additional blocks of Lemma 7.3, using zero-based labels. -/
private def paperFifteen : Blocks 15 := [  {0,1,7}, {0,5,9}, {0,8,11}, {0,10,13}, {0,12,14}, {1,2,8}, {1,9,12},
  {1,10,14}, {1,11,13}, {2,3,9}, {2,7,13}, {2,10,12}, {2,11,14}, {3,4,10},
  {3,7,14}, {3,8,13}, {3,11,12}, {4,5,11}, {4,7,12}, {4,8,14}, {4,9,13},
  {5,7,10}, {5,8,12}, {5,13,14}, {6,7,11}, {6,8,10}, {6,9,14}, {6,12,13},
  {7,8,9}, {9,10,11}]
/-- The 49 additional blocks of Lemma 7.4, using zero-based labels. -/
private def paperNineteen : Blocks 19 := [  {0,3,16}, {0,4,17}, {0,5,13}, {0,6,12}, {0,7,10}, {0,8,9}, {0,11,18},
  {0,14,15}, {1,3,12}, {1,4,13}, {1,5,17}, {1,6,16}, {1,9,10}, {1,11,14},
  {1,15,18}, {2,7,9}, {2,8,10}, {2,11,15}, {2,12,16}, {2,13,17}, {2,14,18},
  {3,9,11}, {3,10,15}, {3,13,14}, {3,17,18}, {4,9,18}, {4,10,14}, {4,11,12},
  {4,15,16}, {5,9,14}, {5,10,18}, {5,11,16}, {5,12,15}, {6,9,15}, {6,10,11},
  {6,13,18}, {6,14,17}, {7,11,13}, {7,12,14}, {7,15,17}, {7,16,18}, {8,11,17},
  {8,12,18}, {8,13,15}, {8,14,16}, {9,12,13}, {9,16,17}, {10,12,17}, {10,13,16}]

private def targets1 : List (Blocks 3) := [
[  {0,1,2}]]
private def witnesses1 : List (ℕ × ℕ) := [  (0,0)]

private def targets3 : List (Blocks 7) := [
[  {0,1,3}, {0,2,6}, {0,4,5}, {1,2,4}, {1,5,6}, {2,3,5}, {3,4,6}]]
private def witnesses3 : List (ℕ × ℕ) := [  (0,154)]

private def targets4 : List (Blocks 9) := [
[  {0,1,2}, {0,3,6}, {0,4,8}, {0,5,7}, {1,3,8}, {1,4,7}, {1,5,6},
  {2,3,7}, {2,4,6}, {2,5,8}, {3,4,5}, {6,7,8}]]
private def witnesses4 : List (ℕ × ℕ) := [  (0,1542), (0,1566), (0,2358), (0,1710)]

private def targets6 : List (Blocks 13) := [
[  {0,1,4}, {0,2,7}, {0,3,12}, {0,5,11}, {0,6,8}, {0,9,10}, {1,2,5},
  {1,3,8}, {1,6,12}, {1,7,9}, {1,10,11}, {2,3,6}, {2,4,9}, {2,8,10},
  {2,11,12}, {3,4,7}, {3,5,10}, {3,9,11}, {4,5,8}, {4,6,11}, {4,10,12},
  {5,6,9}, {5,7,12}, {6,7,10}, {7,8,11}, {8,9,12}]]
private def witnesses6 : List (ℕ × ℕ) := [  (0,1917214), (0,962975), (0,2676635), (0,3546647), (0,3414827), (0,2861183), (0,1015703)]

private def targets7 : List (Blocks 15) := [
paperFifteen ++ [  {0,2,4}, {0,3,6}, {1,3,5}, {1,4,6}, {2,5,6}],
[  {0,1,2}, {0,3,4}, {0,5,6}, {0,7,8}, {0,9,10}, {0,11,12}, {0,13,14},
  {1,3,5}, {1,4,6}, {1,7,9}, {1,8,10}, {1,11,13}, {1,12,14}, {2,3,6},
  {2,4,5}, {2,7,10}, {2,8,9}, {2,11,14}, {2,12,13}, {3,7,11}, {3,8,12},
  {3,9,13}, {3,10,14}, {4,7,12}, {4,8,11}, {4,9,14}, {4,10,13}, {5,7,13},
  {5,8,14}, {5,9,11}, {5,10,12}, {6,7,14}, {6,8,13}, {6,9,12}, {6,10,11}]]
private def witnesses7 : List (ℕ × ℕ) := [  (0,38985555), (0,70879305), (0,26076645), (0,47339145), (0,38985135), (0,26076015), (0,70878885), (0,47338515),
  (0,61665555), (0,59539305), (0,59538885), (0,58678515), (0,61665135), (0,60096015), (0,58679145), (0,60096645),
  (0,72296805), (0,38276805), (0,38276385), (0,26784765), (0,26785395), (0,49465395), (0,72296385), (0,49464765),
  (0,57828645), (0,57923145), (0,58026885), (0,58027305), (0,57885135), (0,57828015), (0,57885555), (0,57922515),
  (0,58678431), (0,26784681), (0,58536681), (1,72353715), (0,26642931), (1,61722465), (0,61571055), (0,61570635),
  (0,58537395), (0,60049395), (0,59302635), (0,58536765), (0,59303055), (0,60048765), (0,26075931), (0,60095931),
  (0,57827931), (1,71644965), (0,49417431), (1,60304965), (0,72202305), (0,26643645), (0,49418145), (0,72201885),
  (0,38040135), (0,26643015), (0,38040555), (0,49417515), (0,47338431), (0,49464681), (0,57922431), (1,50382465),
  (0,60048681), (1,49673715)]

private def targets9 : List (Blocks 19) := [
[  {0,1,2}, {0,3,13}, {0,4,14}, {0,5,15}, {0,6,16}, {0,7,17}, {0,8,18},
  {0,9,10}, {0,11,12}, {1,3,16}, {1,4,17}, {1,5,18}, {1,6,13}, {1,7,14},
  {1,8,15}, {1,9,12}, {1,10,11}, {2,3,8}, {2,4,7}, {2,5,6}, {2,9,11},
  {2,10,12}, {2,13,16}, {2,14,17}, {2,15,18}, {3,4,5}, {3,6,7}, {3,9,18},
  {3,10,17}, {3,11,15}, {3,12,14}, {4,6,8}, {4,9,13}, {4,10,18}, {4,11,16},
  {4,12,15}, {5,7,8}, {5,9,14}, {5,10,13}, {5,11,17}, {5,12,16}, {6,9,15},
  {6,10,14}, {6,11,18}, {6,12,17}, {7,9,16}, {7,10,15}, {7,11,13}, {7,12,18},
  {8,9,17}, {8,10,16}, {8,11,14}, {8,12,13}, {13,14,15}, {13,17,18}, {14,16,18},
  {15,16,17}],
paperNineteen ++ [  {0,1,2}, {1,7,8}, {2,3,4}, {2,5,6}, {3,5,7}, {3,6,8}, {4,5,8},
  {4,6,7}]]
private def witnesses9 : List (ℕ × ℕ) := [  (0,124494369066), (1,109394596080), (1,141484839120), (1,73541231622), (0,108404677764), (1,141573978684), (1,109305456516), (1,105720614226),
  (0,123647543208), (1,108547770222), (1,124503752178), (1,73541108160), (0,106711026048), (1,142420804542), (1,106764978942), (1,106567440084),
  (0,91468160604), (1,124637461524), (1,108414060876), (1,105720490764), (0,90621334746), (1,126331113240), (1,106720409160), (1,106567316622),
  (1,73541231280), (1,141484839462), (1,109394596422), (0,124494369408), (1,105720613884), (1,109305456858), (1,141573979026), (0,108404678106),
  (1,73541107818), (1,124503752520), (1,108547770564), (0,123647543550), (1,106567439742), (1,106764979284), (1,142420804884), (0,106711026390),
  (1,105720490422), (1,108414061218), (1,124637461866), (0,91468160946), (1,106567316280), (1,106720409502), (1,126331113582), (0,90621335088),
  (0,124637461524), (1,109258540956), (1,141433232004), (1,73686669858), (0,108547770222), (1,141437923560), (1,109253849400), (1,105866052462),
  (1,73686669516), (1,141433232346), (1,109258541298), (0,124637461866), (1,105866052120), (1,109253849742), (1,141437923902), (0,108547770564),
  (0,141573978684), (1,75385506636), (1,73687163364), (1,141432738498), (0,142420804542), (1,73691854920), (1,75380815080), (1,139739086782),
  (1,141432738156), (1,73687163706), (1,75385506978), (0,141573979026), (1,139739086440), (1,75380815422), (1,73691855262), (0,142420804884),
  (0,109394596080), (1,139744271844), (1,105866545968), (1,109253355894), (0,126331113240), (1,105871237524), (1,139739580288), (1,75380321574),
  (1,109253355552), (1,105866546310), (1,139744272186), (0,109394596422), (1,75380321232), (1,139739580630), (1,105871237866), (0,126331113582),
  (0,124503752178), (1,109392250302), (1,141477801786), (1,73552960512), (0,108414060876), (1,141571632906), (1,109298419182), (1,105732343116),
  (1,73552960170), (1,141477802128), (1,109392250644), (0,124503752520), (1,105732342774), (1,109298419524), (1,141571633248), (0,108414061218),
  (0,141484839120), (1,75430076418), (1,73553454018), (1,141477308280), (0,142376234760), (1,73647285138), (1,74487073662), (1,122755530600),
  (1,141477307938), (1,73553454360), (1,75430076760), (0,141484839462), (1,122755530258), (1,74487074004), (1,73647285480), (0,142376235102),
  (0,109305456516), (1,139788841626), (1,105732836622), (1,109297925676), (0,126286543458), (1,105826667742), (1,122756147568), (1,74486456694),
  (1,109297925334), (1,105732836964), (1,139788841968), (0,109305456858), (1,74486456352), (1,122756147910), (1,105826668084), (0,126286543800),
  (0,123656926320), (1,108545424444), (1,124494369066), (1,73550491272), (0,106720409160), (1,142418458764), (1,106757941608), (1,106579168974),
  (1,73550490930), (1,124494369408), (1,108545424786), (0,123656926662), (1,106579168632), (1,106757941950), (1,142418459106), (0,106720409502),
  (0,140638013262), (1,74583250560), (1,73551108240), (1,124493752098), (0,140682583044), (1,74494110996), (1,73640247804), (1,124449182316),
  (1,124493751756), (1,73551108582), (1,74583250902), (0,140638013604), (1,124449181974), (1,73640248146), (1,74494111338), (0,140682583386),
  (0,106764978942), (1,142329319200), (1,106579662480), (1,106757448102), (0,123746065884), (1,108367145316), (1,124449799284), (1,73639630836),
  (1,106757447760), (1,106579662822), (1,142329319542), (0,106764979284), (1,73639630494), (1,124449799626), (1,108367145658), (0,123746066226),
  (0,91477543716), (1,124635115746), (1,108404677764), (1,105729873876), (0,90630717858), (1,126328767462), (1,106711026048), (1,106576699734),
  (1,105729873534), (1,108404678106), (1,124635116088), (0,91477544058), (1,106576699392), (1,106711026390), (1,126328767804), (0,90630718200),
  (0,92368939356), (1,122852324466), (1,105730490844), (1,108404060796), (0,92413509138), (1,122763184902), (1,105819630408), (1,108359491014),
  (1,108404060454), (1,105730491186), (1,122852324808), (0,92368939698), (1,108359490672), (1,105819630750), (1,122763185244), (0,92413509480),
  (0,90675287640), (1,126239627898), (1,106577316702), (1,106710409080), (0,91566683280), (1,124456836618), (1,108360107982), (1,105819013440),
  (1,106710408738), (1,106577317044), (1,126239628240), (0,90675287982), (1,105819013098), (1,108360108324), (1,124456836960), (0,91566683622)]
private theorem embed_of_search {n m : ℕ} [NeZero m] {pool : List (Blocks m)}
    {families : List (Blocks n)} {witnesses : List (ℕ × ℕ)}
    (hpool : pool.all targetOK = true) (hall : verify (certOK pool) families witnesses = true)
    (A : PSTS (Fin n)) (hA : ∃ bs ∈ families, bs.toFinset = A.blocks) :
    ∃ C : PSTS (Fin m), C.Complete ∧ Nonempty (A.Embedding C) := by
  obtain ⟨bs, hb, he⟩ := hA
  obtain ⟨w, _, hw⟩ := verify_mem hall hb
  exact embed_of_certificate hpool A he hw

private theorem leave_map_equiv {V X : Type*} (A : PSTS V) (e : V ≃ X) (x y : V) :
    (AHM.mapPSTS A e.toEmbedding).leave.Adj (e x) (e y) ↔ A.leave.Adj x y := by
  rw [PSTS.leave_adj, PSTS.leave_adj]
  change (e x ≠ e y ∧ ¬ (AHM.mapPSTS A e.toEmbedding).Covered (e.toEmbedding x) (e.toEmbedding y)) ↔ _
  rw [AHM.covered_mapPSTS_iff]
  simp

private theorem maximal_map_equiv {V X : Type*} {A : PSTS V} (h : A.Maximal) (e : V ≃ X) :
    (AHM.mapPSTS A e.toEmbedding).Maximal := by
  rw [PSTS.maximal_iff_no_triangle] at h ⊢
  rintro ⟨x, y, z, hxy, hyz, hzx⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  obtain ⟨z, rfl⟩ := e.surjective z
  exact h ⟨x,y,z, (leave_map_equiv A e x y).mp hxy, (leave_map_equiv A e y z).mp hyz,
    (leave_map_equiv A e z x).mp hzx⟩

private theorem embed_of_map {V X Y : Type*} (A : PSTS V) (e : V ↪ X) {C : PSTS Y}
    (h : Nonempty ((AHM.mapPSTS A e).Embedding C)) : Nonempty (A.Embedding C) := by
  obtain ⟨f⟩ := h
  refine ⟨⟨e.trans f.points, ?_⟩⟩
  intro t ht
  rw [← Finset.map_map]
  exact f.block_mem (AHM.mem_mapPSTS.mpr ⟨t, ht, rfl⟩)

private theorem relabelThree {V : Type*} {n : ℕ} [Fintype V] (hu : Fintype.card V = n)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ e : V ≃ Fin n, e a = x ∧ e b = y ∧ e c = z := by
  classical
  let e := Fintype.equivFinOfCardEq hu
  let f := e.trans (Equiv.swap (e a) x)
  have hf : f a = x := Equiv.swap_apply_left _ _
  let g := f.trans (Equiv.swap (f b) y)
  have hga : g a = x := by
    change Equiv.swap (f b) y (f a) = x
    rw [Equiv.swap_apply_of_ne_of_ne (f.injective.ne hab) (show f a ≠ y by rw [hf]; exact hxy), hf]
  have hgb : g b = y := Equiv.swap_apply_left _ _
  let h := g.trans (Equiv.swap (g c) z)
  refine ⟨h, ?_, ?_, Equiv.swap_apply_left _ _⟩
  · change Equiv.swap (g c) z (g a) = x
    rw [Equiv.swap_apply_of_ne_of_ne (g.injective.ne hac) (show g a ≠ z by rw [hga]; exact hxz), hga]
  · change Equiv.swap (g c) z (g b) = y
    rw [Equiv.swap_apply_of_ne_of_ne (g.injective.ne hbc) (show g b ≠ z by rw [hgb]; exact hyz), hgb]

private abbrev seed {n : ℕ} [NeZero n] : Finset (Fin n) := {0,1,2}

private def seedFamilies (n : ℕ) [NeZero n] : List (Blocks n) :=
  (search ((pairs n).map (·, false)) ((triples n).filter (fits seed)) [seed]).filter maximalList

private theorem mem_seedFamilies {n : ℕ} [NeZero n] (A : PSTS (Fin n)) (hm : A.Maximal)
    (ht : seed ∈ A.blocks) : ∃ bs ∈ seedFamilies n, bs.toFinset = A.blocks := by
  obtain ⟨bs, hb, he⟩ := search_complete A ((pairs n).map (·, false))
    ((triples n).filter (fits seed)) [seed] (by simpa) (by
      intro t h
      by_cases e : t = seed
      · simp [e]
      · exact Or.inr (List.mem_filter.mpr ⟨mem_triples (A.triple h), pack_fits ht h (Ne.symm e)⟩)) (by simp)
  exact ⟨bs, List.mem_filter.mpr ⟨hb, maximalList_of_maximal A hm he⟩, he⟩

private theorem seed_reduce {n m : ℕ} [NeZero n] (A : PSTS (Fin n)) (hm : A.Maximal)
    (h01 : (0 : Fin n) ≠ 1) (h02 : (0 : Fin n) ≠ 2) (h12 : (1 : Fin n) ≠ 2)
    (he : ∀ P : PSTS (Fin n), P.Maximal → seed ∈ P.blocks →
      ∃ C : PSTS (Fin m), C.Complete ∧ Nonempty (P.Embedding C)) :
    ∃ C : PSTS (Fin m), C.Complete ∧ Nonempty (A.Embedding C) := by
  obtain ⟨T, ht⟩ : ∃ T, T ∈ A.blocks := by
    by_contra! h
    apply A.maximal_iff_no_triangle.mp hm
    have hl (x y : Fin n) (hne : x ≠ y) : A.leave.Adj x y := by
      refine ⟨hne, ?_⟩
      rintro ⟨t, ht, _, _⟩
      exact h t ht
    exact ⟨0,1,2, hl _ _ h01, hl _ _ h12, hl _ _ h02.symm⟩
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp (A.triple ht)
  obtain ⟨e, hea, heb, hec⟩ := relabelThree (Fintype.card_fin n) hab hac hbc h01 h02 h12
  have hp : seed ∈ (AHM.mapPSTS A e.toEmbedding).blocks := by
    refine AHM.mem_mapPSTS.mpr ⟨_, ht, ?_⟩
    simp [seed, hea, heb, hec]
  obtain ⟨C, hC, h⟩ := he _ (maximal_map_equiv hm e) hp
  exact ⟨C, hC, embed_of_map A e.toEmbedding h⟩

section
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private theorem checked1 : verify (certOK targets1) (smallFamilies 1) witnesses1 = true := by decide +kernel
private theorem checked3 : verify (certOK targets3) (smallFamilies 3) witnesses3 = true := by decide +kernel
private theorem checked4 : verify (certOK targets4) (smallFamilies 4) witnesses4 = true := by decide +kernel
private theorem checked6 : verify (certOK targets6) (seedFamilies 6) witnesses6 = true := by decide +kernel
private theorem checked7 : verify (certOK targets7) (seedFamilies 7) witnesses7 = true := by decide +kernel

/-- One branch of the nine-point search, after choosing a block through the first required pair. -/
private def nineBranch (t : Finset (Fin 9)) : List (Blocks 9) :=
  (search (outerPairs.tail.map (·, true)) (nineCandidates.filter (fits t)) [t, normBlock]).filter maximalList

private theorem nineFamilies_split : nineFamilies =
    nineBranch {1,3,4} ++ (nineBranch {2,3,4} ++ (nineBranch {3,4,5} ++
      (nineBranch {3,4,6} ++ (nineBranch {3,4,7} ++ nineBranch {3,4,8})))) := by
  have hq : outerPairs = {3,4} :: outerPairs.tail := by decide +kernel
  have hn : ([normBlock] : Blocks 9).any (hits {3,4}) = false := by decide
  have hc : nineCandidates.filter (hits {3,4}) =
      [{1,3,4}, {2,3,4}, {3,4,5}, {3,4,6}, {3,4,7}, {3,4,8}] := by decide +kernel
  rewrite [nineFamilies, congrArg (List.map (·, true)) hq, List.map_cons, search]
  simp only [hn, Bool.false_eq_true, ite_false, ite_true, List.nil_append, List.filter_flatMap]
  rewrite [hc]
  change ([{1,3,4}, {2,3,4}, {3,4,5}, {3,4,6}, {3,4,7}, {3,4,8}] : Blocks 9).flatMap
    nineBranch = _
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

private theorem verify_split {α β : Type} {ok : α → β → Bool}
    {as cs : List α} {bs : List β} (n : ℕ)
    (h₁ : verify ok as (bs.take n) = true) (h₂ : verify ok cs (bs.drop n) = true) :
    verify ok (as ++ cs) bs = true := by
  suffices ∀ ys zs, verify ok as ys = true → verify ok cs zs = true →
      verify ok (as ++ cs) (ys ++ zs) = true by
    simpa only [List.take_append_drop] using this _ _ h₁ h₂
  clear h₁ h₂ n bs
  induction as with
  | nil =>
    intro ys zs h h'
    cases ys <;> simp_all [verify]
  | cons a as ih =>
    intro ys zs h h'
    cases ys with
    | nil => simp [verify] at h
    | cons y ys =>
      simp only [verify, Bool.and_eq_true] at h
      simpa only [List.cons_append, verify, h.1, Bool.true_and] using ih ys zs h.2 h'

private theorem checked9a :
    verify (certOK targets9) (nineBranch {1,3,4}) (witnesses9.take 24) = true := by decide +kernel
private theorem checked9b :
    verify (certOK targets9) (nineBranch {2,3,4}) ((witnesses9.drop 24).take 24) = true := by decide +kernel
private theorem checked9c :
    verify (certOK targets9) (nineBranch {3,4,5}) ((witnesses9.drop 48).take 48) = true := by decide +kernel
private theorem checked9d :
    verify (certOK targets9) (nineBranch {3,4,6}) ((witnesses9.drop 96).take 48) = true := by decide +kernel
private theorem checked9e :
    verify (certOK targets9) (nineBranch {3,4,7}) ((witnesses9.drop 144).take 48) = true := by decide +kernel
private theorem checked9f :
    verify (certOK targets9) (nineBranch {3,4,8}) (witnesses9.drop 192) = true := by decide +kernel

private theorem checked9 : verify (certOK targets9) nineFamilies witnesses9 = true := by
  rewrite [nineFamilies_split]
  refine verify_split 24 checked9a ?_
  refine verify_split 24 checked9b ?_
  refine verify_split 48 checked9c ?_
  refine verify_split 48 checked9d ?_
  exact verify_split 48 checked9e checked9f

/-- Lemma 7.3: the target order is absolute, not the number of new points. -/
theorem lemma7_3 {V : Type*} [Fintype V] (A : PSTS V) (hm : A.Maximal)
    (hu : Fintype.card V = 1 ∨ Fintype.card V = 3 ∨ Fintype.card V = 4 ∨
      Fintype.card V = 6 ∨ Fintype.card V = 7) :
    ∃ C : PSTS (Fin (2 * Fintype.card V + 1)), C.Complete ∧ Nonempty (A.Embedding C) := by
  have step {n : ℕ} (hn : Fintype.card V = n)
      (f : ∀ P : PSTS (Fin n), P.Maximal →
        ∃ C : PSTS (Fin (2*n+1)), C.Complete ∧ Nonempty (P.Embedding C)) :
      ∃ C : PSTS (Fin (2 * Fintype.card V + 1)), C.Complete ∧ Nonempty (A.Embedding C) := by
    let e := Fintype.equivFinOfCardEq hn
    obtain ⟨C, hc, he⟩ := f (AHM.mapPSTS A e.toEmbedding) (maximal_map_equiv hm e)
    rw [hn]
    exact ⟨C, hc, embed_of_map A e.toEmbedding he⟩
  rcases hu with h | h | h | h | h
  · exact step h (fun P hp => embed_of_search (by decide +kernel) checked1 P (mem_smallFamilies P hp))
  · exact step h (fun P hp => embed_of_search (by decide +kernel) checked3 P (mem_smallFamilies P hp))
  · exact step h (fun P hp => embed_of_search (by decide +kernel) checked4 P (mem_smallFamilies P hp))
  · exact step h (fun P hp => seed_reduce P hp (by decide) (by decide) (by decide)
      (fun Q hq ht => embed_of_search (by decide +kernel) checked6 Q (mem_seedFamilies Q hq ht)))
  · exact step h (fun P hp => seed_reduce P hp (by decide) (by decide) (by decide)
      (fun Q hq ht => embed_of_search (by decide +kernel) checked7 Q (mem_seedFamilies Q hq ht)))

/-- Lemma 7.4: normalize the sole block at a degree-six vertex, then use
complete pair certificates for the finite cases on the remaining vertices. -/
theorem lemma7_4 {V : Type*} [Fintype V] (A : PSTS V) (hm : A.Maximal)
    (hu : Fintype.card V = 9) (hd : maxDegree A.leave = 6) :
    ∃ C : PSTS (Fin 19), C.Complete ∧ Nonempty (A.Embedding C) := by
  classical
  obtain ⟨a, b, c, T, ht, hab, hac, hbc, hmem, hn, _, _, _, _⟩ := lemma7_2 A hm
    (by rw [hu]; decide) (by rw [hu]; decide) (hd.trans (by rw [hu]))
  obtain ⟨e, hea, heb, hec⟩ := relabelThree hu hab hac hbc (by decide : (0 : Fin 9) ≠ 1)
    (by decide : (0 : Fin 9) ≠ 2) (by decide : (1 : Fin 9) ≠ 2)
  let P := AHM.mapPSTS A e.toEmbedding
  have htmap : T.map e.toEmbedding = normBlock := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.apply_eq_iff_eq,
      exists_eq_right, hmem, normBlock, Finset.mem_insert, Finset.mem_singleton]
    rw [← hea, ← heb, ← hec]
    simp
  have htn : normBlock ∈ P.blocks := htmap ▸ AHM.mem_mapPSTS.mpr ⟨T, ht, rfl⟩
  have hN (y : Fin 9) : P.leave.Adj 0 y ↔ y ∉ normBlock := by
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← hea, leave_map_equiv, hn, ← htmap]
    simp
  obtain ⟨C, hc, he⟩ := embed_of_search (by decide +kernel) checked9 P
    (mem_nineFamilies P (maximal_map_equiv hm e) htn hN)
  exact ⟨C, hc, embed_of_map A e.toEmbedding he⟩

end

#print axioms lemma7_3
#print axioms lemma7_4

end BryantHorsley
