module

public import Alspach.StartDecomp
public import Mathlib.Data.List.GetD

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# Proof of `StartDecomp42` (Bryant–Horsley–Pettersson 2014, Lemma 42)

Vertices are numbered `0 … u-1` with `u = 2r+4`, `r ≥ 6`: `0 … 2r` is `ℤ_{2r+1}`, `2r+1` is `∞`,
`2r+2` is `x` and `2r+3` is `y`. `hp r i` lists the Walecki Hamilton cycle `H_i` of `ℤ_{2r+1} ∪ {∞}`:
position `0` is `∞`, position `p ≥ 1` is `i + w(p-1)` with the zigzag `w = 0, 1, -1, 2, -2, …`.
Every `ℤ`-edge of `H_i` has endpoint sum `2i` or `2i+1` mod `2r+1`, which separates the six cycles
`H_0 … H_5` and the matching (sum `2r`). The construction follows the paper's proof, except that
`x` and `y` are spliced in at other places, so that the `k`-cycle needs no case split on `k`:
`A` (the `u`-cycle) is `H_0` with `0, 1, -1` replaced by `0, x, 1, y, -1`; `B` (the path) is `H_1`
without the edge `4, -2`, plus `x–4` and `-2–y`; `Kf` (the `k`-cycle) is `x` plus `k-1` consecutive
vertices of `H_2` starting at `3`; `Qf` is `x, c, y`; `sig` is the matching. `H_3, H_4, H_5` are kept.
-/

open SimpleGraph

namespace Alspach.SD

/-! ### Walks in the complete graph from a vertex function -/

section Walks
variable {U : Type*}

def pathW (F : ℕ → U) : (n : ℕ) → (∀ j < n, F j ≠ F (j+1)) → (⊤ : SimpleGraph U).Walk (F 0) (F n)
  | 0, _ => Walk.nil
  | n+1, h => (pathW F n (fun j hj => h j (by omega))).concat ((top_adj _ _).2 (h n (by omega)))

theorem pathW_length (F : ℕ → U) : ∀ (n : ℕ) (h : ∀ j < n, F j ≠ F (j+1)),
    (pathW F n h).length = n
  | 0, _ => rfl
  | n+1, h => by rw [pathW, Walk.length_concat, pathW_length F n]

theorem pathW_support (F : ℕ → U) : ∀ (n : ℕ) (h : ∀ j < n, F j ≠ F (j+1)),
    (pathW F n h).support = (List.range (n+1)).map F
  | 0, _ => by simp [pathW]
  | n+1, h => by
    rw [pathW, Walk.support_concat, pathW_support F n, List.range_succ (n := n+1)]
    simp

theorem pathW_edges (F : ℕ → U) : ∀ (n : ℕ) (h : ∀ j < n, F j ≠ F (j+1)),
    (pathW F n h).edges = (List.range n).map (fun j => s(F j, F (j+1)))
  | 0, _ => by simp [pathW]
  | n+1, h => by
    rw [pathW, Walk.edges_concat, pathW_edges F n, List.range_succ (n := n)]
    simp

theorem pathW_isPath (F : ℕ → U) (n : ℕ) (h : ∀ j < n, F j ≠ F (j+1))
    (hinj : ∀ i j, i ≤ n → j ≤ n → F i = F j → i = j) : (pathW F n h).IsPath := by
  rw [Walk.isPath_def, pathW_support]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj hij
  simp only [List.mem_range] at hi hj
  exact hinj i j (by omega) (by omega) hij

def cycW (F : ℕ → U) (n : ℕ) (h : ∀ j < n - 1, F j ≠ F (j+1)) (h0 : F 0 ≠ F (n-1)) :
    (⊤ : SimpleGraph U).Walk (F 0) (F 0) :=
  Walk.cons ((top_adj _ _).2 h0) (pathW F (n-1) h).reverse

theorem cycW_isCycle (F : ℕ → U) (n : ℕ) (h : ∀ j < n - 1, F j ≠ F (j+1)) (h0 : F 0 ≠ F (n-1))
    (hn : 3 ≤ n) (hinj : ∀ i j, i < n → j < n → F i = F j → i = j) :
    (cycW F n h h0).IsCycle := by
  rw [cycW, Walk.cons_isCycle_iff]
  refine ⟨(pathW_isPath F _ _ (fun i j hi hj => hinj i j (by omega) (by omega))).reverse, ?_⟩
  rw [Walk.edges_reverse, List.mem_reverse, pathW_edges]
  simp only [List.mem_map, List.mem_range, not_exists, not_and]
  intro j hj he
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := hinj _ _ (by omega) (by omega) h1
    have := hinj _ _ (by omega) (by omega) h2
    omega
  · have := hinj _ _ (by omega) (by omega) h1
    omega

theorem cycW_length (F : ℕ → U) (n : ℕ) (h : ∀ j < n - 1, F j ≠ F (j+1)) (h0 : F 0 ≠ F (n-1))
    (hn : 1 ≤ n) : (cycW F n h h0).length = n := by
  rw [cycW, Walk.length_cons, Walk.length_reverse, pathW_length]
  omega

theorem cycW_support (F : ℕ → U) (n : ℕ) (h : ∀ j < n - 1, F j ≠ F (j+1)) (h0 : F 0 ≠ F (n-1))
    (hn : 1 ≤ n) (v : U) : v ∈ (cycW F n h h0).support ↔ ∃ j < n, F j = v := by
  rw [cycW, Walk.support_cons, Walk.support_reverse, List.mem_cons, List.mem_reverse,
    pathW_support]
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨j, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact Or.inr ⟨j, by omega, rfl⟩

theorem cycW_edges (F : ℕ → U) (n : ℕ) (h : ∀ j < n - 1, F j ≠ F (j+1)) (h0 : F 0 ≠ F (n-1))
    (e : Sym2 U) (he : e ∈ (cycW F n h h0).edges) :
    e = s(F 0, F (n-1)) ∨ ∃ j, j + 1 < n ∧ s(F j, F (j+1)) = e := by
  rw [cycW, Walk.edges_cons, List.mem_cons, Walk.edges_reverse, List.mem_reverse,
    pathW_edges] at he
  simp only [List.mem_map, List.mem_range] at he
  rcases he with rfl | ⟨j, hj, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨j, by omega, rfl⟩

/-- `e` is the image under `emb` of an edge `pq` with `p, q < u` satisfying `φ`. -/
def Good (emb : ℕ → U) (u : ℕ) (φ : ℕ → ℕ → Prop) (e : Sym2 U) : Prop :=
  ∃ p q, p < u ∧ q < u ∧ φ p q ∧ e = s(emb p, emb q)

theorem mkCycle [DecidableEq U] (emb : ℕ → U) (u : ℕ) (hinj : ∀ i j, i < u → j < u → emb i = emb j → i = j)
    (F : ℕ → ℕ) (n : ℕ) (hn : 3 ≤ n) (hlt : ∀ j < n, F j < u)
    (hF : ∀ i j, i < n → j < n → F i = F j → i = j) (φ : ℕ → ℕ → Prop)
    (hφ : ∀ j, j + 1 < n → φ (F j) (F (j+1))) (hφ0 : φ (F 0) (F (n-1))) :
    ∃ (a : U) (W : (⊤ : SimpleGraph U).Walk a a), W.IsCycle ∧ W.length = n ∧
      (∀ v, v ∈ W.support ↔ ∃ j < n, emb (F j) = v) ∧
      ∀ e ∈ W.edges.toFinset, Good emb u φ e := by
  have hG : ∀ i j, i < n → j < n → emb (F i) = emb (F j) → i = j := fun i j hi hj h =>
    hF i j hi hj (hinj _ _ (hlt i hi) (hlt j hj) h)
  have h1 : ∀ j < n - 1, (fun j => emb (F j)) j ≠ (fun j => emb (F j)) (j+1) := by
    intro j hj he
    have := hG j (j+1) (by omega) (by omega) he
    omega
  have h0 : (fun j => emb (F j)) 0 ≠ (fun j => emb (F j)) (n-1) := by
    intro he
    have := hG 0 (n-1) (by omega) (by omega) he
    omega
  refine ⟨_, cycW (fun j => emb (F j)) n h1 h0, cycW_isCycle _ n h1 h0 hn hG,
    cycW_length _ n h1 h0 (by omega), cycW_support _ n h1 h0 (by omega), ?_⟩
  intro e he
  rw [List.mem_toFinset] at he
  rcases cycW_edges _ n h1 h0 e he with rfl | ⟨j, hj, rfl⟩
  · exact ⟨F 0, F (n-1), hlt 0 (by omega), hlt _ (by omega), hφ0, rfl⟩
  · exact ⟨F j, F (j+1), hlt j (by omega), hlt _ hj, hφ j hj, rfl⟩

theorem mkPath [DecidableEq U] (emb : ℕ → U) (u : ℕ) (hinj : ∀ i j, i < u → j < u → emb i = emb j → i = j)
    (F : ℕ → ℕ) (n : ℕ) (hlt : ∀ j ≤ n, F j < u)
    (hF : ∀ i j, i ≤ n → j ≤ n → F i = F j → i = j) (φ : ℕ → ℕ → Prop)
    (hφ : ∀ j < n, φ (F j) (F (j+1))) (s t : U) (hs : emb (F 0) = s) (ht : emb (F n) = t) :
    ∃ W : (⊤ : SimpleGraph U).Walk s t, W.IsPath ∧ W.length = n ∧
      ∀ e ∈ W.edges.toFinset, Good emb u φ e := by
  subst hs ht
  have hG : ∀ i j, i ≤ n → j ≤ n → emb (F i) = emb (F j) → i = j := fun i j hi hj h =>
    hF i j hi hj (hinj _ _ (hlt i hi) (hlt j hj) h)
  have h1 : ∀ j < n, (fun j => emb (F j)) j ≠ (fun j => emb (F j)) (j+1) := by
    intro j hj he
    have := hG j (j+1) (by omega) (by omega) he
    omega
  refine ⟨pathW (fun j => emb (F j)) n h1, pathW_isPath _ n h1 hG, pathW_length _ n h1, ?_⟩
  intro e he
  rw [List.mem_toFinset, pathW_edges] at he
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨j, hj, rfl⟩ := he
  exact ⟨F j, F (j+1), hlt j (by omega), hlt _ (by omega), hφ j hj, rfl⟩

theorem disj_good (emb : ℕ → U) (u : ℕ) (hinj : ∀ i j, i < u → j < u → emb i = emb j → i = j)
    {φ ψ : ℕ → ℕ → Prop} {A B : Finset (Sym2 U)}
    (hA : ∀ e ∈ A, Good emb u φ e) (hB : ∀ e ∈ B, Good emb u ψ e)
    (hd : ∀ p q p' q', φ p q → ψ p' q' → (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') → False) :
    Disjoint A B := by
  rw [Finset.disjoint_left]
  intro e ha hb
  obtain ⟨p, q, hp, hq, h1, rfl⟩ := hA e ha
  obtain ⟨p', q', hp', hq', h2, he⟩ := hB _ hb
  rcases Sym2.eq_iff.1 he with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact hd p q p' q' h1 h2 (Or.inl ⟨hinj _ _ hp hp' e1, hinj _ _ hq hq' e2⟩)
  · exact hd p q p' q' h1 h2 (Or.inr ⟨hinj _ _ hp hq' e1, hinj _ _ hq hp' e2⟩)

theorem exists_emb [Fintype U] [DecidableEq U] (x y : U) (hxy : x ≠ y) :
    ∃ emb : ℕ → U,
      (∀ i j, i < Fintype.card U → j < Fintype.card U → emb i = emb j → i = j) ∧
      (∀ v, ∃ j < Fintype.card U, emb j = v) ∧
      emb (Fintype.card U - 2) = x ∧ emb (Fintype.card U - 1) = y := by
  set S : Finset U := (Finset.univ.erase x).erase y with hS
  have hxS : x ∉ S := by simp [hS]
  have hyS : y ∉ S := by simp [hS]
  have h2 : 2 ≤ Fintype.card U := by
    have := Finset.card_le_univ ({x, y} : Finset U)
    rwa [Finset.card_pair hxy] at this
  have hSc : S.card + 2 = Fintype.card U := by
    rw [hS, Finset.card_erase_of_mem (by simp [hxy.symm]),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  set L : List U := S.toList ++ [x, y] with hL
  have hLlen : L.length = Fintype.card U := by
    simp [hL, Finset.length_toList]
    omega
  have hLnd : L.Nodup := by
    rw [hL, List.nodup_append]
    refine ⟨S.nodup_toList, by simp [hxy], ?_⟩
    intro a ha b hb
    simp only [Finset.mem_toList] at ha
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl
    · exact fun h => hxS (h ▸ ha)
    · exact fun h => hyS (h ▸ ha)
  have hlenS : S.toList.length = Fintype.card U - 2 := by
    rw [Finset.length_toList]; omega
  refine ⟨fun j => L.getD j x, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj h
    rw [← hLlen] at hi hj
    simp only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
    exact (List.Nodup.getElem_inj_iff hLnd).1 h
  · intro v
    have hv : v ∈ L := by
      by_cases hvx : v = x
      · simp [hL, hvx]
      by_cases hvy : v = y
      · simp [hL, hvy]
      simp [hL, hS, hvx, hvy]
    obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv
    exact ⟨j, hLlen ▸ hj, by simp only [List.getD_eq_getElem _ _ hj, hjv]⟩
  · show L.getD _ x = x
    rw [hL, List.getD_append_right _ _ _ _ (by omega), hlenS]
    simp
  · show L.getD _ x = y
    rw [hL, List.getD_append_right _ _ _ _ (by omega), hlenS,
      show Fintype.card U - 1 - (Fintype.card U - 2) = 1 by omega]
    simp

end Walks

/-! ### The numbered construction -/

/-- Zigzag: position `j` of the Walecki path of `ℤ_{2r+1}` started at `i`. -/
def z (r i j : ℕ) : ℕ :=
  if j % 2 = 1 then i + (j+1)/2 else if j/2 ≤ i then i - j/2 else i + (2*r+1) - j/2

/-- The Walecki Hamilton cycle `H_i` of `ℤ_{2r+1} ∪ {∞}`, `∞ = 2r+1` at position 0. -/
def hp (r i p : ℕ) : ℕ := if p = 0 then 2*r+1 else z r i (p-1)

/-- The edge classes of `H_i`. -/
def phiCls (r i p q : ℕ) : Prop :=
  (p = 2*r+1 ∧ (q = i ∨ q = i+r+1)) ∨ (q = 2*r+1 ∧ (p = i ∨ p = i+r+1)) ∨
  (p ≤ 2*r ∧ q ≤ 2*r ∧ (p+q = 2*i ∨ p+q = 2*i+1 ∨ p+q = 2*i+2*r+1 ∨ p+q = 2*i+2*r+2))

section Nat
variable {r : ℕ}

theorem hp_le (hr : 6 ≤ r) {i : ℕ} (hi : i ≤ 5) (p : ℕ) (hp' : p ≤ 2*r+1) : hp r i p ≤ 2*r+1 := by
  unfold hp z; split_ifs <;> first | contradiction | omega

theorem hp_inj (hr : 6 ≤ r) {i : ℕ} (hi : i ≤ 5) (p p' : ℕ) (h1 : p ≤ 2*r+1) (h2 : p' ≤ 2*r+1)
    (h : hp r i p = hp r i p') : p = p' := by
  unfold hp z at h; split_ifs at h <;> first | contradiction | omega

theorem hp_phi (hr : 6 ≤ r) {i : ℕ} (hi : i ≤ 5) (p : ℕ) (h1 : p + 1 < 2*r+2) :
    phiCls r i (hp r i p) (hp r i (p+1)) := by
  unfold phiCls hp z; split_ifs <;> first | contradiction | omega

theorem hp_phi0 (hr : 6 ≤ r) {i : ℕ} (hi : i ≤ 5) :
    phiCls r i (hp r i 0) (hp r i (2*r+1)) := by
  unfold phiCls hp z; split_ifs <;> first | contradiction | omega

theorem phiCls_symm {i p q : ℕ} (h : phiCls r i p q) : phiCls r i q p := by
  unfold phiCls at *; omega

/-- Cyclically adjacent positions of `H_i` span an edge of class `i`. -/
theorem hp_adj (hr : 6 ≤ r) {i : ℕ} (hi : i ≤ 5) (p q : ℕ) (hpq : p ≤ 2*r+1 ∧ q ≤ 2*r+1 ∧
    (q = p+1 ∨ p = q+1 ∨ (p = 2*r+1 ∧ q = 0) ∨ (p = 0 ∧ q = 2*r+1))) :
    phiCls r i (hp r i p) (hp r i q) := by
  obtain ⟨hp1, hq1, h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hpq
  · subst h; exact hp_phi hr hi p (by omega)
  · subst h; exact phiCls_symm (hp_phi hr hi q (by omega))
  · exact phiCls_symm (hp_phi0 hr hi)
  · exact hp_phi0 hr hi

theorem hp_ne_big (hr : 6 ≤ r) {i : ℕ} (hi : i ≤ 5) (p c : ℕ) (hp' : p ≤ 2*r+1)
    (hc : 2*r+2 ≤ c) : hp r i p ≠ c := by
  have := hp_le hr hi p hp'; omega

theorem hp_surj (hr : 6 ≤ r) {i : ℕ} (hi : i ≤ 5) (v : ℕ) (hv : v ≤ 2*r+1) :
    ∃ p < 2*r+2, hp r i p = v := by
  by_cases h0 : v = 2*r+1
  · exact ⟨0, by omega, by unfold hp; split_ifs <;> first | contradiction | omega⟩
  by_cases h1 : v = i
  · exact ⟨1, by omega, by unfold hp z; split_ifs <;> first | contradiction | omega⟩
  by_cases h2 : i < v ∧ v ≤ i + r
  · exact ⟨2*(v-i), by omega, by unfold hp z; split_ifs <;> first | contradiction | omega⟩
  by_cases h3 : v < i
  · exact ⟨2*(i-v)+1, by omega, by unfold hp z; split_ifs <;> first | contradiction | omega⟩
  · exact ⟨2*(i+2*r+1-v)+1, by omega, by unfold hp z; split_ifs <;> first | contradiction | omega⟩

/-- Closes the goals left by `split_ifs` in the structure lemmas below. -/
macro "stac" : tactic => `(tactic| first
  | contradiction
  | omega
  | exact Or.inl (hp_adj ‹6 ≤ _› (by omega) _ _ (by omega))
  | exact Nat.lt_of_le_of_lt (hp_le ‹6 ≤ _› (by omega) _ (by omega)) (by omega))

-- Closes the goals left by `split_ifs at h` in the injectivity lemmas below.
set_option hygiene false in
macro "itac" : tactic => `(tactic| first
  | contradiction
  | omega
  | exact absurd h (hp_ne_big ‹6 ≤ _› (by omega) _ _ (by omega) (by omega))
  | exact absurd h.symm (hp_ne_big ‹6 ≤ _› (by omega) _ _ (by omega) (by omega))
  | (have := hp_inj ‹6 ≤ _› (by omega) _ _ (by omega) (by omega) h; omega))

/-- The `u`-cycle: `H_0` with the path `0, 1, -1` replaced by `0, x, 1, y, -1`
(positions `1, 2, 3` of `H_0` hold `0, 1, -1`). -/
def A (r t : ℕ) : ℕ :=
  if t = 0 then 2*r+2 else if t = 1 then hp r 0 2 else if t = 2 then 2*r+3 else
  if t = 3 then hp r 0 3 else if t ≤ 2*r+1 then hp r 0 t else if t = 2*r+2 then hp r 0 0 else hp r 0 1

def phiA (r p q : ℕ) : Prop :=
  phiCls r 0 p q ∨ (p = 2*r+2 ∧ q = hp r 0 2) ∨ (p = hp r 0 2 ∧ q = 2*r+3) ∨
  (p = 2*r+3 ∧ q = hp r 0 3) ∨ (p = 2*r+2 ∧ q = hp r 0 1)

theorem A_lt (hr : 6 ≤ r) (t : ℕ) (ht : t < 2*r+4) : A r t < 2*r+4 := by
  unfold A; split_ifs <;> stac

theorem A_inj (hr : 6 ≤ r) (s t : ℕ) (hs : s < 2*r+4) (ht : t < 2*r+4) (h : A r s = A r t) :
    s = t := by
  unfold A at h; split_ifs at h <;> itac

theorem A_phi (hr : 6 ≤ r) (j : ℕ) (hj : j + 1 < 2*r+4) : phiA r (A r j) (A r (j+1)) := by
  unfold phiA A; split_ifs <;> stac

theorem A_phi0 (hr : 6 ≤ r) : phiA r (A r 0) (A r (2*r+4-1)) := by
  unfold phiA A; split_ifs <;> stac

/-- The `(u-1)`-path from `x` to `y`: `H_1` without the edge `4, -2` (positions 6, 7), with `x–4`
and `-2–y`: `x`, positions `6, 5, …, 0`, positions `2r+1, …, 7`, `y`. -/
def B (r t : ℕ) : ℕ :=
  if t = 0 then 2*r+2 else if t = 1 then hp r 1 6 else if t ≤ 7 then hp r 1 (7 - t) else
  if t ≤ 2*r+1 then hp r 1 (2*r+9 - t) else if t = 2*r+2 then hp r 1 7 else 2*r+3

def phiB (r p q : ℕ) : Prop :=
  phiCls r 1 p q ∨ (p = 2*r+2 ∧ q = hp r 1 6) ∨ (p = hp r 1 7 ∧ q = 2*r+3)

theorem B_lt (hr : 6 ≤ r) (t : ℕ) (ht : t ≤ 2*r+3) : B r t < 2*r+4 := by
  unfold B; split_ifs <;> stac

theorem B_inj (hr : 6 ≤ r) (s t : ℕ) (hs : s ≤ 2*r+3) (ht : t ≤ 2*r+3) (h : B r s = B r t) :
    s = t := by
  unfold B at h; split_ifs at h <;> itac

theorem B_phi (hr : 6 ≤ r) (j : ℕ) (hj : j < 2*r+3) : phiB r (B r j) (B r (j+1)) := by
  unfold phiB B; split_ifs <;> stac

theorem B_zero : B r 0 = 2*r+2 := by simp [B]

theorem B_last (hr : 6 ≤ r) : B r (2*r+3) = 2*r+3 := by
  unfold B; split_ifs <;> first | rfl | contradiction | omega

/-- The `k`-cycle: `x` followed by `k-1` consecutive vertices of `H_2` from position 2
(the vertex `3`), wrapping round through `∞`. -/
def Kf (r t : ℕ) : ℕ :=
  if t = 0 then 2*r+2 else if t = 1 then hp r 2 2 else if t ≤ 2*r then hp r 2 (t+1) else
  if t = 2*r+1 then hp r 2 0 else hp r 2 1

def phiK (r b p q : ℕ) : Prop :=
  phiCls r 2 p q ∨ (p = 2*r+2 ∧ q = hp r 2 2) ∨ (p = 2*r+2 ∧ q = b)

/-- The middle vertex of the 2-path `x, c, y`. -/
def cv (r k : ℕ) : ℕ := if k = 2*r+3 then 5 else 2

theorem Kf_lt (hr : 6 ≤ r) (t : ℕ) (ht : t ≤ 2*r+2) : Kf r t < 2*r+4 := by
  unfold Kf; split_ifs <;> stac

theorem Kf_inj (hr : 6 ≤ r) (s t : ℕ) (hs : s ≤ 2*r+2) (ht : t ≤ 2*r+2) (h : Kf r s = Kf r t) :
    s = t := by
  unfold Kf at h; split_ifs at h <;> itac

theorem Kf_phi (hr : 6 ≤ r) (b j : ℕ) (hj : j + 1 ≤ 2*r+2) : phiK r b (Kf r j) (Kf r (j+1)) := by
  unfold phiK Kf; split_ifs <;> stac

theorem Kf_zero : Kf r 0 = 2*r+2 := by simp [Kf]

/-- Values of `H_0`, `H_1`, `H_2` at the positions the construction names. -/
theorem hp_vals (hr : 6 ≤ r) :
    hp r 0 1 = 0 ∧ hp r 0 2 = 1 ∧ hp r 0 3 = 2*r ∧ hp r 1 6 = 4 ∧ hp r 1 7 = 2*r-1 ∧
    hp r 2 1 = 2 ∧ hp r 2 2 = 3 ∧ hp r 2 3 = 1 ∧ hp r 2 4 = 4 ∧ hp r 2 5 = 0 ∧
    hp r 2 6 = 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (unfold hp z; split_ifs <;> first | contradiction | omega)

/-- The far end `b` of the `k`-cycle's path in `H_2` avoids `x`'s other neighbours. -/
theorem Kf_last (hr : 6 ≤ r) (k : ℕ) (hk6 : 6 ≤ k) (hk : k ≤ 2*r+3) :
    Kf r (k-1) ≤ 2*r+1 ∧ Kf r (k-1) ≠ 0 ∧ Kf r (k-1) ≠ 1 ∧ Kf r (k-1) ≠ 3 ∧
      Kf r (k-1) ≠ 4 ∧ Kf r (k-1) ≠ cv r k := by
  obtain ⟨-, -, -, -, -, v1, v2, v3, v4, v5, v6⟩ := hp_vals hr
  -- `Kf r (k-1) = hp r 2 q` with `q ∈ [6, 2r+1] ∪ {0, 1}`
  obtain ⟨q, hq, hqk, hb⟩ : ∃ q, q ≤ 2*r+1 ∧
      ((6 ≤ q ∧ k ≤ 2*r+1) ∨ (q = 0 ∧ k = 2*r+2) ∨ (q = 1 ∧ k = 2*r+3)) ∧
      Kf r (k-1) = hp r 2 q := by
    unfold Kf
    split_ifs
    all_goals first
      | contradiction
      | omega
      | exact ⟨_, by omega, by omega, rfl⟩
  have ne : ∀ q', q' ≤ 2*r+1 → q' ≠ q → hp r 2 q ≠ hp r 2 q' := fun q' hq' hne h =>
    hne (hp_inj hr (by omega) _ _ hq' hq h.symm)
  rw [hb]
  refine ⟨hp_le hr (by omega) q hq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← v5]; exact ne 5 (by omega) (by omega)
  · rw [← v3]; exact ne 3 (by omega) (by omega)
  · rw [← v2]; exact ne 2 (by omega) (by omega)
  · rw [← v4]; exact ne 4 (by omega) (by omega)
  · unfold cv
    split_ifs with hk'
    · rw [← v6]; exact ne 6 (by omega) (by omega)
    · rw [← v1]; exact ne 1 (by omega) (by omega)

theorem cv_val (r k : ℕ) : cv r k = 2 ∨ cv r k = 5 := by
  unfold cv; split_ifs <;> simp

/-- The 2-path `x, c, y`. -/
def Qf (r k t : ℕ) : ℕ := if t = 0 then 2*r+2 else if t = 1 then cv r k else 2*r+3

def phiQ (r c p q : ℕ) : Prop := (p = 2*r+2 ∧ q = c) ∨ (p = c ∧ q = 2*r+3)

/-- The perfect matching: `j ↔ 2r - j` on `ℤ_{2r+1}`, `r ↔ ∞`, `x ↔ y`. -/
def sig (r j : ℕ) : ℕ :=
  if j = r then 2*r+1 else if j ≤ 2*r then 2*r - j else if j = 2*r+1 then r else
  if j = 2*r+2 then 2*r+3 else 2*r+2

def phiI (r p q : ℕ) : Prop :=
  (p = 2*r+1 ∧ q = r) ∨ (p = r ∧ q = 2*r+1) ∨ (p = 2*r+2 ∧ q = 2*r+3) ∨
  (p = 2*r+3 ∧ q = 2*r+2) ∨ (p ≤ 2*r ∧ q ≤ 2*r ∧ p + q = 2*r)

theorem sig_facts (j : ℕ) (hj : j < 2*r+4) :
    sig r j < 2*r+4 ∧ sig r j ≠ j ∧ sig r (sig r j) = j ∧ phiI r j (sig r j) := by
  unfold sig phiI; split_ifs <;> first | contradiction | omega

end Nat

/-! ### Assembly -/

set_option maxHeartbeats 2000000 in
theorem startDecomp42 : StartDecomp42.{v} := by
  intro U _ _ k x y u K hu h16 hk6 hku hxy
  obtain ⟨t, ht⟩ := hu
  obtain ⟨r, hr⟩ : ∃ r, u = 2*r+4 := ⟨t - 2, by omega⟩
  have hr6 : 6 ≤ r := by omega
  have hcard : Fintype.card U = 2*r+4 := hr
  obtain ⟨emb, hinj, hsurj, hx, hy⟩ := exists_emb x y hxy
  rw [hcard] at hinj hsurj hx hy
  have hx' : emb (2*r+2) = x := by rw [show 2*r+2 = 2*r+4-2 by omega]; exact hx
  have hy' : emb (2*r+3) = y := by rw [show 2*r+3 = 2*r+4-1 by omega]; exact hy
  have hk : k ≤ 2*r+3 := by omega
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := Kf_last hr6 k hk6 hk
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11⟩ := hp_vals hr6
  have hc := cv_val r k
  -- the u-cycle
  obtain ⟨a, H, hHc, hHl, -, gH⟩ := mkCycle emb (2*r+4) hinj (A r) (2*r+4) (by omega)
    (A_lt hr6) (A_inj hr6) (phiA r) (A_phi hr6) (A_phi0 hr6)
  -- the (u-1)-path
  obtain ⟨P, hPp, hPl, gP⟩ := mkPath emb (2*r+4) hinj (B r) (2*r+3) (B_lt hr6) (B_inj hr6)
    (phiB r) (B_phi hr6) x y (by rw [B_zero]; exact hx') (by rw [B_last hr6]; exact hy')
  -- the k-cycle
  obtain ⟨b, C, hCc, hCl, -, gC⟩ := mkCycle emb (2*r+4) hinj (Kf r) k (by omega)
    (fun j hj => Kf_lt hr6 j (by omega)) (fun i j hi hj => Kf_inj hr6 i j (by omega) (by omega))
    (phiK r (Kf r (k-1))) (fun j hj => Kf_phi hr6 _ j (by omega))
    (by rw [Kf_zero]; exact Or.inr (Or.inr ⟨rfl, rfl⟩))
  -- the three (u-2)-cycles H_3, H_4, H_5
  have cyc : ∀ i, i ≤ 5 → ∃ (a : U) (W : (⊤ : SimpleGraph U).Walk a a), W.IsCycle ∧
      (∀ v, v ∈ W.support ↔ v ≠ x ∧ v ≠ y) ∧
      ∀ e ∈ W.edges.toFinset, Good emb (2*r+4) (phiCls r i) e := by
    intro i hi
    obtain ⟨a, W, hWc, -, hWs, gW⟩ := mkCycle emb (2*r+4) hinj (hp r i) (2*r+2) (by omega)
      (fun j hj => by have := hp_le hr6 hi j (by omega); omega)
      (fun p q _ _ => hp_inj hr6 hi p q (by omega) (by omega)) (phiCls r i)
      (fun j hj => hp_phi hr6 hi j hj)
      (by rw [show 2*r+2-1 = 2*r+1 by omega]; exact hp_phi0 hr6 hi)
    refine ⟨a, W, hWc, fun v => ?_, gW⟩
    rw [hWs]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hle := hp_le hr6 hi j (by omega)
      rw [← hx', ← hy']
      constructor
      · intro h; have := hinj _ _ (by omega) (by omega) h; omega
      · intro h; have := hinj _ _ (by omega) (by omega) h; omega
    · rintro ⟨hvx, hvy⟩
      obtain ⟨p, hpu, rfl⟩ := hsurj v
      have hp2 : p ≤ 2*r+1 := by
        by_contra hcon
        rcases (show p = 2*r+2 ∨ p = 2*r+3 by omega) with rfl | rfl
        · exact hvx hx'
        · exact hvy hy'
      obtain ⟨j, hj, hjp⟩ := hp_surj hr6 hi p hp2
      exact ⟨j, hj, by rw [hjp]⟩
  obtain ⟨c3, C1, h1c, h1s, g1⟩ := cyc 3 (by omega)
  obtain ⟨c4, C2, h2c, h2s, g2⟩ := cyc 4 (by omega)
  obtain ⟨c5, C3, h3c, h3s, g3⟩ := cyc 5 (by omega)
  -- the 2-path x, c, y
  obtain ⟨Q, hQp, hQl, gQ⟩ := mkPath emb (2*r+4) hinj (Qf r k) 2
    (fun j hj => by unfold Qf; split_ifs <;> first | contradiction | omega)
    (fun i j hi hj h => by unfold Qf at h; split_ifs at h <;> first | contradiction | omega)
    (phiQ r (cv r k)) (fun j hj => by unfold phiQ Qf; split_ifs <;> first | contradiction | omega) x y
    (by simp [Qf, hx']) (by simp [Qf, hy'])
  -- the perfect matching
  set I : Finset (Sym2 U) := (Finset.range (2*r+4)).image (fun j => s(emb j, emb (sig r j)))
    with hI
  have gI : ∀ e ∈ I, Good emb (2*r+4) (phiI r) e := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 he
    rw [Finset.mem_range] at hj
    obtain ⟨h1, -, -, h4⟩ := sig_facts (r := r) j hj
    exact ⟨j, sig r j, hj, h1, h4, rfl⟩
  refine ⟨I, _, _, _, _, _, H, P, C, C1, C2, C3, Q, ?_, ?_, hHc, by rw [hHl]; omega, hPp,
    by rw [hPl]; omega, hCc, hCl, h1c, h2c, h3c, h1s, h2s, h3s, hQp, hQl, ?_⟩
  · intro f hf
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hf
    rw [Finset.mem_range] at hj
    obtain ⟨h1, h2, -, -⟩ := sig_facts (r := r) j hj
    rw [SimpleGraph.mem_edgeSet, top_adj]
    intro h
    exact h2 (hinj _ _ hj h1 h).symm
  · intro v
    obtain ⟨p, hpu, rfl⟩ := hsurj v
    obtain ⟨h1, -, h3, -⟩ := sig_facts (r := r) p hpu
    refine ⟨s(emb p, emb (sig r p)),
      ⟨Finset.mem_image.2 ⟨p, Finset.mem_range.2 hpu, rfl⟩, Sym2.mem_mk_left _ _⟩, ?_⟩
    rintro f ⟨hf, hvf⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hf
    rw [Finset.mem_range] at hj
    obtain ⟨g1, -, g3, -⟩ := sig_facts (r := r) j hj
    rcases Sym2.mem_iff.1 hvf with h | h
    · rw [hinj _ _ hpu hj h]
    · have hpj := hinj _ _ hpu g1 h
      subst hpj
      rw [g3, Sym2.eq_swap]
  · generalize Kf r (k-1) = bb at gC hb1 hb2 hb3 hb4 hb5 hb6
    generalize cv r k = cc at gQ hc hb6
    simp only [List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    and_intros
    · exact disj_good emb _ hinj gI gH (fun p q p' q' h1 h2 h3 => by
        simp only [phiI, phiA, phiB, phiK, phiQ, phiCls] at h1 h2; omega)
    · exact disj_good emb _ hinj gI gP (fun p q p' q' h1 h2 h3 => by
        simp only [phiI, phiA, phiB, phiK, phiQ, phiCls] at h1 h2; omega)
    · exact disj_good emb _ hinj gI gC (fun p q p' q' h1 h2 h3 => by
        simp only [phiI, phiA, phiB, phiK, phiQ, phiCls] at h1 h2; omega)
    · exact disj_good emb _ hinj gI g1 (fun p q p' q' h1 h2 h3 => by
        simp only [phiI, phiA, phiB, phiK, phiQ, phiCls] at h1 h2; omega)
    · exact disj_good emb _ hinj gI g2 (fun p q p' q' h1 h2 h3 => by
        simp only [phiI, phiA, phiB, phiK, phiQ, phiCls] at h1 h2; omega)
    · exact disj_good emb _ hinj gI g3 (fun p q p' q' h1 h2 h3 => by
        simp only [phiI, phiA, phiB, phiK, phiQ, phiCls] at h1 h2; omega)
    · exact disj_good emb _ hinj gI gQ (fun p q p' q' h1 h2 h3 => by
        simp only [phiI, phiA, phiB, phiK, phiQ, phiCls] at h1 h2; omega)
    · exact disj_good emb _ hinj gH gP (fun p q p' q' h1 h2 h3 => by
        simp only [phiI, phiA, phiB, phiK, phiQ, phiCls] at h1 h2; omega)
    · exact disj_good emb _ hinj gH gC (fun p q p' q' h1 h2 h3 => by
        simp only [phiI, phiA, phiB, phiK, phiQ, phiCls] at h1 h2; omega)
    · exact disj_good emb _ hinj gH g1 (fun p q p' q' h1 h2 h3 => by
        simp only [phiI, phiA, phiB, phiK, phiQ, phiCls] at h1 h2; omega)
    · exact disj_good emb _ hinj gH g2 (fun p q p' q' h1 h2 h3 => by
        simp only [phiI, phiA, phiB, phiK, phiQ, phiCls] at h1 h2; omega)
    · exact disj_good emb _ hinj gH g3 (fun p q p' q' h1 h2 h3 => by
        simp only [phiI, phiA, phiB, phiK, phiQ, phiCls] at h1 h2; omega)
    · exact disj_good emb _ hinj gH gQ (fun p q p' q' h1 h2 h3 => by
        simp only [phiI, phiA, phiB, phiK, phiQ, phiCls] at h1 h2; omega)
    · exact disj_good emb _ hinj gP gC (fun p q p' q' h1 h2 h3 => by
        simp only [phiI, phiA, phiB, phiK, phiQ, phiCls] at h1 h2; omega)
    · exact disj_good emb _ hinj gP g1 (fun p q p' q' h1 h2 h3 => by
        simp only [phiI, phiA, phiB, phiK, phiQ, phiCls] at h1 h2; omega)
    · exact disj_good emb _ hinj gP g2 (fun p q p' q' h1 h2 h3 => by
        simp only [phiI, phiA, phiB, phiK, phiQ, phiCls] at h1 h2; omega)
    · exact disj_good emb _ hinj gP g3 (fun p q p' q' h1 h2 h3 => by
        simp only [phiI, phiA, phiB, phiK, phiQ, phiCls] at h1 h2; omega)
    · exact disj_good emb _ hinj gP gQ (fun p q p' q' h1 h2 h3 => by
        simp only [phiI, phiA, phiB, phiK, phiQ, phiCls] at h1 h2; omega)
    · exact disj_good emb _ hinj gC g1 (fun p q p' q' h1 h2 h3 => by
        simp only [phiI, phiA, phiB, phiK, phiQ, phiCls] at h1 h2; omega)
    · exact disj_good emb _ hinj gC g2 (fun p q p' q' h1 h2 h3 => by
        simp only [phiI, phiA, phiB, phiK, phiQ, phiCls] at h1 h2; omega)
    · exact disj_good emb _ hinj gC g3 (fun p q p' q' h1 h2 h3 => by
        simp only [phiI, phiA, phiB, phiK, phiQ, phiCls] at h1 h2; omega)
    · exact disj_good emb _ hinj gC gQ (fun p q p' q' h1 h2 h3 => by
        simp only [phiI, phiA, phiB, phiK, phiQ, phiCls] at h1 h2; omega)
    · exact disj_good emb _ hinj g1 g2 (fun p q p' q' h1 h2 h3 => by
        simp only [phiI, phiA, phiB, phiK, phiQ, phiCls] at h1 h2; omega)
    · exact disj_good emb _ hinj g1 g3 (fun p q p' q' h1 h2 h3 => by
        simp only [phiI, phiA, phiB, phiK, phiQ, phiCls] at h1 h2; omega)
    · exact disj_good emb _ hinj g1 gQ (fun p q p' q' h1 h2 h3 => by
        simp only [phiI, phiA, phiB, phiK, phiQ, phiCls] at h1 h2; omega)
    · exact disj_good emb _ hinj g2 g3 (fun p q p' q' h1 h2 h3 => by
        simp only [phiI, phiA, phiB, phiK, phiQ, phiCls] at h1 h2; omega)
    · exact disj_good emb _ hinj g2 gQ (fun p q p' q' h1 h2 h3 => by
        simp only [phiI, phiA, phiB, phiK, phiQ, phiCls] at h1 h2; omega)
    · exact disj_good emb _ hinj g3 gQ (fun p q p' q' h1 h2 h3 => by
        simp only [phiI, phiA, phiB, phiK, phiQ, phiCls] at h1 h2; omega)
    · intro _ h; exact h.elim

end Alspach.SD
