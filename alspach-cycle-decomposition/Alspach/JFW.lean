module

public import Alspach.Circulant

@[expose] public section

namespace Alspach.JFW

open Finset

/-- The six strips of Bryant–Horsley–Pettersson, arXiv:1204.3709, §6.1. -/
inductive Shape where
  | s3 | s4 | s5 | s6 | s7 | s8

/-- `(a,d)` encodes the edge `{i+a,i+a+d}`. V §6.1.1–6.1.6, immediately
before Lemmas 46, 52, 58, 64, 70 and 76, respectively. -/
def Shape.pattern : Shape → Finset (ℕ × ℕ)
  | .s3 => {(0,1), (1,2), (0,3)}
  | .s4 => {(2,1), (2,2), (0,3), (0,4)}
  | .s5 => {(2,1), (2,2), (3,3), (0,4), (0,6)}
  | .s6 => {(6,1), (5,2), (3,3), (3,4), (0,5), (0,7)}
  | .s7 => {(3,1), (5,2), (3,3), (0,4), (0,5), (0,6), (0,7)}
  | .s8 => {(7,1), (5,2), (5,3), (5,4), (0,5), (1,6), (0,7), (1,8)}

def Shape.width : Shape → ℕ
  | .s3 => 3 | .s4 => 4 | .s5 => 6 | .s6 => 7 | .s7 => 7 | .s8 => 9

def Shape.minOrder : Shape → ℕ
  | .s3 => 7 | .s4 => 9 | .s5 => 13 | .s6 => 15 | .s7 => 15 | .s8 => 17

def Shape.differences (P : Shape) : Finset ℕ := P.pattern.image Prod.snd

@[simp] theorem differences_s3 : Shape.s3.differences = {1, 2, 3} := by decide
@[simp] theorem differences_s4 : Shape.s4.differences = {1, 2, 3, 4} := by decide
@[simp] theorem differences_s5 : Shape.s5.differences = {1, 2, 3, 4, 6} := by decide
@[simp] theorem differences_s6 : Shape.s6.differences = {1, 2, 3, 4, 5, 7} := by decide
@[simp] theorem differences_s7 : Shape.s7.differences = {1, 2, 3, 4, 5, 6, 7} := by decide
@[simp] theorem differences_s8 : Shape.s8.differences = {1, 2, 3, 4, 5, 6, 7, 8} := by decide

/-- V §6.1.1–6.1.6: vertex set `{0,…,n+width-1}`. The edge API indexes
vertices by naturals so concatenation can use the literal translation from the paper. -/
def vertices (P : Shape) (n : ℕ) : Finset ℕ := Finset.range (n + P.width)

private theorem pattern_bounds (P : Shape) :
    ∀ p ∈ P.pattern, 0 < p.2 ∧ p.1 + p.2 ≤ P.width ∧ 2 * p.2 < P.minOrder := by
  cases P <;> decide

private theorem pattern_unique (P : Shape) :
    ∀ p ∈ P.pattern, ∀ q ∈ P.pattern, p.2 = q.2 → p.1 = q.1 := by
  cases P <;> decide

private theorem width_le (P : Shape) : P.width ≤ P.minOrder := by
  cases P <;> decide

/-- The edge set of `J_n` in V §6.1.1–6.1.6. -/
def edges (P : Shape) (n : ℕ) : Finset (Sym2 ℕ) :=
  ((Finset.range n) ×ˢ P.pattern).image
    (fun p => s(p.1 + p.2.1, p.1 + p.2.1 + p.2.2))

theorem mem_edges {P : Shape} {n : ℕ} {e : Sym2 ℕ} :
    e ∈ edges P n ↔ ∃ i < n, ∃ p ∈ P.pattern, s(i + p.1, i + p.1 + p.2) = e := by
  simp only [edges, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨i, p⟩, ⟨hi, hp⟩, he⟩
    exact ⟨i, hi, p, hp, he⟩
  · rintro ⟨i, hi, p, hp, he⟩
    exact ⟨(i, p), ⟨hi, hp⟩, he⟩

theorem vertex_of_mem_edges {P : Shape} {n v : ℕ} {e : Sym2 ℕ}
    (he : e ∈ edges P n) (hv : v ∈ e) : v ∈ vertices P n := by
  obtain ⟨i, hi, p, hp, rfl⟩ := mem_edges.1 he
  obtain ⟨_, hb, _⟩ := pattern_bounds P p hp
  rw [vertices, Finset.mem_range]
  rcases Sym2.mem_iff.1 hv with rfl | rfl <;> omega

private theorem index_unique {P : Shape} {i j : ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ P.pattern) (hq : q ∈ P.pattern)
    (h : s(i+p.1,i+p.1+p.2) = s(j+q.1,j+q.1+q.2)) : i = j := by
  have hd := (pattern_bounds P p hp).1
  have hd' := (pattern_bounds P q hq).1
  rcases Sym2.eq_iff.1 h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · have ha := pattern_unique P p hp q hq (by omega)
    omega
  · omega

private theorem mem_shift {P : Shape} {x y : ℕ} {e : Sym2 ℕ} :
    e ∈ (edges P y).image (Sym2.map (fun v => x + v)) ↔
    ∃ i < y, ∃ p ∈ P.pattern, s(x + i + p.1, x + i + p.1 + p.2) = e := by
  simp only [Finset.mem_image, mem_edges]
  constructor
  · rintro ⟨_, ⟨i, hi, p, hp, rfl⟩, he⟩
    exact ⟨i, hi, p, hp, by simpa [Nat.add_assoc] using he⟩
  · rintro ⟨i, hi, p, hp, rfl⟩
    exact ⟨_, ⟨i, hi, p, hp, rfl⟩, by simp [Nat.add_assoc]⟩

/-- The disjoint edge union for concatenation in V §6.1.1–6.1.6.
Use `x = n-y` for the split in the paper. -/
theorem edges_concat (P : Shape) (x y : ℕ) :
    edges P (x + y) = edges P x ∪ (edges P y).image (Sym2.map (fun v => x + v)) := by
  ext e
  rw [Finset.mem_union, mem_shift, mem_edges, mem_edges]
  constructor
  · rintro ⟨i, hi, p, hp, rfl⟩
    by_cases h : i < x
    · exact Or.inl ⟨i, h, p, hp, rfl⟩
    · have hxi : x + (i - x) = i := by omega
      exact Or.inr ⟨i - x, by omega, p, hp, by rw [hxi]⟩
  · rintro (⟨i, hi, p, hp, rfl⟩ | ⟨i, hi, p, hp, rfl⟩)
    · exact ⟨i, by omega, p, hp, rfl⟩
    · exact ⟨x + i, by omega, p, hp, rfl⟩

theorem disjoint_concat (P : Shape) (x y : ℕ) :
    Disjoint (edges P x) ((edges P y).image (Sym2.map (fun v => x + v))) := by
  rw [Finset.disjoint_left]
  intro e h₁ h₂
  obtain ⟨i, hi, p, hp, rfl⟩ := mem_edges.1 h₁
  obtain ⟨j, _, q, hq, he⟩ := mem_shift.1 h₂
  have := index_unique hq hp he
  omega

/-- V §6.1.1–6.1.6: concatenation leaves the first cycles unchanged and translates
all the second cycles. The resulting length list is the append of the two length lists. -/
theorem concat {P : Shape} {x y : ℕ} {cs ds : List (List ℕ)}
    (hcs : IsDecomp (edges P x) cs) (hds : IsDecomp (edges P y) ds) :
    IsDecomp (edges P (x + y)) (cs ++ ds.map (List.map (fun v => x + v))) ∧
      (cs ++ ds.map (List.map (fun v => x + v))).map List.length =
        cs.map List.length ++ ds.map List.length := by
  refine ⟨?_, by rw [List.map_append, map_length_map]⟩
  rw [edges_concat]
  exact hcs.append (hds.map (fun _ _ h => Nat.add_left_cancel h)) (disjoint_concat P x y)

/-- The quotient on vertices used in the folding bullets of V §6.1.1–6.1.6. -/
def fold (n : ℕ) (v : ℕ) : ZMod n := v

private theorem fold_edge (n i a d : ℕ) :
    Sym2.map (fold n) s(i+a,i+a+d) =
      s((i : ZMod n) + (a : ZMod n), (i : ZMod n) + (a : ZMod n) + (d : ZMod n)) := by
  simp [fold, Nat.cast_add]

/-- V §6.1.1–6.1.6: the mod-`n` projection maps the strip's edges onto the circulant. -/
theorem fold_edges {P : Shape} {n : ℕ} [NeZero n] (hn : P.minOrder ≤ n) :
    (edges P n).image (Sym2.map (fold n)) = circulant n P.differences := by
  ext e
  rw [Finset.mem_image, mem_circulant]
  constructor
  · rintro ⟨_, he, rfl⟩
    obtain ⟨i, hi, ⟨a,d⟩, hp, rfl⟩ := mem_edges.1 he
    obtain ⟨hd, _, hb⟩ := pattern_bounds P (a,d) hp
    change 0 < d at hd
    change 2 * d < P.minOrder at hb
    have hne : (d : ZMod n) ≠ 0 := by
      intro h
      have := eq_of_natCast_eq (n := n) (s := d) (t := 0) (by omega) (by omega) (by simpa using h)
      omega
    rw [fold_edge]
    refine ⟨?_, _, d, Finset.mem_image_of_mem Prod.snd hp, rfl⟩
    rw [Sym2.mk_isDiag_iff]
    intro hz
    apply hne
    exact add_left_cancel (by simpa using hz.symm : (i : ZMod n) + a + d = (i : ZMod n) + a + 0)
  · rintro ⟨_, z, d, hd, rfl⟩
    obtain ⟨⟨a,t⟩, hp, htd⟩ := Finset.mem_image.1 hd
    change t = d at htd
    subst t
    let i := (z - (a : ZMod n)).val
    have hi : i < n := ZMod.val_lt _
    have hiz : (i : ZMod n) + (a : ZMod n) = z := by
      dsimp [i]
      rw [ZMod.natCast_zmod_val, sub_add_cancel]
    refine ⟨_, mem_edges.2 ⟨i, hi, (a,d), hp, rfl⟩, ?_⟩
    change Sym2.map (fold n) s(i+a,i+a+d) = _
    rw [fold_edge, hiz]

/-- V §6.1.1–6.1.6: folding does not identify distinct edges of the strip. -/
theorem fold_edges_inj {P : Shape} {n : ℕ} [NeZero n] (hn : P.minOrder ≤ n) :
    Set.InjOn (Sym2.map (fold n)) {e | e ∈ edges P n} := by
  intro e he f hf h
  obtain ⟨i, hi, ⟨a,d⟩, hp, rfl⟩ := mem_edges.1 he
  obtain ⟨j, hj, ⟨b,t⟩, hq, rfl⟩ := mem_edges.1 hf
  change Sym2.map (fold n) s(i+a,i+a+d) = Sym2.map (fold n) s(j+b,j+b+t) at h
  rw [fold_edge, fold_edge] at h
  obtain ⟨hd, _, hbd⟩ := pattern_bounds P (a,d) hp
  obtain ⟨ht, _, hbt⟩ := pattern_bounds P (b,t) hq
  change 0 < d at hd
  change 0 < t at ht
  change 2 * d < P.minOrder at hbd
  change 2 * t < P.minOrder at hbt
  have hdt : d = t := diff_unique (by omega) (by omega) h
  subst t
  have hab : a = b := pattern_unique P (a,d) hp (b,d) hq rfl
  subst b
  rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have hij := eq_of_natCast_eq hi hj (add_right_cancel h1)
    subst j
    rfl
  · exfalso
    have hzero : ((2 * d : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
      push_cast
      linear_combination h2 - h1
    have := eq_of_natCast_eq (by omega) (by omega) hzero
    omega

private theorem nodup_map_on {α β : Type*} {l : List α} (f : α → β) (h : l.Nodup)
    (hf : Set.InjOn f {a | a ∈ l}) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2 (fun _ hx _ hy he => hf (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy) he)⟩
    intro hm
    obtain ⟨b, hb, he⟩ := List.mem_map.1 hm
    have hba := hf (List.mem_cons_of_mem _ hb) (List.mem_cons_self) he
    exact h.1 (hba ▸ hb)

private theorem fold_collision {n w u v : ℕ} [NeZero n] (hw : w ≤ n)
    (hu : u < n + w) (hv : v < n + w) (h : fold n u = fold n v) :
    u = v ∨ (u < w ∧ v = u + n) ∨ (v < w ∧ u = v + n) := by
  change (u : ZMod n) = v at h
  have reduce (k : ℕ) (hk : k < n + w) :
      k % n = (if k < n then k else k - n) := by
    split_ifs with hkn
    · exact Nat.mod_eq_of_lt hkn
    · have he : k = k - n + n := by omega
      conv_lhs => rw [he]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [ZMod.natCast_eq_natCast_iff', reduce u hu, reduce v hv] at h
  split_ifs at h <;> omega

/-- V §6.1.1–6.1.6 (e.g. p. 26 before Lemma 46): a `J_n → M`
decomposition folds to an `M`-decomposition of `⟨S⟩_n` if no cycle contains
both `i` and `i+n` for `0 ≤ i < width`. In §6.1.6 the printed extra test
at `i = 9` is vacuous because vertex `n+9` is outside the strip. -/
theorem fold_decomp {P : Shape} {n : ℕ} [NeZero n] {cs : List (List ℕ)}
    (hn : P.minOrder ≤ n) (hcs : IsDecomp (edges P n) cs)
    (hsep : ∀ c ∈ cs, ∀ i < P.width, i ∈ c → i + n ∉ c) :
    IsDecomp (circulant n P.differences) (cs.map (List.map (fold n))) ∧
      (cs.map (List.map (fold n))).map List.length = cs.map List.length := by
  refine ⟨?_, map_length_map _ _⟩
  rw [← fold_edges hn]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro c hc
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hc
    obtain ⟨hnd, hlen⟩ := isCycleList_iff.1 (hcs.isCycle l hl)
    have hbound : ∀ v ∈ l, v < n + P.width := by
      intro v hv
      rw [← Finset.mem_range]
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
      have he : s(l[i], l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))) ∈ cycleEdges l :=
        mem_cycleEdges.2 ⟨i, hi, rfl⟩
      exact vertex_of_mem_edges (hcs.subset _ (mem_edgesOf.2 ⟨l, hl, he⟩)) (Sym2.mem_iff.2 (Or.inl rfl))
    refine isCycleList_iff.2 ⟨nodup_map_on _ hnd ?_, by simpa using hlen⟩
    intro u hu v hv huv
    rcases fold_collision ((width_le P).trans hn) (hbound u hu) (hbound v hv) huv with he | ⟨hi,rfl⟩ | ⟨hi,rfl⟩
    · exact he
    · exact (hsep l hl u hi hu hv).elim
    · exact (hsep l hl v hi hv hu).elim
  · rw [edgesOf_map]
    exact nodup_map_on _ hcs.nodup (fun _ he _ hf h => fold_edges_inj hn (hcs.subset _ he) (hcs.subset _ hf) h)
  · intro e he
    rw [edgesOf_map] at he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact Finset.mem_image_of_mem _ (hcs.subset _ he')
  · intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
    rw [edgesOf_map]
    exact List.mem_map.2 ⟨e', hcs.cover _ he', rfl⟩

end Alspach.JFW
