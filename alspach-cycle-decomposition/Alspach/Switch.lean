module

public import Alspach.SwitchWalk

@[expose] public section

/-!
# The `(α, β)`-switch: V Lemma 24 = Bryant-Horsley 2009 Lemma 2.1, cycle packings

Packings here are lists of cycles (`IsPacking (completeEdges V) P`), so this is the lemma for
`n` odd: an `(M)`-packing of `K_n` with `n` odd is a cycle packing. The even case, where the
packing also carries a perfect matching `I` and `I' ∈ {I, π(I)}`, is in `EvenSwitch.lean`.

Proof (Bryant-Horsley 2009, proof of Lemma 2.1). Write `π = (α β)`. Each cycle through `α` or
`β` splits at `α`, `β` into segments whose interior avoids `α`, `β`. The two end edges of a
segment are linked (the red and blue edges of the paper's graph `G(P, α, β)`); the edges `αx`
and `βx` at a vertex `x` are joined by `π`. `SwitchWalk` shows that the component of an end edge
`αu` or `βu` (`u ∈ Z`) has exactly two leave-adjacent ends, at `u` and at its partner `v`.
Applying `π` to every segment in that component (paper's replacements (i)-(v)) gives `P'`: in a
cycle through one of `α`, `β` the single segment is switched (`π(C)`); in a cycle through both,
switching one segment reverses it (`π(P) ∪ P†` or `P ∪ π(P†)`), switching both gives `π(C)`.

Main result: `exists_switch`.
-/

namespace Alspach

/-! ## Path edges -/

section PathEdges

variable {V : Type*} [DecidableEq V]

/-- The edges `l[i] l[i+1]` of the path through `l`. -/
def pe : List V → List (Sym2 V)
  | [] => []
  | [_] => []
  | a :: b :: t => s(a, b) :: pe (b :: t)

@[simp] theorem pe_nil : pe ([] : List V) = [] := rfl
@[simp] theorem pe_single (a : V) : pe [a] = [] := rfl
@[simp] theorem pe_cons_cons (a b : V) (t : List V) :
    pe (a :: b :: t) = s(a, b) :: pe (b :: t) := rfl

theorem pe_append (l₁ : List V) (b : V) (l₂ : List V) :
    pe (l₁ ++ b :: l₂) = pe (l₁ ++ [b]) ++ pe (b :: l₂) := by
  induction l₁ with
  | nil => simp
  | cons x l₁ ih =>
    cases l₁ with
    | nil => simp
    | cons y l₁ =>
      simp only [List.cons_append, pe_cons_cons] at ih ⊢
      rw [ih]

theorem pe_reverse (l : List V) : pe l.reverse = (pe l).reverse := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      have h : (a :: b :: t).reverse = t.reverse ++ b :: [a] := by simp
      rw [h, pe_append, ← List.reverse_cons, ih]
      simp only [pe_cons_cons, pe_single, List.reverse_cons]
      rw [Sym2.eq_swap]

theorem pe_map (f : V → V) (l : List V) : pe (l.map f) = (pe l).map (Sym2.map f) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      simp only [List.map_cons, pe_cons_cons] at ih ⊢
      rw [ih]
      rfl

theorem mem_pe {l : List V} {e : Sym2 V} (h : e ∈ pe l) :
    ∃ x ∈ l, ∃ y ∈ l, e = s(x, y) := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    cases t with
    | nil => simp at h
    | cons b t =>
      rw [pe_cons_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨a, by simp, b, by simp, rfl⟩
      · obtain ⟨x, hx, y, hy, rfl⟩ := ih h
        exact ⟨x, List.mem_cons_of_mem _ hx, y, List.mem_cons_of_mem _ hy, rfl⟩

/-- The last entry of a list, `d` if it is empty. -/
def lastOr (d : V) : List V → V
  | [] => d
  | [x] => x
  | _ :: y :: t => lastOr d (y :: t)

theorem lastOr_mem (d x : V) (r : List V) : lastOr d (x :: r) ∈ x :: r := by
  induction r generalizing x with
  | nil => simp [lastOr]
  | cons y r ih =>
    show lastOr d (y :: r) ∈ x :: y :: r
    exact List.mem_cons_of_mem _ (ih y)

theorem pe_snoc (x : V) (r : List V) (h : V) :
    pe ((x :: r) ++ [h]) = pe (x :: r) ++ [s(lastOr h (x :: r), h)] := by
  induction r generalizing x with
  | nil => rfl
  | cons y r ih =>
    show s(x, y) :: pe ((y :: r) ++ [h]) = s(x, y) :: pe (y :: r) ++ [s(lastOr h (y :: r), h)]
    rw [ih]
    rfl

/-- Edges of the segment `g, x, ..., h` (interior `x :: r`). -/
theorem pe_seg (g x : V) (r : List V) (h : V) :
    pe (g :: ((x :: r) ++ [h])) = s(g, x) :: (pe (x :: r) ++ [s(lastOr h (x :: r), h)]) := by
  show s(g, x) :: pe ((x :: r) ++ [h]) = _
  rw [pe_snoc]

theorem zip_aux (x : V) (t : List V) (a : V) :
    ((x :: t).zip (t ++ [a])).map (fun p => s(p.1, p.2)) = pe (x :: (t ++ [a])) := by
  induction t generalizing x with
  | nil => rfl
  | cons y t ih =>
    rw [List.cons_append, List.zip_cons_cons, List.map_cons, ih]
    rfl

theorem rotate_one_cons (a : V) (t : List V) : (a :: t).rotate 1 = t ++ [a] := by
  have := List.rotate_cons_succ t a 0
  simpa using this

theorem cycleEdges_cons (a : V) (t : List V) : cycleEdges (a :: t) = pe (a :: (t ++ [a])) := by
  unfold cycleEdges
  rw [rotate_one_cons]
  exact zip_aux a t a

theorem cycleEdges_two (a b : V) (p q : List V) :
    cycleEdges (a :: (p ++ b :: q)) = pe (a :: (p ++ [b])) ++ pe (b :: (q ++ [a])) := by
  rw [cycleEdges_cons,
    show a :: ((p ++ b :: q) ++ [a]) = (a :: p) ++ b :: (q ++ [a]) by simp, pe_append]
  rfl

theorem cycleEdges_rotate_one (l : List V) : (cycleEdges (l.rotate 1)).Perm (cycleEdges l) := by
  cases l with
  | nil => simp
  | cons a t =>
    rw [rotate_one_cons]
    cases t with
    | nil => simp
    | cons b t =>
      rw [List.cons_append, cycleEdges_cons, cycleEdges_cons,
        show a :: ((b :: t) ++ [a]) = a :: b :: (t ++ [a]) from rfl, pe_cons_cons]
      have : pe (b :: (t ++ [a] ++ [b])) = pe (b :: (t ++ [a])) ++ [s(a, b)] := by
        rw [show b :: (t ++ [a] ++ [b]) = (b :: t) ++ a :: [b] by simp, pe_append]
        simp
      rw [this]
      exact List.perm_append_comm

theorem cycleEdges_rotate (l : List V) (k : ℕ) :
    (cycleEdges (l.rotate k)).Perm (cycleEdges l) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← List.rotate_rotate]
    exact (cycleEdges_rotate_one _).trans ih

end PathEdges

/-! ## Normal form of a cycle relative to `α`, `β` -/

/-- How a cycle meets `{α, β}`: not at all; at one of them, `g`, read from `g` (`g :: r`); or at
both, read from `α` (`α :: p ++ β :: q`). `ℕ` is the rotation. -/
inductive NF (V : Type*) where
  | zero : NF V
  | one : V → ℕ → List V → NF V
  | two : ℕ → List V → List V → NF V

section NormalForm

variable {V : Type*} [DecidableEq V] (α β : V)

/-- `f` is a correct normal form of `c`. -/
def NF.Holds (c : List V) : NF V → Prop
  | .zero => α ∉ c ∧ β ∉ c
  | .one g k r => (g = α ∨ g = β) ∧ c.rotate k = g :: r ∧ ∀ x ∈ r, x ≠ α ∧ x ≠ β
  | .two k p q => c.rotate k = α :: (p ++ β :: q) ∧ (∀ x ∈ p, x ≠ α ∧ x ≠ β) ∧
      ∀ x ∈ q, x ≠ α ∧ x ≠ β

variable {α β}

theorem nf_exists (hαβ : α ≠ β) {c : List V} (hc : IsCycleList c) :
    ∃ f : NF V, f.Holds α β c := by
  have hnd := hc.1
  by_cases ha : α ∈ c
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
    have hrot : (s ++ α :: t).rotate s.length = α :: (t ++ s) := by
      rw [List.rotate_append_length_eq]; rfl
    have hnd' : (α :: (t ++ s)).Nodup := by rw [← hrot]; exact List.nodup_rotate.2 hnd
    have hαts : α ∉ t ++ s := (List.nodup_cons.1 hnd').1
    have hts : (t ++ s).Nodup := (List.nodup_cons.1 hnd').2
    by_cases hb : β ∈ t ++ s
    · obtain ⟨p, q, hpq⟩ := List.append_of_mem hb
      rw [hpq] at hαts hts
      have hm := (List.nodup_cons.1 (List.perm_middle.nodup_iff.1 hts)).1
      refine ⟨.two s.length p q, by rw [hrot, hpq], ?_, ?_⟩
      · intro x hx
        refine ⟨fun h => hαts ?_, fun h => hm ?_⟩
        · rw [← h]; exact List.mem_append_left _ hx
        · rw [← h]; exact List.mem_append_left _ hx
      · intro x hx
        refine ⟨fun h => hαts ?_, fun h => hm ?_⟩
        · rw [← h]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
        · rw [← h]; exact List.mem_append_right _ hx
    · refine ⟨.one α s.length (t ++ s), Or.inl rfl, hrot, ?_⟩
      intro x hx
      exact ⟨fun h => hαts (by rw [← h]; exact hx), fun h => hb (by rw [← h]; exact hx)⟩
  · by_cases hb : β ∈ c
    · obtain ⟨s, t, rfl⟩ := List.append_of_mem hb
      have hrot : (s ++ β :: t).rotate s.length = β :: (t ++ s) := by
        rw [List.rotate_append_length_eq]; rfl
      have hnd' : (β :: (t ++ s)).Nodup := by rw [← hrot]; exact List.nodup_rotate.2 hnd
      refine ⟨.one β s.length (t ++ s), Or.inr rfl, hrot, ?_⟩
      intro x hx
      refine ⟨fun h => ha ?_, fun h => (List.nodup_cons.1 hnd').1 (by rw [← h]; exact hx)⟩
      rw [← h]
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      tauto
    · exact ⟨.zero, ha, hb⟩

variable (α β) in
open Classical in
/-- A chosen normal form. -/
noncomputable def nf (c : List V) : NF V :=
  if h : ∃ f : NF V, f.Holds α β c then h.choose else .zero

theorem nf_holds (hαβ : α ≠ β) {c : List V} (hc : IsCycleList c) : (nf α β c).Holds α β c := by
  have h := nf_exists hαβ hc
  unfold nf
  rw [dif_pos h]
  exact h.choose_spec

end NormalForm

/-! ## Segments -/

section Segments

variable {V : Type*} [DecidableEq V]

/-- The edges of the segment `σ = (g, p, h)`: the path `g, p..., h`. -/
def segE (σ : V × List V × V) : List (Sym2 V) := pe (σ.1 :: (σ.2.1 ++ [σ.2.2]))

/-- First end edge `g p₀` of a segment. -/
def e1 (σ : V × List V × V) : Sym2 V := s(σ.1, σ.2.1.headD σ.1)

/-- Last end edge `p_last h` of a segment. -/
def e2 (σ : V × List V × V) : Sym2 V := s(lastOr σ.2.2 σ.2.1, σ.2.2)

variable (α β : V)

/-- The segments of a normal form. -/
def NF.segs : NF V → List (V × List V × V)
  | .zero => []
  | .one g _ r => [(g, r, g)]
  | .two _ p q => [(α, p, β), (β, q, α)]

/-- The segments of a cycle. -/
noncomputable def segs (c : List V) : List (V × List V × V) := (nf α β c).segs α β

/-- A segment starts and ends in `{α, β}` and its interior avoids both. -/
def SegOK (σ : V × List V × V) : Prop :=
  (σ.1 = α ∨ σ.1 = β) ∧ (σ.2.2 = α ∨ σ.2.2 = β) ∧ ∀ x ∈ σ.2.1, x ≠ α ∧ x ≠ β

variable {α β}

theorem segs_spec (hαβ : α ≠ β) {c : List V} (hc : IsCycleList c) :
    (∀ σ ∈ segs α β c, SegOK α β σ) ∧
      ((segs α β c = [] ∧ α ∉ c ∧ β ∉ c) ∨ ((segs α β c).flatMap segE).Perm (cycleEdges c)) := by
  have H := nf_holds hαβ hc
  unfold segs
  rcases h : nf α β c with _ | ⟨g, k, r⟩ | ⟨k, p, q⟩ <;> rw [h] at H
  · exact ⟨by simp [NF.segs], Or.inl ⟨rfl, H⟩⟩
  · obtain ⟨hg, hrot, hr⟩ := H
    refine ⟨?_, Or.inr ?_⟩
    · intro σ hσ
      simp only [NF.segs, List.mem_singleton] at hσ
      subst hσ
      exact ⟨hg, hg, hr⟩
    · have e : cycleEdges (c.rotate k) = segE (g, r, g) := by
        rw [hrot, cycleEdges_cons]; rfl
      simp only [NF.segs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [← e]
      exact cycleEdges_rotate c k
  · obtain ⟨hrot, hp, hq⟩ := H
    refine ⟨?_, Or.inr ?_⟩
    · intro σ hσ
      simp only [NF.segs, List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl
      · exact ⟨Or.inl rfl, Or.inr rfl, hp⟩
      · exact ⟨Or.inr rfl, Or.inl rfl, hq⟩
    · have e : cycleEdges (c.rotate k) = segE (α, p, β) ++ segE (β, q, α) := by
        rw [hrot, cycleEdges_two]; rfl
      simp only [NF.segs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [← e]
      exact cycleEdges_rotate c k

theorem not_mem_avoid {g y z : V} (hg : g = α ∨ g = β) (hy : y ≠ α ∧ y ≠ β)
    (hz : z ≠ α ∧ z ≠ β) (h : g ∈ s(y, z)) : False := by
  rcases Sym2.mem_iff.1 h with rfl | rfl <;> rcases hg with rfl | rfl
  · exact hy.1 rfl
  · exact hy.2 rfl
  · exact hz.1 rfl
  · exact hz.2 rfl

theorem mem_segE_cases {σ : V × List V × V} (hσ : SegOK α β σ) {e : Sym2 V}
    (he : e ∈ segE σ) :
    (σ.2.1 = [] ∧ e = s(σ.1, σ.2.2)) ∨
      (σ.2.1 ≠ [] ∧ (e = e1 σ ∨ e = e2 σ ∨
        ∃ y z, (y ≠ α ∧ y ≠ β) ∧ (z ≠ α ∧ z ≠ β) ∧ e = s(y, z))) := by
  obtain ⟨g, p, h⟩ := σ
  cases p with
  | nil =>
    left
    simp [segE] at he
    exact ⟨rfl, he⟩
  | cons x r =>
    right
    refine ⟨List.cons_ne_nil _ _, ?_⟩
    simp only [segE] at he
    rw [pe_seg] at he
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
    rcases he with rfl | he | rfl
    · exact Or.inl rfl
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_pe he
      exact Or.inr (Or.inr ⟨a, b, hσ.2.2 a ha, hσ.2.2 b hb, rfl⟩)
    · exact Or.inr (Or.inl rfl)

theorem end_mem_segE {σ : V × List V × V} (hp : σ.2.1 ≠ []) {e : Sym2 V}
    (he : e = e1 σ ∨ e = e2 σ) : e ∈ segE σ := by
  obtain ⟨g, p, h⟩ := σ
  cases p with
  | nil => exact absurd rfl hp
  | cons x r =>
    simp only [segE]
    rw [pe_seg]
    rcases he with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))

/-- A sublist-free uniqueness: in a duplicate-free `flatMap`, an entry lies in one block. -/
theorem flatMap_unique {ι γ : Type*} {l : List ι} {f : ι → List γ}
    (h : (l.flatMap f).Nodup) {i j : ι} (hi : i ∈ l) (hj : j ∈ l) {e : γ} (hei : e ∈ f i)
    (hej : e ∈ f j) : i = j := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.flatMap_cons, List.nodup_append] at h
    obtain ⟨_, h2, h3⟩ := h
    rcases List.mem_cons.1 hi with rfl | hi' <;> rcases List.mem_cons.1 hj with rfl | hj'
    · rfl
    · exact (h3 _ hei _ (List.mem_flatMap.2 ⟨j, hj', hej⟩) rfl).elim
    · exact (h3 _ hej _ (List.mem_flatMap.2 ⟨i, hi', hei⟩) rfl).elim
    · exact ih h2 hi' hj'

end Segments

/-! ## Owned slot edges and links of a packing -/

section Links

variable {V : Type*} [DecidableEq V] [Fintype V] {α β : V} {P : List (List V)}

variable (α β P) in
/-- `e` is an end edge `αx` or `βx` of a segment of a cycle of `P` (an edge of `P` at `α` or `β`
other than `αβ`; `own_of_mem`). -/
def Own (e : Sym2 V) : Prop :=
  ∃ σ, (∃ c ∈ P, σ ∈ segs α β c) ∧ σ.2.1 ≠ [] ∧ (e = e1 σ ∨ e = e2 σ)

variable (hαβ : α ≠ β) (hP : IsPacking (completeEdges V) P)
include hαβ hP

theorem seg_ok {c : List V} (hc : c ∈ P) {σ : V × List V × V} (hσ : σ ∈ segs α β c) :
    SegOK α β σ :=
  (segs_spec hαβ (hP.isCycle c hc)).1 σ hσ

theorem segE_sub {c : List V} (hc : c ∈ P) {σ : V × List V × V} (hσ : σ ∈ segs α β c)
    {e : Sym2 V} (he : e ∈ segE σ) : e ∈ cycleEdges c := by
  rcases (segs_spec hαβ (hP.isCycle c hc)).2 with ⟨hnil, _⟩ | hperm
  · rw [hnil] at hσ; simp at hσ
  · exact hperm.mem_iff.1 (List.mem_flatMap.2 ⟨σ, hσ, he⟩)

theorem own_form {e : Sym2 V} (ho : Own α β P e) :
    ∃ g x, (g = α ∨ g = β) ∧ (x ≠ α ∧ x ≠ β) ∧ e = s(g, x) := by
  obtain ⟨⟨g, p, h⟩, ⟨c, hc, hσ⟩, hp, he⟩ := ho
  have ok := seg_ok hαβ hP hc hσ
  cases p with
  | nil => exact absurd rfl hp
  | cons x r =>
    rcases he with rfl | rfl
    · exact ⟨g, x, ok.1, ok.2.2 x (by simp), rfl⟩
    · exact ⟨h, lastOr h (x :: r), ok.2.1, ok.2.2 _ (lastOr_mem h x r), Sym2.eq_swap⟩

theorem own_mem {e : Sym2 V} (ho : Own α β P e) : e ∈ edgesOf P := by
  obtain ⟨σ, ⟨c, hc, hσ⟩, hp, he⟩ := ho
  exact mem_edgesOf.2 ⟨c, hc, segE_sub hαβ hP hc hσ (end_mem_segE hp he)⟩

theorem own_of_mem {e : Sym2 V} (he : e ∈ edgesOf P) {g x : V} (hg : g = α ∨ g = β)
    (hx : x ≠ α ∧ x ≠ β) (hex : e = s(g, x)) : Own α β P e := by
  obtain ⟨c, hc, hec⟩ := mem_edgesOf.1 he
  rcases (segs_spec hαβ (hP.isCycle c hc)).2 with ⟨_, ha, hb⟩ | hperm
  · have hgc : g ∈ c := mem_of_mem_cycleEdges hec (by rw [hex]; exact Sym2.mem_mk_left g x)
    rcases hg with rfl | rfl
    · exact absurd hgc ha
    · exact absurd hgc hb
  · obtain ⟨σ, hσ, heσ⟩ := List.mem_flatMap.1 (hperm.mem_iff.2 hec)
    have ok := seg_ok hαβ hP hc hσ
    rcases mem_segE_cases ok heσ with ⟨_, h2⟩ | ⟨hp, h1 | h2 | ⟨y, z, hy, hz, h3⟩⟩
    · exfalso
      have hxm : x ∈ s(σ.1, σ.2.2) := by rw [← h2, hex]; exact Sym2.mem_mk_right g x
      rcases Sym2.mem_iff.1 hxm with h | h
      · rcases ok.1 with h' | h' <;> rw [h'] at h
        · exact hx.1 h
        · exact hx.2 h
      · rcases ok.2.1 with h' | h' <;> rw [h'] at h
        · exact hx.1 h
        · exact hx.2 h
    · exact ⟨σ, ⟨c, hc, hσ⟩, hp, Or.inl h1⟩
    · exact ⟨σ, ⟨c, hc, hσ⟩, hp, Or.inr h2⟩
    · exact (not_mem_avoid hg hy hz (by rw [← h3, hex]; exact Sym2.mem_mk_left g x)).elim

theorem seg_unique {c c' : List V} (hc : c ∈ P) (hc' : c' ∈ P) {σ σ' : V × List V × V}
    (hσ : σ ∈ segs α β c) (hσ' : σ' ∈ segs α β c') {e : Sym2 V} (he : e ∈ segE σ)
    (he' : e ∈ segE σ') : σ = σ' := by
  have h1 := segE_sub hαβ hP hc hσ he
  have h2 := segE_sub hαβ hP hc' hσ' he'
  have hcc : c = c' := flatMap_unique (f := cycleEdges) hP.nodup hc hc' h1 h2
  subst hcc
  rcases (segs_spec hαβ (hP.isCycle c hc)).2 with ⟨hnil, _⟩ | hperm
  · rw [hnil] at hσ; simp at hσ
  · have hnd := hperm.nodup_iff.2 (nodup_cycleEdges (hP.isCycle c hc))
    exact flatMap_unique hnd hσ hσ' he he'

theorem e1_ne_e2 {c : List V} (hc : c ∈ P) {σ : V × List V × V} (hσ : σ ∈ segs α β c)
    (hp : σ.2.1 ≠ []) : e1 σ ≠ e2 σ := by
  have hn : (segE σ).Nodup := by
    rcases (segs_spec hαβ (hP.isCycle c hc)).2 with ⟨hnil, _⟩ | hperm
    · rw [hnil] at hσ; simp at hσ
    · exact (List.nodup_flatMap.1
        (hperm.nodup_iff.2 (nodup_cycleEdges (hP.isCycle c hc)))).1 σ hσ
  obtain ⟨g, p, h⟩ := σ
  cases p with
  | nil => exact absurd rfl hp
  | cons x r =>
    simp only [segE] at hn
    rw [pe_seg] at hn
    intro heq
    apply (List.nodup_cons.1 hn).1
    apply List.mem_append_right
    show e1 (g, x :: r, h) ∈ [e2 (g, x :: r, h)]
    rw [heq]
    exact List.mem_singleton_self _

omit hαβ hP in
variable (α β P) in
open Classical in
/-- The link of an owned edge: the other end edge of its segment (a red or blue edge of
Bryant-Horsley's `G(P, α, β)`, read on edges). -/
noncomputable def lk (e : Sym2 V) : Sym2 V :=
  if h : Own α β P e then (if e = e1 h.choose then e2 h.choose else e1 h.choose) else e

theorem lk_eq {c : List V} (hc : c ∈ P) {σ : V × List V × V} (hσ : σ ∈ segs α β c)
    (hp : σ.2.1 ≠ []) {e : Sym2 V} (he : e = e1 σ ∨ e = e2 σ) :
    lk α β P e = if e = e1 σ then e2 σ else e1 σ := by
  have ho : Own α β P e := ⟨σ, ⟨c, hc, hσ⟩, hp, he⟩
  unfold lk
  rw [dif_pos ho]
  obtain ⟨⟨c', hc', hσ'⟩, hp', he'⟩ := ho.choose_spec
  have : ho.choose = σ :=
    seg_unique hαβ hP hc' hc hσ' hσ (end_mem_segE hp' he') (end_mem_segE hp he)
  rw [this]

theorem walkData : WalkData (Own α β P) (Sym2.map (Equiv.swap α β)) (lk α β P) where
  fl_fl s := by
    induction s using Sym2.ind with
    | h x y => simp [Sym2.map_mk, Equiv.swap_apply_self]
  fl_ne s ho := by
    obtain ⟨g, x, hg, hx, rfl⟩ := own_form hαβ hP ho
    intro h
    simp only [Sym2.map_mk] at h
    rw [Equiv.swap_apply_of_ne_of_ne hx.1 hx.2] at h
    rcases hg with rfl | rfl
    · rw [Equiv.swap_apply_left] at h
      rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hαβ h1.symm
      · exact hx.2 h1.symm
    · rw [Equiv.swap_apply_right] at h
      rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hαβ h1
      · exact hx.1 h1.symm
  lk_own s ho := by
    obtain ⟨σ, ⟨c, hc, hσ⟩, hp, he⟩ := ho
    rw [lk_eq hαβ hP hc hσ hp he]
    split_ifs
    · exact ⟨σ, ⟨c, hc, hσ⟩, hp, Or.inr rfl⟩
    · exact ⟨σ, ⟨c, hc, hσ⟩, hp, Or.inl rfl⟩
  lk_lk s ho := by
    obtain ⟨σ, ⟨c, hc, hσ⟩, hp, he⟩ := ho
    have hne := e1_ne_e2 hαβ hP hc hσ hp
    rw [lk_eq hαβ hP hc hσ hp he]
    split_ifs with h1
    · rw [lk_eq hαβ hP hc hσ hp (Or.inr rfl), if_neg (Ne.symm hne), h1]
    · rw [lk_eq hαβ hP hc hσ hp (Or.inl rfl), if_pos rfl]
      rcases he with h | h
      · exact absurd h h1
      · exact h.symm
  lk_ne s ho := by
    obtain ⟨σ, ⟨c, hc, hσ⟩, hp, he⟩ := ho
    have hne := e1_ne_e2 hαβ hP hc hσ hp
    rw [lk_eq hαβ hP hc hσ hp he]
    split_ifs with h1
    · rw [h1]; exact hne.symm
    · exact fun h => h1 h.symm

end Links


/-! ## Applying the switch to one cycle -/

section SwitchCycle

variable {V : Type*} [DecidableEq V] [Fintype V] {α β : V} {P : List (List V)}

theorem map_eq_self {γ : Type*} {f : γ → γ} {l : List γ} (h : ∀ a ∈ l, f a = a) :
    l.map f = l := by
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left h

/-- Reversing the interior of a segment `a, p, b` gives the `π`-image of its edges, reversed:
`π(P) ∪ P†` read from `α`. -/
theorem pe_rev_seg {a b : V} (ha : Equiv.swap α β a = b) (hb : Equiv.swap α β b = a)
    {p : List V} (hp : ∀ x ∈ p, x ≠ α ∧ x ≠ β) :
    pe (a :: (p.reverse ++ [b])) =
      ((pe (a :: (p ++ [b]))).map (Sym2.map (Equiv.swap α β))).reverse := by
  have hfix : p.map (Equiv.swap α β) = p :=
    map_eq_self fun x hx => Equiv.swap_apply_of_ne_of_ne (hp x hx).1 (hp x hx).2
  have hm : (a :: (p ++ [b])).map (Equiv.swap α β) = b :: (p ++ [a]) := by
    simp only [List.map_cons, List.map_append, hfix, ha, hb, List.map_nil]
  rw [← pe_map, hm, ← pe_reverse]
  congr 1
  simp

theorem fl_avoid {y z : V} (hy : y ≠ α ∧ y ≠ β) (hz : z ≠ α ∧ z ≠ β) :
    Sym2.map (Equiv.swap α β) s(y, z) = s(y, z) := by
  simp [Sym2.map_mk, Equiv.swap_apply_of_ne_of_ne hy.1 hy.2, Equiv.swap_apply_of_ne_of_ne hz.1 hz.2]

variable (α β P) in
/-- The component of `s₀` in the slot graph: the edges the switch moves. -/
def Wc (s₀ : Sym2 V) : Set (Sym2 V) :=
  {x | Reach (Own α β P) (Sym2.map (Equiv.swap α β)) (lk α β P) s₀ x}

variable (α β P) in
open Classical in
/-- The switch on edges (paper's replacements (i)-(v)): `π` on the component, identity off it. -/
noncomputable def phi (s₀ e : Sym2 V) : Sym2 V :=
  if e ∈ Wc α β P s₀ then Sym2.map (Equiv.swap α β) e else e

variable (α β P) in
open Classical in
/-- The switched cycle, by normal form: segments whose end edges lie in the component are
switched. -/
noncomputable def NF.newCycle (s₀ : Sym2 V) (c : List V) : NF V → List V
  | .zero => c
  | .one g _ r => if e1 (g, r, g) ∈ Wc α β P s₀ then c.map (Equiv.swap α β) else c
  | .two _ p q =>
    if e1 (α, p, β) ∈ Wc α β P s₀ then
      (if e1 (β, q, α) ∈ Wc α β P s₀ then c.map (Equiv.swap α β)
        else α :: (p.reverse ++ β :: q))
    else
      (if e1 (β, q, α) ∈ Wc α β P s₀ then α :: (p ++ β :: q.reverse) else c)

variable (α β P) in
/-- The switched cycle. -/
noncomputable def newCycle (s₀ : Sym2 V) (c : List V) : List V :=
  (nf α β c).newCycle α β P s₀ c

variable (hαβ : α ≠ β) (hP : IsPacking (completeEdges V) P) {s₀ : Sym2 V}
  (h0 : Own α β P s₀)
include hαβ hP h0

theorem W_own {x : Sym2 V} (hx : x ∈ Wc α β P s₀) : Own α β P x :=
  Reach.own (walkData hαβ hP) h0 hx

theorem W_lk {x : Sym2 V} (hx : x ∈ Wc α β P s₀) : lk α β P x ∈ Wc α β P s₀ :=
  Relation.ReflTransGen.tail hx ⟨W_own hαβ hP h0 hx, Or.inl rfl⟩

theorem W_fl {x : Sym2 V} (hx : x ∈ Wc α β P s₀) (ho : Own α β P (Sym2.map (Equiv.swap α β) x)) :
    Sym2.map (Equiv.swap α β) x ∈ Wc α β P s₀ :=
  Relation.ReflTransGen.tail hx ⟨W_own hαβ hP h0 hx, Or.inr ⟨ho, rfl⟩⟩

theorem W_avoid {y z : V} (hy : y ≠ α ∧ y ≠ β) (hz : z ≠ α ∧ z ≠ β) :
    s(y, z) ∉ Wc α β P s₀ := by
  intro h
  obtain ⟨g, x, hg, _, hex⟩ := own_form hαβ hP (W_own hαβ hP h0 h)
  exact not_mem_avoid hg hy hz (by rw [hex]; exact Sym2.mem_mk_left g x)

theorem W_ab {g h : V} (hg : g = α ∨ g = β) (hh : h = α ∨ h = β) :
    s(g, h) ∉ Wc α β P s₀ := by
  intro hw
  obtain ⟨g', x, _, hx, hex⟩ := own_form hαβ hP (W_own hαβ hP h0 hw)
  have hxm : x ∈ s(g, h) := by rw [hex]; exact Sym2.mem_mk_right g' x
  rcases Sym2.mem_iff.1 hxm with rfl | rfl
  · rcases hg with rfl | rfl
    · exact hx.1 rfl
    · exact hx.2 rfl
  · rcases hh with rfl | rfl
    · exact hx.1 rfl
    · exact hx.2 rfl

theorem W_ends {c : List V} (hc : c ∈ P) {σ : V × List V × V} (hσ : σ ∈ segs α β c)
    (hp : σ.2.1 ≠ []) : e1 σ ∈ Wc α β P s₀ ↔ e2 σ ∈ Wc α β P s₀ := by
  have hne := e1_ne_e2 hαβ hP hc hσ hp
  have l1 : lk α β P (e1 σ) = e2 σ := by
    rw [lk_eq hαβ hP hc hσ hp (Or.inl rfl), if_pos rfl]
  have l2 : lk α β P (e2 σ) = e1 σ := by
    rw [lk_eq hαβ hP hc hσ hp (Or.inr rfl), if_neg (Ne.symm hne)]
  constructor
  · intro h; rw [← l1]; exact W_lk hαβ hP h0 h
  · intro h; rw [← l2]; exact W_lk hαβ hP h0 h

open Classical in
theorem seg_phi {c : List V} (hc : c ∈ P) {σ : V × List V × V} (hσ : σ ∈ segs α β c)
    {e : Sym2 V} (he : e ∈ segE σ) :
    phi α β P s₀ e =
      if e1 σ ∈ Wc α β P s₀ then Sym2.map (Equiv.swap α β) e else e := by
  have ok := seg_ok hαβ hP hc hσ
  rcases mem_segE_cases ok he with ⟨hnil, rfl⟩ | ⟨hp, rfl | rfl | ⟨y, z, hy, hz, rfl⟩⟩
  · have h1 : e1 σ = s(σ.1, σ.1) := by simp [e1, hnil]
    unfold phi
    rw [if_neg (W_ab hαβ hP h0 ok.1 ok.2.1), if_neg (by rw [h1]; exact W_ab hαβ hP h0 ok.1 ok.1)]
  · rfl
  · unfold phi
    by_cases hw : e1 σ ∈ Wc α β P s₀
    · rw [if_pos hw, if_pos ((W_ends hαβ hP h0 hc hσ hp).1 hw)]
    · rw [if_neg hw, if_neg (fun h => hw ((W_ends hαβ hP h0 hc hσ hp).2 h))]
  · unfold phi
    rw [if_neg (W_avoid hαβ hP h0 hy hz)]
    by_cases hw : e1 σ ∈ Wc α β P s₀
    · rw [if_pos hw, fl_avoid hy hz]
    · rw [if_neg hw]

/-- One cycle: the edges of the switched cycle are the `phi`-images of the old edges. -/
theorem newCycle_perm {c : List V} (hc : c ∈ P) :
    (cycleEdges (newCycle α β P s₀ c)).Perm ((cycleEdges c).map (phi α β P s₀)) := by
  have H := nf_holds hαβ (hP.isCycle c hc)
  have hsg : segs α β c = (nf α β c).segs α β := rfl
  unfold newCycle
  rcases h : nf α β c with _ | ⟨g, k, r⟩ | ⟨k, p, q⟩ <;> rw [h] at H hsg <;>
    simp only [NF.newCycle, NF.segs] at hsg ⊢
  · refine List.Perm.of_eq (map_eq_self fun e he => ?_).symm
    induction e using Sym2.ind with
    | h y z =>
      have hy : y ∈ c := mem_of_mem_cycleEdges he (Sym2.mem_mk_left y z)
      have hz : z ∈ c := mem_of_mem_cycleEdges he (Sym2.mem_mk_right y z)
      unfold phi
      rw [if_neg (W_avoid hαβ hP h0 ⟨fun h => H.1 (h ▸ hy), fun h => H.2 (h ▸ hy)⟩
        ⟨fun h => H.1 (h ▸ hz), fun h => H.2 (h ▸ hz)⟩)]
  · obtain ⟨_, hrot, _⟩ := H
    have hσ : (g, r, g) ∈ segs α β c := by rw [hsg]; exact List.mem_singleton_self _
    have hall : ∀ e ∈ cycleEdges c, e ∈ segE (g, r, g) := fun e he => by
      have := (cycleEdges_rotate c k).mem_iff.2 he
      rw [hrot, cycleEdges_cons] at this
      exact this
    split_ifs with hw
    · rw [cycleEdges_map]
      refine List.Perm.of_eq (List.map_congr_left fun e he => ?_)
      rw [seg_phi hαβ hP h0 hc hσ (hall e he), if_pos hw]
    · refine List.Perm.of_eq (map_eq_self fun e he => ?_).symm
      rw [seg_phi hαβ hP h0 hc hσ (hall e he), if_neg hw]
  · obtain ⟨hrot, hp, hq⟩ := H
    have hσp : (α, p, β) ∈ segs α β c := by rw [hsg]; simp
    have hσq : (β, q, α) ∈ segs α β c := by rw [hsg]; simp
    have hre : cycleEdges (c.rotate k) = segE (α, p, β) ++ segE (β, q, α) := by
      rw [hrot, cycleEdges_two]; rfl
    have hall : ∀ e ∈ cycleEdges c, e ∈ segE (α, p, β) ∨ e ∈ segE (β, q, α) := fun e he => by
      have := (cycleEdges_rotate c k).mem_iff.2 he
      rw [hre, List.mem_append] at this
      exact this
    have hperm : ((cycleEdges c).map (phi α β P s₀)).Perm
        ((segE (α, p, β)).map (phi α β P s₀) ++ (segE (β, q, α)).map (phi α β P s₀)) := by
      rw [← List.map_append, ← hre]
      exact ((cycleEdges_rotate c k).map _).symm
    split_ifs with hA hB hB
    · rw [cycleEdges_map]
      refine List.Perm.of_eq (List.map_congr_left fun e he => ?_)
      rcases hall e he with h' | h'
      · rw [seg_phi hαβ hP h0 hc hσp h', if_pos hA]
      · rw [seg_phi hαβ hP h0 hc hσq h', if_pos hB]
    · have m1 : (segE (α, p, β)).map (phi α β P s₀) =
          (pe (α :: (p ++ [β]))).map (Sym2.map (Equiv.swap α β)) :=
        List.map_congr_left fun e he => by rw [seg_phi hαβ hP h0 hc hσp he, if_pos hA]
      have m2 : (segE (β, q, α)).map (phi α β P s₀) = pe (β :: (q ++ [α])) :=
        map_eq_self fun e he => by rw [seg_phi hαβ hP h0 hc hσq he, if_neg hB]
      refine List.Perm.trans ?_ hperm.symm
      rw [m1, m2, cycleEdges_two,
        pe_rev_seg (Equiv.swap_apply_left α β) (Equiv.swap_apply_right α β) hp]
      exact (List.reverse_perm _).append_right _
    · have m1 : (segE (α, p, β)).map (phi α β P s₀) = pe (α :: (p ++ [β])) :=
        map_eq_self fun e he => by rw [seg_phi hαβ hP h0 hc hσp he, if_neg hA]
      have m2 : (segE (β, q, α)).map (phi α β P s₀) =
          (pe (β :: (q ++ [α]))).map (Sym2.map (Equiv.swap α β)) :=
        List.map_congr_left fun e he => by rw [seg_phi hαβ hP h0 hc hσq he, if_pos hB]
      refine List.Perm.trans ?_ hperm.symm
      rw [m1, m2, cycleEdges_two,
        pe_rev_seg (Equiv.swap_apply_right α β) (Equiv.swap_apply_left α β) hq]
      exact (List.reverse_perm _).append_left _
    · refine List.Perm.of_eq (map_eq_self fun e he => ?_).symm
      rcases hall e he with h' | h'
      · rw [seg_phi hαβ hP h0 hc hσp h', if_neg hA]
      · rw [seg_phi hαβ hP h0 hc hσq h', if_neg hB]

omit h0 in
/-- The shapes of a switched cycle (V Lemma 24, the bullet list). -/
theorem newCycle_cases {c : List V} (hc : c ∈ P) :
    newCycle α β P s₀ c = c ∨
      (newCycle α β P s₀ c = c.map (Equiv.swap α β) ∧ (α ∈ c ∨ β ∈ c)) ∨
      (α ∈ c ∧ β ∈ c ∧ ∃ k p q, c.rotate k = α :: (p ++ β :: q) ∧
        (newCycle α β P s₀ c = α :: (p.reverse ++ β :: q) ∨
          newCycle α β P s₀ c = α :: (p ++ β :: q.reverse))) := by
  have H := nf_holds hαβ (hP.isCycle c hc)
  unfold newCycle
  rcases h : nf α β c with _ | ⟨g, k, r⟩ | ⟨k, p, q⟩ <;> rw [h] at H <;>
    simp only [NF.newCycle]
  · simp
  · obtain ⟨hg, hrot, _⟩ := H
    have hgc : g ∈ c := List.mem_rotate.1 (by rw [hrot]; exact List.mem_cons_self)
    split_ifs
    · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      rcases hg with rfl | rfl
      · exact Or.inl hgc
      · exact Or.inr hgc
    · exact Or.inl rfl
  · obtain ⟨hrot, _, _⟩ := H
    have hα : α ∈ c := List.mem_rotate.1 (by rw [hrot]; exact List.mem_cons_self)
    have hβ : β ∈ c := List.mem_rotate.1 (by rw [hrot]; simp)
    split_ifs
    · exact Or.inr (Or.inl ⟨rfl, Or.inl hα⟩)
    · exact Or.inr (Or.inr ⟨hα, hβ, k, p, q, hrot, Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨hα, hβ, k, p, q, hrot, Or.inr rfl⟩)
    · exact Or.inl rfl

omit h0 in
theorem newCycle_perm_self {c : List V} (hc : c ∈ P) (hne : newCycle α β P s₀ c ≠ c.map (Equiv.swap α β)) :
    (newCycle α β P s₀ c).Perm c := by
  rcases newCycle_cases hαβ hP (s₀ := s₀) hc with h | ⟨h, _⟩ | ⟨_, _, k, p, q, hrot, h | h⟩
  · rw [h]
  · exact absurd h hne
  · rw [h]
    have : (α :: (p ++ β :: q)).Perm c := by rw [← hrot]; exact List.rotate_perm c k
    exact (((List.reverse_perm p).append_right (β :: q)).cons α).trans this
  · rw [h]
    have : (α :: (p ++ β :: q)).Perm c := by rw [← hrot]; exact List.rotate_perm c k
    exact ((((List.reverse_perm q).cons β).append_left p).cons α).trans this

omit h0 in
theorem newCycle_isCycle {c : List V} (hc : c ∈ P) : IsCycleList (newCycle α β P s₀ c) := by
  have hcy := hP.isCycle c hc
  by_cases hm : newCycle α β P s₀ c = c.map (Equiv.swap α β)
  · rw [hm]; exact hcy.map (Equiv.injective _)
  · have hp := newCycle_perm_self hαβ hP hc hm
    obtain ⟨h1, h2⟩ := isCycleList_iff.1 hcy
    exact isCycleList_iff.2 ⟨hp.nodup_iff.2 h1, by rw [hp.length_eq]; exact h2⟩

/-- A switched cycle agrees with the old one off `{α, β}`. -/
theorem newCycle_agree {c : List V} (hc : c ∈ P) :
    CycAgreeOn {x | x ≠ α ∧ x ≠ β} c (newCycle α β P s₀ c) := by
  refine ⟨?_, ?_, ?_⟩
  · by_cases hm : newCycle α β P s₀ c = c.map (Equiv.swap α β)
    · rw [hm, List.length_map]
    · exact (newCycle_perm_self hαβ hP hc hm).length_eq.symm
  · intro x hx
    by_cases hm : newCycle α β P s₀ c = c.map (Equiv.swap α β)
    · rw [hm, List.mem_map]
      constructor
      · intro hxc; exact ⟨x, hxc, Equiv.swap_apply_of_ne_of_ne hx.1 hx.2⟩
      · rintro ⟨y, hy, hyx⟩
        have : y = x := by
          rw [← Equiv.swap_apply_self α β y, hyx, Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
        rw [← this]; exact hy
    · exact (newCycle_perm_self hαβ hP hc hm).mem_iff.symm
  · intro x hx y hy _
    rw [(newCycle_perm hαβ hP h0 hc).mem_iff, List.mem_map]
    constructor
    · intro h
      refine ⟨s(x, y), h, ?_⟩
      unfold phi
      rw [if_neg (W_avoid hαβ hP h0 hx hy)]
    · rintro ⟨a, ha, hphi⟩
      have : a = s(x, y) := by
        unfold phi at hphi
        split_ifs at hphi
        · have h2 := congrArg (Sym2.map (Equiv.swap α β)) hphi
          rwa [(walkData hαβ hP).fl_fl, fl_avoid hx hy] at h2
        · exact hphi
      rw [← this]; exact ha

end SwitchCycle


/-! ## V Lemma 24 -/

section Main

variable {V : Type*} [DecidableEq V] [Fintype V] {α β : V} {P : List (List V)}

/-- `u ∈ Z(P, α, β) = (Nbd_L(α) ∪ Nbd_L(β)) \ ((Nbd_L(α) ∩ Nbd_L(β)) ∪ {α, β})` for the leave
`L`: `u ∉ {α, β}` and exactly one of `αu`, `βu` is an edge of `L`. -/
def InZ (L : Finset (Sym2 V)) (α β u : V) : Prop :=
  u ≠ α ∧ u ≠ β ∧ Xor' (s(α, u) ∈ L) (s(β, u) ∈ L)

/-- The cycle-by-cycle conclusion of V Lemma 24 (`n` odd), with `π = (α β)`: a cycle avoiding
`α`, `β` is kept; a cycle through exactly one of them becomes `C` or `π(C)`; a cycle
`C = α P β P†`, read from `α` as `α :: p ++ β :: q`, becomes `C`, `π(C)`,
`π(P) ∪ P† = α :: reverse p ++ β :: q` or `P ∪ π(P†) = α :: p ++ β :: reverse q`. -/
def SwitchedCycle (α β : V) (c c' : List V) : Prop :=
  (α ∉ c → β ∉ c → c' = c) ∧
    (Xor' (α ∈ c) (β ∈ c) → c' = c ∨ c' = c.map (Equiv.swap α β)) ∧
    (α ∈ c → β ∈ c → c' = c ∨ c' = c.map (Equiv.swap α β) ∨
      ∃ k p q, c.rotate k = α :: (p ++ β :: q) ∧
        (c' = α :: (p.reverse ++ β :: q) ∨ c' = α :: (p ++ β :: q.reverse)))

theorem edgesOf_map_perm {g : List V → List V} {f : Sym2 V → Sym2 V} (Q : List (List V))
    (h : ∀ c ∈ Q, (cycleEdges (g c)).Perm ((cycleEdges c).map f)) :
    (edgesOf (Q.map g)).Perm ((edgesOf Q).map f) := by
  induction Q with
  | nil => simp [edgesOf]
  | cons c Q ih =>
    rw [List.map_cons, edgesOf_cons, edgesOf_cons, List.map_append]
    exact (h c (by simp)).append (ih fun c hc => h c (List.mem_cons_of_mem _ hc))

theorem switchedCycle_of_cases {c c' : List V}
    (h : c' = c ∨ (c' = c.map (Equiv.swap α β) ∧ (α ∈ c ∨ β ∈ c)) ∨
      (α ∈ c ∧ β ∈ c ∧ ∃ k p q, c.rotate k = α :: (p ++ β :: q) ∧
        (c' = α :: (p.reverse ++ β :: q) ∨ c' = α :: (p ++ β :: q.reverse)))) :
    SwitchedCycle α β c c' := by
  rcases h with h | ⟨h, hab⟩ | ⟨ha, hb, k, p, q, hrot, h⟩
  · exact ⟨fun _ _ => h, fun _ => Or.inl h, fun _ _ => Or.inl h⟩
  · exact ⟨fun na nb => (hab.elim na nb).elim, fun _ => Or.inr h, fun _ _ => Or.inr (Or.inl h)⟩
  · refine ⟨fun na _ => (na ha).elim, fun hx => ?_, fun _ _ => Or.inr (Or.inr ⟨k, p, q, hrot, h⟩)⟩
    rcases hx with ⟨_, h'⟩ | ⟨_, h'⟩
    · exact (h' hb).elim
    · exact (h' ha).elim

theorem fl_slot_α {u : V} (hu : u ≠ α ∧ u ≠ β) :
    Sym2.map (Equiv.swap α β) s(α, u) = s(β, u) := by
  simp [Sym2.map_mk, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hu.1 hu.2]

theorem fl_slot_β {u : V} (hu : u ≠ α ∧ u ≠ β) :
    Sym2.map (Equiv.swap α β) s(β, u) = s(α, u) := by
  simp [Sym2.map_mk, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hu.1 hu.2]

theorem slot_unique {g g' v w : V} (hg' : g' = α ∨ g' = β) (hv : v ≠ α ∧ v ≠ β)
    (h : s(g, v) = s(g', w)) : v = w ∨ (v = g' ∧ False) := by
  rcases Sym2.eq_iff.1 h with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact Or.inl h2
  · exfalso
    rcases hg' with rfl | rfl
    · exact hv.1 h2
    · exact hv.2 h2

variable (α β P) in
open Classical in
/-- The owned one of `αu`, `βu`. -/
noncomputable def start (u : V) : Sym2 V :=
  if s(α, u) ∈ edgesOf P then s(α, u) else s(β, u)

variable (α β) in
open Classical in
/-- The vertex `x` of an edge `αx` or `βx`. -/
noncomputable def vtx (e : Sym2 V) : V :=
  if h : ∃ v, (v ≠ α ∧ v ≠ β) ∧ (e = s(α, v) ∨ e = s(β, v)) then h.choose else α

theorem vtx_eq {e : Sym2 V} {v : V} (hv : v ≠ α ∧ v ≠ β) (he : e = s(α, v) ∨ e = s(β, v)) :
    vtx α β e = v := by
  have hex : ∃ v, (v ≠ α ∧ v ≠ β) ∧ (e = s(α, v) ∨ e = s(β, v)) := ⟨v, hv, he⟩
  unfold vtx
  rw [dif_pos hex]
  obtain ⟨hw, hew⟩ := hex.choose_spec
  have key : ∀ g g', (g' = α ∨ g' = β) → e = s(g, v) → e = s(g', hex.choose) →
      hex.choose = v := by
    intro g g' hg' h1 h2
    rcases slot_unique hg' hv (h1.symm.trans h2) with h | ⟨_, h⟩
    · exact h.symm
    · exact h.elim
  rcases he with h1 | h1 <;> rcases hew with h2 | h2
  · exact key α α (Or.inl rfl) h1 h2
  · exact key α β (Or.inr rfl) h1 h2
  · exact key β α (Or.inl rfl) h1 h2
  · exact key β β (Or.inr rfl) h1 h2

variable (hαβ : α ≠ β) (hP : IsPacking (completeEdges V) P)
include hαβ hP

theorem own_slot_iff {g u : V} (hg : g = α ∨ g = β) (hu : u ≠ α ∧ u ≠ β) :
    Own α β P s(g, u) ↔ s(g, u) ∈ edgesOf P :=
  ⟨own_mem hαβ hP, fun h => own_of_mem hαβ hP h hg hu rfl⟩

theorem own_fl_of_mem {x : Sym2 V} (ho : Own α β P x)
    (hm : Sym2.map (Equiv.swap α β) x ∈ edgesOf P) : Own α β P (Sym2.map (Equiv.swap α β) x) := by
  obtain ⟨g, z, hg, hz, rfl⟩ := own_form hαβ hP ho
  rcases hg with rfl | rfl
  · rw [fl_slot_α hz] at hm ⊢
    exact own_of_mem hαβ hP hm (Or.inr rfl) hz rfl
  · rw [fl_slot_β hz] at hm ⊢
    exact own_of_mem hαβ hP hm (Or.inl rfl) hz rfl

theorem slot_mem_leave {g u : V} (hgu : g ≠ u) :
    s(g, u) ∈ leave (completeEdges V) P ↔ s(g, u) ∉ edgesOf P := by
  rw [mem_leave, mem_completeEdges, Sym2.mk_isDiag_iff]
  exact ⟨fun h => h.2, fun h => ⟨hgu, h⟩⟩

theorem start_spec {u : V} (hu : InZ (leave (completeEdges V) P) α β u) :
    Own α β P (start α β P u) ∧ ¬ Own α β P (Sym2.map (Equiv.swap α β) (start α β P u)) ∧
      (start α β P u = s(α, u) ∨ start α β P u = s(β, u)) := by
  obtain ⟨hua, hub, hx⟩ := hu
  have hu' : u ≠ α ∧ u ≠ β := ⟨hua, hub⟩
  rw [slot_mem_leave hαβ hP (Ne.symm hua), slot_mem_leave hαβ hP (Ne.symm hub)] at hx
  unfold start
  split_ifs with hm
  · refine ⟨(own_slot_iff hαβ hP (Or.inl rfl) hu').2 hm, ?_, Or.inl rfl⟩
    rw [fl_slot_α hu', own_slot_iff hαβ hP (Or.inr rfl) hu']
    rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd hm h1
    · exact h1
  · have hb : s(β, u) ∈ edgesOf P := by
      rcases hx with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact not_not.1 h2
      · exact absurd hm h2
    refine ⟨(own_slot_iff hαβ hP (Or.inr rfl) hu').2 hb, ?_, Or.inr rfl⟩
    rw [fl_slot_β hu', own_slot_iff hαβ hP (Or.inl rfl) hu']
    exact hm

theorem start_eq_of {v : V} (hv : v ≠ α ∧ v ≠ β) {e : Sym2 V} (ho : Own α β P e)
    (hfl : ¬ Own α β P (Sym2.map (Equiv.swap α β) e)) (he : e = s(α, v) ∨ e = s(β, v)) :
    start α β P v = e := by
  unfold start
  rcases he with rfl | rfl
  · rw [if_pos (own_mem hαβ hP ho)]
  · rw [if_neg]
    intro hm
    apply hfl
    rw [fl_slot_β hv]
    exact (own_slot_iff hαβ hP (Or.inl rfl) hv).2 hm

/-- The switch with origin `start u` as a packing: its cycles, edges and equivalence. -/
theorem switch_packing {s₀ : Sym2 V} (h0 : Own α β P s₀) :
    IsPacking (completeEdges V) (P.map (newCycle α β P s₀)) ∧
      List.Forall₂ (SwitchedCycle α β) P (P.map (newCycle α β P s₀)) ∧
      EquivOn {x | x ≠ α ∧ x ≠ β} P (P.map (newCycle α β P s₀)) ∧
      ∀ e, (e ∈ edgesOf (P.map (newCycle α β P s₀)) ↔
        (e ∈ edgesOf P ∧ e ∉ Wc α β P s₀) ∨ Sym2.map (Equiv.swap α β) e ∈ Wc α β P s₀) := by
  have hd := walkData hαβ hP
  have hperm : (edgesOf (P.map (newCycle α β P s₀))).Perm ((edgesOf P).map (phi α β P s₀)) :=
    edgesOf_map_perm P fun c hc => newCycle_perm hαβ hP h0 hc
  have hmem : ∀ e, (e ∈ edgesOf (P.map (newCycle α β P s₀)) ↔
      (e ∈ edgesOf P ∧ e ∉ Wc α β P s₀) ∨ Sym2.map (Equiv.swap α β) e ∈ Wc α β P s₀) := by
    intro e
    rw [hperm.mem_iff, List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      unfold phi
      split_ifs with hw
      · right; rw [hd.fl_fl]; exact hw
      · left; exact ⟨ha, hw⟩
    · rintro (⟨he, hw⟩ | hw)
      · exact ⟨e, he, by unfold phi; rw [if_neg hw]⟩
      · refine ⟨Sym2.map (Equiv.swap α β) e, own_mem hαβ hP (W_own hαβ hP h0 hw), ?_⟩
        unfold phi
        rw [if_pos hw, hd.fl_fl]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, hmem⟩
  · intro c' hc'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
    exact newCycle_isCycle hαβ hP hc
  · refine hperm.nodup_iff.2 (List.Nodup.map_on ?_ hP.nodup)
    intro x hx y hy hxy
    unfold phi at hxy
    split_ifs at hxy with h1 h2 h2
    · have := congrArg (Sym2.map (Equiv.swap α β)) hxy
      rwa [hd.fl_fl, hd.fl_fl] at this
    · exfalso
      apply h2
      rw [← hxy]
      exact W_fl hαβ hP h0 h1
        (own_fl_of_mem hαβ hP (W_own hαβ hP h0 h1) (by rw [hxy]; exact hy))
    · exfalso
      apply h1
      rw [hxy]
      exact W_fl hαβ hP h0 h2
        (own_fl_of_mem hαβ hP (W_own hαβ hP h0 h2) (by rw [← hxy]; exact hx))
    · exact hxy
  · intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (hperm.mem_iff.1 he)
    have hna := mem_completeEdges.1 (hP.subset a ha)
    rw [mem_completeEdges]
    unfold phi
    split_ifs
    · rw [Sym2.isDiag_map (Equiv.injective _)]; exact hna
    · exact hna
  · exact List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun c hc =>
      switchedCycle_of_cases (newCycle_cases hαβ hP hc))
  · exact equivOn_map fun c hc => newCycle_agree hαβ hP h0 hc

omit hαβ hP in
variable (α β P) in
open Classical in
/-- The pairing of `Z`: `u` goes to the terminus of the switch with origin `u`. -/
noncomputable def pairZ (u : V) : V :=
  if InZ (leave (completeEdges V) P) α β u then
    vtx α β (partner (Own α β P) (Sym2.map (Equiv.swap α β)) (lk α β P) (start α β P u))
  else u

/-- **V Lemma 24** (Bryant-Horsley 2009, Lemma 2.1), `n` odd: cycle packings of `K_V`.
`pairZ` pairs up `Z(P, α, β)`; for each `u ∈ Z` the `(α, β)`-switch with origin `u` and terminus
`pairZ u` gives a packing `P'` whose leave differs from `L` exactly in `αu, βu, αv, βv`, whose
cycles are related to those of `P` as in the lemma (`SwitchedCycle`, same order), and which is
equivalent to `P` on `V \ {α, β}` (V §5.1). -/
theorem exists_switch :
    (∀ u, InZ (leave (completeEdges V) P) α β u →
        InZ (leave (completeEdges V) P) α β (pairZ α β P u) ∧ pairZ α β P u ≠ u ∧
          pairZ α β P (pairZ α β P u) = u) ∧
      ∀ u, InZ (leave (completeEdges V) P) α β u → ∃ P' : List (List V),
        IsPacking (completeEdges V) P' ∧ List.Forall₂ (SwitchedCycle α β) P P' ∧
        EquivOn {x | x ≠ α ∧ x ≠ β} P P' ∧
        leave (completeEdges V) P' = symmDiff (leave (completeEdges V) P)
          {s(α, u), s(β, u), s(α, pairZ α β P u), s(β, pairZ α β P u)} := by
  have hd := walkData hαβ hP
  have setup : ∀ u, InZ (leave (completeEdges V) P) α β u → ∃ s₀ e' x,
      start α β P u = s₀ ∧ Own α β P s₀ ∧ ¬ Own α β P (Sym2.map (Equiv.swap α β) s₀) ∧
      (s₀ = s(α, u) ∨ s₀ = s(β, u)) ∧ e' ≠ s₀ ∧ Own α β P e' ∧
      ¬ Own α β P (Sym2.map (Equiv.swap α β) e') ∧ e' ∈ Wc α β P s₀ ∧
      (∀ y ∈ Wc α β P s₀, ¬ Own α β P (Sym2.map (Equiv.swap α β) y) → y = s₀ ∨ y = e') ∧
      partner (Own α β P) (Sym2.map (Equiv.swap α β)) (lk α β P) e' = s₀ ∧
      (x ≠ α ∧ x ≠ β) ∧ (e' = s(α, x) ∨ e' = s(β, x)) ∧ pairZ α β P u = x ∧
      start α β P x = e' := by
    intro u hu
    obtain ⟨h0, h0', hs⟩ := start_spec hαβ hP hu
    generalize hs₀ : start α β P u = s₀ at h0 h0' hs
    obtain ⟨hne, he, he', hre, hfree, hpp⟩ := walk_spec hd h0 h0'
    generalize he'd : partner (Own α β P) (Sym2.map (Equiv.swap α β)) (lk α β P) s₀ = e'
      at hne he he' hre hfree hpp
    obtain ⟨g, x, hg, hx, hex⟩ := own_form hαβ hP he
    have hex' : e' = s(α, x) ∨ e' = s(β, x) := by
      rcases hg with rfl | rfl
      · exact Or.inl hex
      · exact Or.inr hex
    have hpu : pairZ α β P u = x := by
      unfold pairZ
      rw [if_pos hu, hs₀, he'd]
      exact vtx_eq hx hex'
    exact ⟨s₀, e', x, rfl, h0, h0', hs, hne, he, he', hre, hfree, hpp, hx, hex', hpu,
      start_eq_of hαβ hP hx he he' hex'⟩
  have hZ : ∀ u, InZ (leave (completeEdges V) P) α β u →
      InZ (leave (completeEdges V) P) α β (pairZ α β P u) := by
    intro u hu
    obtain ⟨s₀, e', x, _, _, _, _, _, he, he', _, _, _, hx, hex', hpu, _⟩ := setup u hu
    rw [hpu]
    refine ⟨hx.1, hx.2, ?_⟩
    rw [slot_mem_leave hαβ hP (Ne.symm hx.1), slot_mem_leave hαβ hP (Ne.symm hx.2)]
    rcases hex' with h | h
    · have ha : s(α, x) ∈ edgesOf P := by rw [← h]; exact own_mem hαβ hP he
      have hb : s(β, x) ∉ edgesOf P := fun hm =>
        he' (by rw [h, fl_slot_α hx]; exact (own_slot_iff hαβ hP (Or.inr rfl) hx).2 hm)
      exact Or.inr ⟨hb, not_not.2 ha⟩
    · have hb : s(β, x) ∈ edgesOf P := by rw [← h]; exact own_mem hαβ hP he
      have ha : s(α, x) ∉ edgesOf P := fun hm =>
        he' (by rw [h, fl_slot_β hx]; exact (own_slot_iff hαβ hP (Or.inl rfl) hx).2 hm)
      exact Or.inl ⟨ha, not_not.2 hb⟩
  refine ⟨fun u hu => ⟨hZ u hu, ?_, ?_⟩, fun u hu => ?_⟩
  · obtain ⟨s₀, e', x, hs₀, _, _, _, hne, _, _, _, _, _, _, _, hpu, hsx⟩ := setup u hu
    rw [hpu]
    intro hxu
    apply hne
    rw [← hsx, hxu, hs₀]
  · obtain ⟨s₀, e', x, _, _, _, hs, _, _, _, _, _, hpp, _, _, hpu, hsx⟩ := setup u hu
    have hZx := hZ u hu
    rw [hpu] at hZx ⊢
    unfold pairZ
    rw [if_pos hZx, hsx, hpp]
    exact vtx_eq ⟨hu.1, hu.2.1⟩ hs
  · obtain ⟨s₀, e', x, _, h0, h0', hs, _, _, he', he'W, hfree, _, hx, hex', hpu, _⟩ :=
      setup u hu
    have hu' : u ≠ α ∧ u ≠ β := ⟨hu.1, hu.2.1⟩
    obtain ⟨hpk, hF, hE, hmem⟩ := switch_packing hαβ hP h0
    refine ⟨_, hpk, hF, hE, ?_⟩
    rw [hpu]
    have hs0W : s₀ ∈ Wc α β P s₀ := Relation.ReflTransGen.refl
    have hD : ∀ e, e ∈ ({s(α, u), s(β, u), s(α, x), s(β, x)} : Finset (Sym2 V)) ↔
        (e = s₀ ∨ e = Sym2.map (Equiv.swap α β) s₀ ∨ e = e' ∨
          e = Sym2.map (Equiv.swap α β) e') := by
      intro e
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hs with h1 | h1 <;> rcases hex' with h2 | h2 <;> rw [h1, h2] <;>
        simp only [fl_slot_α hu', fl_slot_β hu', fl_slot_α hx, fl_slot_β hx] <;> tauto
    have hEfl : ∀ y, y ∈ completeEdges V ↔ Sym2.map (Equiv.swap α β) y ∈ completeEdges V := by
      intro y
      rw [mem_completeEdges, mem_completeEdges, Sym2.isDiag_map (Equiv.injective _)]
    ext e
    rw [Finset.mem_symmDiff, mem_leave, mem_leave, hmem, hD]
    by_cases hw : e ∈ Wc α β P s₀ <;> by_cases hfw : Sym2.map (Equiv.swap α β) e ∈ Wc α β P s₀
    · have heP := own_mem hαβ hP (W_own hαβ hP h0 hw)
      have hnD : ¬(e = s₀ ∨ e = Sym2.map (Equiv.swap α β) s₀ ∨ e = e' ∨
          e = Sym2.map (Equiv.swap α β) e') := by
        rintro (rfl | rfl | rfl | rfl)
        · exact h0' (W_own hαβ hP h0 hfw)
        · exact h0' (W_own hαβ hP h0 hw)
        · exact he' (W_own hαβ hP h0 hfw)
        · exact he' (W_own hαβ hP h0 hw)
      refine iff_of_false (fun h => h.2 (Or.inr hfw)) ?_
      rintro (⟨⟨_, h⟩, _⟩ | ⟨h, _⟩)
      · exact h heP
      · exact hnD h
    · have hfo : ¬ Own α β P (Sym2.map (Equiv.swap α β) e) := fun h => hfw (W_fl hαβ hP h0 hw h)
      have heP := own_mem hαβ hP (W_own hαβ hP h0 hw)
      have hD' : e = s₀ ∨ e = e' := hfree e hw hfo
      have heE : e ∈ completeEdges V := hP.subset e heP
      have hDe : e = s₀ ∨ e = Sym2.map (Equiv.swap α β) s₀ ∨ e = e' ∨
          e = Sym2.map (Equiv.swap α β) e' := by
        rcases hD' with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
      refine iff_of_true ⟨heE, ?_⟩ (Or.inr ⟨hDe, fun h => h.2 heP⟩)
      rintro (⟨_, h⟩ | h)
      · exact h hw
      · exact hfw h
    · have heo : ¬ Own α β P e := by
        intro h
        apply hw
        have h2 : Own α β P (Sym2.map (Equiv.swap α β) (Sym2.map (Equiv.swap α β) e)) := by
          rw [hd.fl_fl]; exact h
        have := W_fl hαβ hP h0 hfw h2
        rw [hd.fl_fl] at this
        exact this
      have hD' : Sym2.map (Equiv.swap α β) e = s₀ ∨ Sym2.map (Equiv.swap α β) e = e' := by
        apply hfree _ hfw
        rw [hd.fl_fl]; exact heo
      have hDe : e = s₀ ∨ e = Sym2.map (Equiv.swap α β) s₀ ∨ e = e' ∨
          e = Sym2.map (Equiv.swap α β) e' := by
        rcases hD' with h | h
        · right; left; rw [← h, hd.fl_fl]
        · right; right; right; rw [← h, hd.fl_fl]
      have heP : e ∉ edgesOf P := by
        intro hm
        apply heo
        have hm' : Sym2.map (Equiv.swap α β) (Sym2.map (Equiv.swap α β) e) ∈ edgesOf P := by
          rw [hd.fl_fl]; exact hm
        have := own_fl_of_mem hαβ hP (W_own hαβ hP h0 hfw) hm'
        rw [hd.fl_fl] at this
        exact this
      have heE : e ∈ completeEdges V :=
        (hEfl e).2 (hP.subset _ (own_mem hαβ hP (W_own hαβ hP h0 hfw)))
      refine iff_of_false (fun h => h.2 (Or.inr hfw)) ?_
      rintro (⟨_, h⟩ | ⟨_, h⟩)
      · exact h hDe
      · exact h ⟨heE, heP⟩
    · have hnD : ¬(e = s₀ ∨ e = Sym2.map (Equiv.swap α β) s₀ ∨ e = e' ∨
          e = Sym2.map (Equiv.swap α β) e') := by
        rintro (rfl | rfl | rfl | rfl)
        · exact hw hs0W
        · exact hfw (by rw [hd.fl_fl]; exact hs0W)
        · exact hw he'W
        · exact hfw (by rw [hd.fl_fl]; exact he'W)
      constructor
      · rintro ⟨hE, h⟩
        exact Or.inl ⟨⟨hE, fun hm => h (Or.inl ⟨hm, hw⟩)⟩, hnD⟩
      · rintro (⟨⟨hE, hnp⟩, _⟩ | ⟨h, _⟩)
        · refine ⟨hE, ?_⟩
          rintro (⟨hm, _⟩ | h)
          · exact hnp hm
          · exact hfw h
        · exact (hnD h).elim

end Main

end Alspach
