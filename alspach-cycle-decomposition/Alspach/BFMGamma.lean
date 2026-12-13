module

public import Alspach.BFMCycle

@[expose] public section

/-!
# BFM, part 2: the graphs `Γ(α, k, c)` of Bermond-Favaron-Maheo

Vertices `(i, j) : Fin α × ZMod k`. First-kind edges `{v, A v}`, `A (i, j) = (i, j + 1)`;
second-kind edges `{v, B v}`, `B (i, j) = (i + 1, j)` for `i + 1 < α` and
`B (α - 1, j) = (0, j + c)` (BFM 1989 §2, class `Γ(α, β)`).

A Hamilton decomposition is stored as a 2-colouring (`cA v` colours `{v, A v}`, `cB v` colours
`{v, B v}`) with: two edges of each colour at every vertex (`deg`), each colour class connected
(`conn`), and BFM's property P on the wrap edges `{(α - 1, j), (0, j + c)}` (`wrap`).
`HD.exists_cycle` turns each colour class into a cycle list through all `α k` vertices.
-/

namespace Alspach
namespace BFM

abbrev Vx (α k : ℕ) := Fin α × ZMod k

section Steps

variable {α k : ℕ}

def A (v : Vx α k) : Vx α k := (v.1, v.2 + 1)
def Ai (v : Vx α k) : Vx α k := (v.1, v.2 - 1)
def B (c : ZMod k) (v : Vx α k) : Vx α k :=
  if h : v.1.val + 1 < α then (⟨v.1.val + 1, h⟩, v.2)
  else (⟨0, by have := v.1.isLt; omega⟩, v.2 + c)
def Bi (c : ZMod k) (v : Vx α k) : Vx α k :=
  if h : 0 < v.1.val then (⟨v.1.val - 1, by have := v.1.isLt; omega⟩, v.2)
  else (⟨α - 1, by have := v.1.isLt; omega⟩, v.2 - c)

@[simp] theorem A_mk (i : Fin α) (j : ZMod k) : A (i, j) = (i, j + 1) := rfl
@[simp] theorem Ai_mk (i : Fin α) (j : ZMod k) : Ai (i, j) = (i, j - 1) := rfl

theorem A_Ai (v : Vx α k) : A (Ai v) = v := by
  obtain ⟨i, j⟩ := v; simp
theorem Ai_A (v : Vx α k) : Ai (A v) = v := by
  obtain ⟨i, j⟩ := v; simp

theorem B_lt' (c : ZMod k) (a : ℕ) (ha : a < α) (h : a + 1 < α) (j : ZMod k) :
    B c ((⟨a, ha⟩ : Fin α), j) = (⟨a + 1, h⟩, j) := by
  simp [B, h]

theorem B_last' (c : ZMod k) (a : ℕ) (ha : a < α) (h : a + 1 = α) (j : ZMod k) :
    B c ((⟨a, ha⟩ : Fin α), j) = (⟨0, by omega⟩, j + c) := by
  simp [B, show ¬ (a + 1 < α) by omega]

theorem Bi_succ (c : ZMod k) (a : ℕ) (ha : a + 1 < α) (j : ZMod k) :
    Bi c ((⟨a + 1, ha⟩ : Fin α), j) = (⟨a, by omega⟩, j) := by
  simp [Bi]

theorem Bi_zero' (c : ZMod k) (ha : 0 < α) (j : ZMod k) :
    Bi c ((⟨0, ha⟩ : Fin α), j) = (⟨α - 1, by omega⟩, j - c) := by
  simp [Bi]

theorem vx_ext {a b : ℕ} (ha : a < α) (hb : b < α) {j j' : ZMod k} (h : a = b) (hj : j = j') :
    ((⟨a, ha⟩ : Fin α), j) = (⟨b, hb⟩, j') := by
  subst h; subst hj; rfl

theorem B_Bi (c : ZMod k) (v : Vx α k) : B c (Bi c v) = v := by
  obtain ⟨⟨a, ha⟩, j⟩ := v
  rcases a with _ | a
  · rw [Bi_zero' c ha, B_last' c (α - 1) (by omega) (by omega)]
    exact vx_ext _ _ rfl (sub_add_cancel j c)
  · rw [Bi_succ c a ha, B_lt' c a (by omega) ha]

theorem Bi_B (c : ZMod k) (v : Vx α k) : Bi c (B c v) = v := by
  obtain ⟨⟨a, ha⟩, j⟩ := v
  by_cases h : a + 1 < α
  · rw [B_lt' c a ha h, Bi_succ c a h]
  · rw [B_last' c a ha (by omega), Bi_zero' c (by omega)]
    exact vx_ext _ _ (by omega) (add_sub_cancel_right j c)

theorem A_B (c : ZMod k) (v : Vx α k) : A (B c v) = B c (A v) := by
  obtain ⟨⟨a, ha⟩, j⟩ := v
  by_cases h : a + 1 < α
  · show A (B c (⟨a, ha⟩, j)) = B c (⟨a, ha⟩, j + 1)
    rw [B_lt' c a ha h j, B_lt' c a ha h (j + 1), A_mk]
  · show A (B c (⟨a, ha⟩, j)) = B c (⟨a, ha⟩, j + 1)
    rw [B_last' c a ha (by omega) j, B_last' c a ha (by omega) (j + 1), A_mk]
    exact vx_ext _ _ rfl (add_right_comm j c 1)

end Steps

section Simple

variable {α k : ℕ} [NeZero k]

theorem natCast_ne_zero_of_lt {a : ℕ} (h0 : 0 < a) (h : a < k) : ((a : ℕ) : ZMod k) ≠ 0 := by
  intro he
  have := congrArg ZMod.val he
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt h] at this
  omega

theorem one_ne_zero' (hk : 2 ≤ k) : (1 : ZMod k) ≠ 0 := by
  have := natCast_ne_zero_of_lt (k := k) (a := 1) (by omega) (by omega)
  simpa using this

theorem two_ne_zero' (hk : 3 ≤ k) : (2 : ZMod k) ≠ 0 := by
  have := natCast_ne_zero_of_lt (k := k) (a := 2) (by omega) (by omega)
  simpa using this

/-- Simplicity of `Γ(α, k, c)` (no loops, no multiple edges). -/
structure Simple (α k : ℕ) (c : ZMod k) : Prop where
  pos : 0 < α
  k3 : 3 ≤ k
  one : α = 1 → c ≠ 1 ∧ c ≠ -1 ∧ 2 * c ≠ 0
  two : α = 2 → c ≠ 0

variable {c : ZMod k}

theorem Simple.A_ne (hs : Simple α k c) (v : Vx α k) : A v ≠ v := by
  obtain ⟨i, j⟩ := v
  intro h
  have : j + 1 = j := congrArg Prod.snd h
  exact one_ne_zero' (k := k) (by have := hs.k3; omega) (by linear_combination this)

theorem Simple.AA_ne (hs : Simple α k c) (v : Vx α k) : A (A v) ≠ v := by
  obtain ⟨i, j⟩ := v
  intro h
  have : j + 1 + 1 = j := congrArg Prod.snd h
  exact two_ne_zero' hs.k3 (by linear_combination this)

theorem Simple.B_ne (hs : Simple α k c) (v : Vx α k) : B c v ≠ v := by
  obtain ⟨⟨a, ha⟩, j⟩ := v
  by_cases h : a + 1 < α
  · rw [B_lt' c a ha h]
    intro he
    have := congrArg (fun w : Vx α k => w.1.val) he
    simp at this
  · rw [B_last' c a ha (by omega)]
    intro he
    have h1 := congrArg (fun w : Vx α k => w.1.val) he
    have h2 : j + c = j := congrArg Prod.snd he
    simp at h1
    have hα : α = 1 := by omega
    obtain ⟨_, _, h2c⟩ := hs.one hα
    exact h2c (by linear_combination 2 * h2)

theorem Simple.A_ne_B (hs : Simple α k c) (v : Vx α k) : A v ≠ B c v := by
  obtain ⟨⟨a, ha⟩, j⟩ := v
  by_cases h : a + 1 < α
  · rw [B_lt' c a ha h, A_mk]
    intro he
    have := congrArg (fun w : Vx α k => w.1.val) he
    simp at this
  · rw [B_last' c a ha (by omega), A_mk]
    intro he
    have h1 := congrArg (fun w : Vx α k => w.1.val) he
    have h2 : j + 1 = j + c := congrArg Prod.snd he
    simp at h1
    have hα : α = 1 := by omega
    obtain ⟨hc1, _, _⟩ := hs.one hα
    exact hc1 (by linear_combination -h2)

theorem Simple.AB_ne (hs : Simple α k c) (v : Vx α k) : A (B c v) ≠ v := by
  obtain ⟨⟨a, ha⟩, j⟩ := v
  by_cases h : a + 1 < α
  · rw [B_lt' c a ha h, A_mk]
    intro he
    have := congrArg (fun w : Vx α k => w.1.val) he
    simp at this
  · rw [B_last' c a ha (by omega), A_mk]
    intro he
    have h1 := congrArg (fun w : Vx α k => w.1.val) he
    have h2 : j + c + 1 = j := congrArg Prod.snd he
    simp at h1
    have hα : α = 1 := by omega
    obtain ⟨_, hcm, _⟩ := hs.one hα
    exact hcm (by linear_combination h2)

theorem Simple.BB_ne (hs : Simple α k c) (v : Vx α k) : B c (B c v) ≠ v := by
  obtain ⟨⟨a, ha⟩, j⟩ := v
  by_cases h : a + 1 < α
  · rw [B_lt' c a ha h]
    by_cases h' : a + 1 + 1 < α
    · rw [B_lt' c (a + 1) h h']
      intro he
      have := congrArg (fun w : Vx α k => w.1.val) he
      simp at this
      omega
    · rw [B_last' c (a + 1) h (by omega)]
      intro he
      have h1 := congrArg (fun w : Vx α k => w.1.val) he
      have h2 : j + c = j := congrArg Prod.snd he
      simp at h1
      exact hs.two (by omega) (by linear_combination h2)
  · rw [B_last' c a ha (by omega)]
    by_cases h' : 0 + 1 < α
    · rw [B_lt' c 0 (by omega) h']
      intro he
      have h1 := congrArg (fun w : Vx α k => w.1.val) he
      have h2 : j + c = j := congrArg Prod.snd he
      simp at h1
      exact hs.two (by omega) (by linear_combination h2)
    · rw [B_last' c 0 (by omega) (by omega)]
      intro he
      have h2 : j + c + c = j := congrArg Prod.snd he
      obtain ⟨_, _, h2c⟩ := hs.one (by omega)
      exact h2c (by linear_combination h2)

/-- The four neighbours `A v, Ai v, B v, Bi v` are pairwise distinct. -/
theorem Simple.nbrs (hs : Simple α k c) (v : Vx α k) :
    A v ≠ Ai v ∧ A v ≠ B c v ∧ A v ≠ Bi c v ∧ Ai v ≠ B c v ∧ Ai v ≠ Bi c v ∧
      B c v ≠ Bi c v := by
  refine ⟨fun h => ?_, hs.A_ne_B v, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · apply hs.AA_ne v; rw [h, A_Ai]
  · apply hs.AB_ne v; rw [A_B, h, B_Bi]
  · apply hs.AB_ne v; rw [← h, A_Ai]
  · apply hs.A_ne_B v
    have h2 : B c (Ai v) = v := by rw [h, B_Bi]
    have h3 := congrArg A h2
    rw [A_B, A_Ai] at h3
    exact h3.symm
  · apply hs.BB_ne v; rw [h, B_Bi]

theorem Simple.Ai_ne (hs : Simple α k c) (v : Vx α k) : Ai v ≠ v := by
  intro h
  have h2 := congrArg A h
  rw [A_Ai] at h2
  exact hs.A_ne v h2.symm

theorem Simple.Bi_ne (hs : Simple α k c) (v : Vx α k) : Bi c v ≠ v := by
  intro h
  have h2 := congrArg (B c) h
  rw [B_Bi] at h2
  exact hs.B_ne v h2.symm

end Simple

section Colour

variable {α k : ℕ} [NeZero k]

/-- The edges of colour `b`. -/
def Fb (c : ZMod k) (cA cB : Vx α k → Bool) (b : Bool) : Finset (Sym2 (Vx α k)) :=
  (Finset.univ.filter (fun v => cA v = b)).image (fun v => s(v, A v)) ∪
    (Finset.univ.filter (fun v => cB v = b)).image (fun v => s(v, B c v))

theorem mem_Fb {c : ZMod k} {cA cB : Vx α k → Bool} {b : Bool} {v x : Vx α k} :
    s(v, x) ∈ Fb c cA cB b ↔ (x = A v ∧ cA v = b) ∨ (x = Ai v ∧ cA (Ai v) = b) ∨
      (x = B c v ∧ cB v = b) ∨ (x = Bi c v ∧ cB (Bi c v) = b) := by
  simp only [Fb, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Sym2.eq_iff]
  constructor
  · rintro (⟨y, hy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨y, hy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl ⟨rfl, hy⟩
    · exact Or.inr (Or.inl ⟨(Ai_A _).symm, by rw [Ai_A]; exact hy⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hy⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨(Bi_B c _).symm, by rw [Bi_B]; exact hy⟩))
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact Or.inl ⟨v, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨Ai v, h, Or.inr ⟨rfl, A_Ai v⟩⟩
    · exact Or.inr ⟨v, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨Bi c v, h, Or.inr ⟨rfl, B_Bi c v⟩⟩

theorem A_mem_Fb {c : ZMod k} {cA cB : Vx α k → Bool} (v : Vx α k) :
    s(v, A v) ∈ Fb c cA cB (cA v) :=
  mem_Fb.2 (Or.inl ⟨rfl, rfl⟩)

theorem B_mem_Fb {c : ZMod k} {cA cB : Vx α k → Bool} (v : Vx α k) :
    s(v, B c v) ∈ Fb c cA cB (cB v) :=
  mem_Fb.2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

/-- One step along an edge of colour `b`. -/
def Step (c : ZMod k) (cA cB : Vx α k → Bool) (b : Bool) (u v : Vx α k) : Prop :=
  (v = A u ∧ cA u = b) ∨ (u = A v ∧ cA v = b) ∨ (v = B c u ∧ cB u = b) ∨
    (u = B c v ∧ cB v = b)

/-- Reachability inside colour class `b`. -/
abbrev Reach (c : ZMod k) (cA cB : Vx α k → Bool) (b : Bool) :=
  Relation.ReflTransGen (Step c cA cB b)

variable {c : ZMod k} {cA cB : Vx α k → Bool} {b : Bool}

theorem Step.symm {u v : Vx α k} (h : Step c cA cB b u v) : Step c cA cB b v u := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

theorem Reach.symm' {u v : Vx α k} (h : Reach c cA cB b u v) : Reach c cA cB b v u :=
  by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih => exact Relation.ReflTransGen.head (Step.symm hst) ih

theorem _root_.Relation.ReflTransGen.symm' {u v : Vx α k}
    (h : Relation.ReflTransGen (Step c cA cB b) u v) : Relation.ReflTransGen (Step c cA cB b) v u :=
  Reach.symm' h

theorem reach_A (u : Vx α k) (h : cA u = b) : Reach c cA cB b u (A u) :=
  Relation.ReflTransGen.single (Or.inl ⟨rfl, h⟩)

theorem reach_B (u : Vx α k) (h : cB u = b) : Reach c cA cB b u (B c u) :=
  Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))

/-- Walk up a column along first-kind edges `(i, x) — (i, x + 1)`, `s ≤ x < e`. -/
theorem chainA (i : Fin α) (s e : ℕ) (hse : s ≤ e)
    (h : ∀ x : ℕ, s ≤ x → x < e → cA (i, (x : ZMod k)) = b) :
    Reach c cA cB b (i, (s : ZMod k)) (i, (e : ZMod k)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hse
  induction d with
  | zero => exact Relation.ReflTransGen.refl
  | succ d ih =>
    have h1 := ih (by omega) (fun x h1 h2 => h x h1 (by omega))
    refine h1.trans ?_
    have h2 := reach_A (c := c) (cB := cB) (i, ((s + d : ℕ) : ZMod k)) (h (s + d) (by omega) (by omega))
    rw [A_mk] at h2
    have e : ((s + d : ℕ) : ZMod k) + 1 = ((s + (d + 1) : ℕ) : ZMod k) := by push_cast; ring
    rwa [e] at h2

end Colour

/-- A Hamilton decomposition of `Γ(α, k, c)` with property P on the wrap edges. -/
structure HD (α k : ℕ) [NeZero k] (c : ZMod k) where
  cA : Vx α k → Bool
  cB : Vx α k → Bool
  deg : ∀ v, [cA v, cA (Ai v), cB v, cB (Bi c v)].count true = 2
  conn : ∀ b u v, Reach c cA cB b u v
  wrap : ∀ b, ∃ v : Vx α k, v.1.val + 1 = α ∧ cB v = b

section ToLists

variable {α k : ℕ} [NeZero k] {c : ZMod k}

theorem step_adj (hs : Simple α k c) {cA cB : Vx α k → Bool} {b : Bool} {u v : Vx α k}
    (h : Step c cA cB b u v) : s(u, v) ∈ Fb c cA cB b ∧ u ≠ v := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact ⟨mem_Fb.2 (Or.inl ⟨rfl, h⟩), (hs.A_ne u).symm⟩
  · exact ⟨mem_Fb.2 (Or.inr (Or.inl ⟨(Ai_A v).symm, by rw [Ai_A]; exact h⟩)), hs.A_ne v⟩
  · exact ⟨mem_Fb.2 (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))), (hs.B_ne u).symm⟩
  · exact ⟨mem_Fb.2 (Or.inr (Or.inr (Or.inr ⟨(Bi_B c v).symm, by rw [Bi_B]; exact h⟩))),
      hs.B_ne v⟩

/-- Each colour class of an `HD` is one cycle through all `α k` vertices. -/
theorem HD.exists_cycle (hs : Simple α k c) (H : HD α k c) (b : Bool) :
    ∃ l : List (Vx α k), IsCycleList l ∧ l.length = α * k ∧
      ∀ e, e ∈ cycleEdges l ↔ e ∈ Fb c H.cA H.cB b := by
  have hdeg : ∀ v : Vx α k, ∃ u w : Vx α k, u ≠ w ∧
      ∀ x, s(v, x) ∈ Fb c H.cA H.cB b ↔ (x = u ∨ x = w) := by
    intro v
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hs.nbrs v
    obtain ⟨u, w, huw, h⟩ := pick2 (A v) (Ai v) (B c v) (Bi c v) n1 n2 n3 n4 n5 n6
      _ _ _ _ b (H.deg v)
    exact ⟨u, w, huw, fun x => by rw [mem_Fb]; exact h x⟩
  have hloop : ∀ e ∈ Fb c H.cA H.cB b, ¬ e.IsDiag := by
    intro e he
    induction e using Sym2.ind with
    | h v x =>
      rw [Sym2.mk_isDiag_iff]
      rintro rfl
      rcases mem_Fb.1 he with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact hs.A_ne v h.symm
      · exact hs.Ai_ne v h.symm
      · exact hs.B_ne v h.symm
      · exact hs.Bi_ne v h.symm
  obtain ⟨l, h1, h2, h3⟩ := exists_cycleList (Fb c H.cA H.cB b) hdeg hloop
    (⟨0, hs.pos⟩, 0) (fun v => by
      rw [SimpleGraph.reachable_iff_reflTransGen]
      have hr := H.conn b (⟨0, hs.pos⟩, 0) v
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hxy ih =>
        refine ih.tail ?_
        obtain ⟨hm, hne⟩ := step_adj hs hxy
        rw [SimpleGraph.fromEdgeSet_adj]
        exact ⟨Finset.mem_coe.2 hm, hne⟩)
  refine ⟨l, h1, ?_, h3⟩
  rw [h2, Fintype.card_prod, Fintype.card_fin, ZMod.card]

/-- The two colour classes share no edge. -/
theorem Fb_disj (hs : Simple α k c) (cA cB : Vx α k → Bool) {e : Sym2 (Vx α k)}
    (h1 : e ∈ Fb c cA cB true) (h2 : e ∈ Fb c cA cB false) : False := by
  revert h1 h2
  induction e using Sym2.ind with
  | h v x =>
    intro m1 m2
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hs.nbrs v
    have d1 := mem_Fb.1 m1
    have d2 := mem_Fb.1 m2
    rcases d1 with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩ <;>
    rcases d2 with ⟨e2, c2⟩ | ⟨e2, c2⟩ | ⟨e2, c2⟩ | ⟨e2, c2⟩ <;>
    rw [e1] at e2 <;>
    first
    | (rw [c1] at c2; exact Bool.noConfusion c2)
    | (rw [e2] at c1; rw [c1] at c2; exact Bool.noConfusion c2)
    | (rw [← e2] at c1; rw [c1] at c2; exact Bool.noConfusion c2)
    | exact n1 e2 | exact n2 e2 | exact n3 e2 | exact n4 e2 | exact n5 e2 | exact n6 e2
    | exact n1 e2.symm | exact n2 e2.symm | exact n3 e2.symm | exact n4 e2.symm
    | exact n5 e2.symm | exact n6 e2.symm
    | (simp_all; done)

end ToLists

end BFM
end Alspach
