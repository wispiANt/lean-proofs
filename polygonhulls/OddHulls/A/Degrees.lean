module

public import OddHulls.A.Labels

/-! Spanning trees of animals: existence, degrees, and which edges a gap can use. The combinatorics is in `Tree.lean`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.A
open Real Set Relation
open Chains (ang rad ang_facts)
open scoped Classical

/-- A spanning tree of the graph of shared sides, from `SimpleGraph.Connected.exists_isTree_le`. -/
theorem tree : Target.tree := by
  intro k m P σ hk ho A
  let G : SimpleGraph (Fin (m + 1)) :=
    { Adj := fun i j => ∃ h, Step k P σ i h j
      symm := ⟨fun _ _ ⟨h, S⟩ => ⟨h + k, Step.symm hk ho S⟩⟩
      loopless := ⟨fun _ ⟨_, S⟩ => Step.ne S rfl⟩ }
  have hG : G.Connected := ⟨fun i j => by
    induction A.linked i j with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ h ih => exact ih.trans (SimpleGraph.Adj.reachable h)⟩
  obtain ⟨T, hT, tT⟩ := hG.exists_isTree_le
  have hc : Fintype.card T.edgeSet = m := by
    have := tT.card_edgeFinset
    rw [Fintype.card_fin, SimpleGraph.edgeFinset_card] at this; omega
  let E : Fin m ≃ T.edgeSet := (Fintype.equivFinOfCardEq hc).symm
  have ends : ∀ e, ∃ a b, (E e).1 = s(a, b) := fun e => by
    induction h : (E e).1 with
    | _ a b => exact ⟨a, b, rfl⟩
  choose u v huv using ends
  have adj : ∀ e, T.Adj (u e) (v e) := fun e => by
    have := (E e).2; rwa [huv e] at this
  choose h hs using fun e => hT (adj e)
  refine ⟨u, v, h, hs, fun i j => ?_⟩
  refine ReflTransGen.mono ?_ _ _ ((SimpleGraph.reachable_iff_reflTransGen i j).mp (tT.connected i j))
  intro a b hab
  refine ⟨E.symm ⟨s(a, b), hab⟩, ?_⟩
  have := huv (E.symm ⟨s(a, b), hab⟩)
  rw [E.apply_symm_apply] at this
  rcases Sym2.eq_iff.mp this with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1.symm, h2.symm⟩
  · exact .inr ⟨h2.symm, h1.symm⟩

section
variable {k m : ℕ} {P : Fin (m + 1) → Point} {σ : Fin (m + 1) → ℤ} {u v : Fin m → Fin (m + 1)} {h : Fin m → ℤ}

/-- Direction of edge `e` seen from its end `i`. -/
def dir (u : Fin m → Fin (m + 1)) (h : Fin m → ℤ) (k : ℕ) (i : Fin (m + 1)) (e : Fin m) : ℤ :=
  if u e = i then h e else h e + k

theorem dir_step (hk : 5 ≤ k) (ho : Odd k) (T : Tree u v h k P σ) {i j : Fin (m + 1)} {e : Fin m}
    (hj : Joins u v e i j) : Step k P σ i (dir u h k i e) j := by
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [dir, ite_true]; exact T.step e
  · simp only [dir, Step.ne (T.step e), ite_false]; exact Step.symm hk ho (T.step e)

theorem out_eq (T : Tree u v h k P σ) (i : Fin (m + 1)) :
    out u v h k i = (inc u v i).image fun e => (dir u h k i e : ZMod (2 * k)) := by
  ext d
  simp only [out, inc, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩)
    · exact ⟨e, .inl rfl, by simp [dir]⟩
    · exact ⟨e, .inr rfl, by simp [dir, Step.ne (T.step e)]⟩
  · rintro ⟨e, he, rfl⟩
    by_cases hu : u e = i
    · exact .inl ⟨e, hu, by simp [dir, hu]⟩
    · exact .inr ⟨e, he.resolve_left hu, by simp [dir, hu]⟩

theorem dir_inj (hk : 5 ≤ k) (ho : Odd k) (A : Animal k P σ) (T : Tree u v h k P σ) (i : Fin (m + 1)) :
    Set.InjOn (fun e => (dir u h k i e : ZMod (2 * k))) (inc u v i) := by
  intro e he f hf hef
  obtain ⟨j, hj⟩ := mem_inc.mp he
  obtain ⟨l, hl⟩ := mem_inc.mp hf
  have h1 := dir_step hk ho T hj
  have h2 := dir_step hk ho T hl
  have h3 : unit (dir u h k i e * ang k) = unit (dir u h k i f * ang k) :=
    unit_period hk (by simpa using (ZMod.intCast_eq_intCast_iff _ _ (2 * k)).mp hef)
  obtain rfl : j = l := Animal.inj hk A (by rw [h1.2.2, h2.2.2, h3])
  exact hj.eq T.linked hl

theorem card_out (hk : 5 ≤ k) (ho : Odd k) (A : Animal k P σ) (T : Tree u v h k P σ) (i : Fin (m + 1)) :
    (out u v h k i).card = (inc u v i).card := by
  rw [out_eq T, Finset.card_image_of_injOn (dir_inj hk ho A T i)]

/-- A gap uses the edges that separate its two end cells. -/
theorem uses_iff {M : ℕ} {x : ℕ → Fin (m + 1)} {p : ℕ → ℤ} {a b : Fin m → ℕ} {ε : Fin m → ℝ}
    (W : Walk k P σ u v M x p a b ε) {g : ℕ} (hg : g < M) (e : Fin m) : Uses a b e g ↔ Sep u v e (x g) (x (g + 1)) := by
  have h1 := W.cut e g hg.le
  have h2 := W.cut e (g + 1) hg
  have h3 := (W.labels.order e).1
  unfold Uses Sep
  rw [h1, h2]
  by_cases h0 : Far u v e (x 0)
  · simp only [h0, true_iff]; omega
  · simp only [h0, false_iff, not_not]; omega

end

theorem degrees : Target.degrees := by
  intro k m P σ u v h hk ho A T
  refine ⟨fun e => Step.ne (T.step e), fun i => ?_, ?_⟩
  · rw [card_out hk ho A T]; unfold inc; congr
  · rw [Finset.sum_congr rfl fun i _ => card_out hk ho A T i]; exact handshake T.linked

theorem missing : Target.missing := by
  intro k m P σ u v h M x p a b ε hk ho A T W hO g hg
  by_contra! hn
  have hs : ∀ e, Sep u v e (x g) (x (g + 1)) := fun e => (uses_iff W hg e).mp (hn e)
  have H : Linked u v := T.linked
  have deg : ∀ l, (inc u v l).filter (fun e => Sep u v e (x g) (x (g + 1))) = inc u v l := fun l =>
    Finset.filter_true_of_mem fun e _ => hs e
  obtain ⟨o, h1, h2, -, h4⟩ := path_order H (z := x (g + 1))
    (by have := (sep_two H (x (g + 1)) (x g) (x (g + 1))).2 (.inr rfl); rwa [deg] at this)
    (fun l => by have := (sep_two H l (x g) (x (g + 1))).1; rwa [deg] at this)
  refine hO ⟨o, M, x, p, g, fun i => ?_, W.corners, hg, h4 _ hs, h2.symm⟩
  obtain ⟨e, he⟩ := h1 i
  exact Joins.step hk ho T he

theorem one_off : Target.one_off := by
  intro k m P σ u v h M x p a b ε hk ho A T W g hg
  refine ⟨uses_iff W hg, fun e₀ h0 h1 => ?_⟩
  simp only [card_out hk ho A T]
  exact leaf_split T.linked (mt (uses_iff W hg e₀).mpr h0) fun e he => (uses_iff W hg e).mp (h1 e he)

/-- If every edge separates `z` from `z'`, then the sides away from `z` are nested. -/
theorem nested {m : ℕ} {u v : Fin m → Fin (m + 1)} (H : Linked u v) {z z' : Fin (m + 1)} (hz : ∀ e, Sep u v e z' z)
    (e f : Fin m) : (∀ l, Sep u v e l z → Sep u v f l z) ∨ ∀ l, Sep u v f l z → Sep u v e l z := by
  rcases laminar H z e f with h | h | h
  · exact .inl h
  · exact .inr h
  · exact absurd (hz f) (h _ (hz e))

theorem bipartite : Target.bipartite := by
  intro k m P σ u v h M x p a b ε hk ho A T W hd
  have H : Linked u v := T.linked
  have h2 : ∀ l, (inc u v l).card ≤ 2 := fun l => by rw [← card_out hk ho A T]; exact hd l
  obtain ⟨z, hz⟩ := exists_end H
  obtain ⟨o, -, -, hz', -⟩ := path_order H hz h2
  have key : ∀ e, ∀ g < M, Uses a b e g →
      ((∃ f, Uses a b f g ∧ Sep u v f (x (g + 1)) z) ↔ Sep u v e (x (g + 1)) z) := by
    intro e g hg he
    refine ⟨fun ⟨f, hf, hs⟩ => ?_, fun hs => ⟨e, he, hs⟩⟩
    have he := (uses_iff W hg e).mp he
    have hf := (uses_iff W hg f).mp hf
    by_contra hn
    have h3 : Sep u v e (x g) z := by unfold Sep at *; tauto
    have h4 : ¬ Sep u v f (x g) z := by unfold Sep at *; tauto
    rcases nested H hz' e f with h | h
    · exact h4 (h _ h3)
    · exact hn (h _ hs)
  refine ⟨fun g => ∃ f, Uses a b f g ∧ Sep u v f (x (g + 1)) z, fun e hne => ?_⟩
  have ho := W.labels.order e
  beta_reduce
  rw [key e (a e) (by omega) ⟨hne, .inl rfl⟩, key e (b e) ho.2 ⟨hne, .inr rfl⟩]
  have c1 := W.cut e (a e + 1) (by omega)
  have c2 := W.cut e (b e + 1) (by omega)
  have : a e < a e + 1 ∧ a e + 1 ≤ b e := by omega
  have : ¬ (a e < b e + 1 ∧ b e + 1 ≤ b e) := by omega
  unfold Sep; tauto

end OddHulls.A
