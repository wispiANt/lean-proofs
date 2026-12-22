module

public import MulticolorTuran.Defs
import MulticolorTuran.Bollobas
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# A six-vertex counterexample to Conjecture 1.8

* `exists_trimmed`: deleting `O(n ^ 2)` triples makes every covered pair lie in four triples.
* `card_le_of_free`: `ex³(n, F₀) ≤ n ^ 3 / 27 + 3 * C(n, 2)`.
* `card_le_of_deleteOne_free`: `ex³(n, F₀(1)) ≤ 3 * C(n, 2)`.
* `rainbow_free`: the collection made of a 3-partite system, with one member enlarged by all
  triples inside a class, has no rainbow copy of `F₀`.
-/

open Finset

namespace MulticolorTuran

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Trimming -/

/-- The pairs covered by a set system. -/
def covered (E : Finset (Finset V)) : Finset (Finset V) :=
  (powersetCard 2 univ).filter fun p => ∃ e ∈ E, p ⊆ e

/-- Every covered pair lies in more than three triples. -/
def Rich (E : Finset (Finset V)) : Prop :=
  ∀ p : Finset V, p.card = 2 → (∃ e ∈ E, p ⊆ e) → 3 < (E.filter (p ⊆ ·)).card

lemma exists_trimmed_aux : ∀ (N : ℕ) (E : Finset (Finset V)), (covered E).card = N →
    ∃ E' ⊆ E, Rich E' ∧ E.card ≤ E'.card + 3 * N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro E hN
  by_cases hR : Rich E
  · exact ⟨E, Subset.rfl, hR, by omega⟩
  unfold Rich at hR
  push Not at hR
  obtain ⟨p, hp, ⟨e, he, hpe⟩, hle⟩ := hR
  set D := E.filter fun e => ¬ p ⊆ e with hD
  have hsub : covered D ⊂ covered E := by
    refine ⟨fun q hq => ?_, fun h => ?_⟩
    · simp only [covered, mem_filter] at hq ⊢
      obtain ⟨h1, f, hf, hqf⟩ := hq
      exact ⟨h1, f, (mem_filter.1 hf).1, hqf⟩
    · have hpE : p ∈ covered E :=
        mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hp⟩, e, he, hpe⟩
      obtain ⟨-, f, hf, hpf⟩ := mem_filter.1 (h hpE)
      exact (mem_filter.1 hf).2 hpf
  have hlt := card_lt_card hsub
  rw [hN] at hlt
  obtain ⟨E', h1, h2, h3⟩ := ih _ hlt D rfl
  refine ⟨E', h1.trans (filter_subset _ _), h2, ?_⟩
  have := card_filter_add_card_filter_not (s := E) (fun e => p ⊆ e)
  rw [← hD] at this
  omega

lemma exists_trimmed (E : Finset (Finset V)) :
    ∃ E' ⊆ E, Rich E' ∧ E.card ≤ E'.card + 3 * (Fintype.card V).choose 2 := by
  obtain ⟨E', h1, h2, h3⟩ := exists_trimmed_aux _ E rfl
  refine ⟨E', h1, h2, h3.trans ?_⟩
  have : (covered E).card ≤ (Fintype.card V).choose 2 := by
    refine (card_filter_le _ _).trans ?_
    rw [card_powersetCard, card_univ]
  omega

omit [Fintype V] in
/-- The third point of a triple through two given points. -/
lemma third {e : Finset V} (he : e.card = 3) {a b : V} (hab : a ≠ b) (ha : a ∈ e) (hb : b ∈ e) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ e = {a, b, c} := by
  have hb' : b ∈ e.erase a := mem_erase.2 ⟨hab.symm, hb⟩
  obtain ⟨c, hc⟩ := card_eq_one.1
    (show ((e.erase a).erase b).card = 1 by rw [card_erase_of_mem hb', card_erase_of_mem ha, he])
  have hcm : c ∈ (e.erase a).erase b := hc ▸ mem_singleton_self c
  exact ⟨c, ne_of_mem_erase (mem_of_mem_erase hcm), ne_of_mem_erase hcm, by
    rw [← hc, insert_erase hb', insert_erase ha]⟩

omit [Fintype V] in
/-- In a rich system a covered pair extends to a triple whose new point avoids three given points. -/
lemma Rich.extend {E : Finset (Finset V)} (hR : Rich E) (hE : ∀ e ∈ E, e.card = 3) {a b : V}
    (hab : a ≠ b) {e : Finset V} (he : e ∈ E) (ha : a ∈ e) (hb : b ∈ e) (x y z : V) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ c ≠ x ∧ c ≠ y ∧ c ≠ z ∧ ({a, b, c} : Finset V) ∈ E := by
  by_contra hcon
  push Not at hcon
  have h3 := hR {a, b} (card_pair hab) ⟨e, he, by simp [insert_subset_iff, ha, hb]⟩
  have hsub : E.filter (({a, b} : Finset V) ⊆ ·) ⊆
      ({x, y, z} : Finset V).image fun c => {a, b, c} := by
    intro f hf
    obtain ⟨hfE, hf⟩ := mem_filter.1 hf
    simp only [insert_subset_iff, singleton_subset_iff] at hf
    obtain ⟨c, hca, hcb, rfl⟩ := third (hE f hfE) hab hf.1 hf.2
    refine mem_image.2 ⟨c, ?_, rfl⟩
    by_contra hc
    simp only [mem_insert, mem_singleton, not_or] at hc
    exact hcon c hca hcb hc.1 hc.2.1 hc.2.2 hfE
  have := (card_le_card hsub).trans (card_image_le.trans card_le_three)
  omega

/-! ### Copies of `F₀` -/

omit [Fintype V] [DecidableEq V] in
/-- The vertex map listing six distinct points. -/
lemma exists_emb {a b c d e f : V} (h : [a, b, c, d, e, f].Nodup) :
    ∃ φ : Fin 6 ↪ V, φ 0 = a ∧ φ 1 = b ∧ φ 2 = c ∧ φ 3 = d ∧ φ 4 = e ∧ φ 5 = f :=
  ⟨⟨fun i => [a, b, c, d, e, f].get i, List.nodup_iff_injective_get.1 h⟩,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [Fintype V] in
/-- An `F₀`-free rich system is cancellative. -/
lemma Rich.cancellative {E : Finset (Finset V)} (hR : Rich E) (hE : ∀ e ∈ E, e.card = 3)
    (hfree : ∀ a b c d e f : V, [a, b, c, d, e, f].Nodup → ({a, b, c} : Finset V) ∈ E →
      ({a, b, d} : Finset V) ∈ E → ({c, d, e} : Finset V) ∈ E → ({c, e, f} : Finset V) ∈ E →
      False) : Bollobas.Cancellative E := by
  intro a b c d hcd hab h1 h2 e he hce hde
  have c1 := hE _ h1
  have c2 := hE _ h2
  have hac : a ≠ c := by rintro rfl; have := card_le_two (a := a) (b := b); simp_all [pair_comm]
  have hbc : b ≠ c := by rintro rfl; simp [hab] at c1
  have had : a ≠ d := by rintro rfl; have := card_le_two (a := a) (b := b); simp_all [pair_comm]
  have hbd : b ≠ d := by rintro rfl; simp [hab] at c2
  obtain ⟨x, hxc, hxd, hxa, hxb, -, hx⟩ := hR.extend hE hcd he hce hde a b b
  obtain ⟨y, hyc, hyx, hya, hyb, hyd, hy⟩ :=
    hR.extend hE hxc.symm hx (by simp) (by simp) a b d
  refine hfree a b c d x y ?_ h1 h2 hx hy
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨hab, hac, had, hxa.symm, hya.symm⟩, ⟨hbc, hbd, hxb.symm, hyb.symm⟩,
    ⟨hcd, hxc.symm, hyc.symm⟩, ⟨hxd.symm, hyd.symm⟩, hyx.symm⟩

omit [Fintype V] in
lemma contains_F₀ {H : RGraph 3 V} {a b c d e f : V} (h : [a, b, c, d, e, f].Nodup)
    (h1 : ({a, b, c} : Finset V) ∈ H.edges) (h2 : ({a, b, d} : Finset V) ∈ H.edges)
    (h3 : ({c, d, e} : Finset V) ∈ H.edges) (h4 : ({c, e, f} : Finset V) ∈ H.edges) :
    Contains H F₀ := by
  obtain ⟨φ, h0, h1', h2', h3', h4', h5'⟩ := exists_emb h
  refine ⟨φ, fun g hg => ?_⟩
  simp only [F₀, mem_insert, mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp [map_insert, map_singleton, *]

/-- **Upper bound.** An `F₀`-free triple system has at most `n ^ 3 / 27 + 3 * C(n, 2)` triples. -/
lemma card_le_of_free (H : RGraph 3 V) (hH : ¬ Contains H F₀) :
    27 * H.edges.card ≤ Fintype.card V ^ 3 + 81 * (Fintype.card V).choose 2 := by
  obtain ⟨E', hsub, hR, hcard⟩ := exists_trimmed H.edges
  have hE : ∀ e ∈ E', e.card = 3 := fun e he => H.card_eq e (hsub he)
  have := Bollobas.card_le hE (hR.cancellative hE fun a b c d e f h h1 h2 h3 h4 =>
    hH (contains_F₀ h (hsub h1) (hsub h2) (hsub h3) (hsub h4)))
  omega

/-- A triple system without `F₀` minus an edge has at most `3 * C(n, 2)` triples. -/
lemma card_le_of_deleteOne_free (H : RGraph 3 V) (hH : ∀ F ∈ deleteOne F₀, ¬ Contains H F) :
    H.edges.card ≤ 3 * (Fintype.card V).choose 2 := by
  obtain ⟨E', hsub, hR, hcard⟩ := exists_trimmed H.edges
  have hE : ∀ e ∈ E', e.card = 3 := fun e he => H.card_eq e (hsub he)
  rcases E'.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
  · simpa using hcard
  exfalso
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 (hE g hg)
  obtain ⟨d, hda, hdb, hdc, -, -, hd⟩ := hR.extend hE hab hg (by simp) (by simp) c c c
  obtain ⟨x, hxa, hxc, hxb, hxd, -, hx⟩ := hR.extend hE hac hg (by simp) (by simp) b d d
  obtain ⟨y, hyc, hyx, hya, hyb, hyd, hy⟩ :=
    hR.extend hE hxc.symm hx (by simp) (by simp) a b d
  have hnd : [a, b, c, d, x, y].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hab, hac, hda.symm, hxa.symm, hya.symm⟩, ⟨hbc, hdb.symm, hxb.symm, hyb.symm⟩,
      ⟨hdc.symm, hxc.symm, hyc.symm⟩, ⟨hxd.symm, hyd.symm⟩, hyx.symm⟩
  obtain ⟨φ, h0, h1, h2, h3, h4, h5⟩ := exists_emb hnd
  refine hH ⟨F₀.edges.erase {2, 3, 4}, fun e he => F₀.card_eq e (mem_of_mem_erase he)⟩
    ⟨{2, 3, 4}, by decide, rfl⟩ ⟨φ, fun g' hg₀ => ?_⟩
  have e1 := hsub hg
  have e2 := hsub hd
  have e3 := hsub hy
  have hg' : g' ∈ ({{0, 1, 2}, {0, 1, 3}, {2, 4, 5}} : Finset (Finset (Fin 6))) := by
    revert g'; decide
  simp only [mem_insert, mem_singleton] at hg'
  rcases hg' with rfl | rfl | rfl <;> simp [map_insert, map_singleton, *]

/-! ### The construction -/

/-- The triples with one point in each class of `χ`. -/
def transversal (χ : V → Fin 3) : RGraph 3 V where
  edges := (powersetCard 3 univ).filter fun e => e.image χ = univ
  card_eq _ he := (mem_powersetCard.1 (mem_filter.1 he).1).2

/-- The transversal triples and all triples inside one class of `χ`. -/
def enlarged (χ : V → Fin 3) : RGraph 3 V where
  edges := (powersetCard 3 univ).filter fun e => e.image χ = univ ∨ ∃ i, e.image χ = {i}
  card_eq _ he := (mem_powersetCard.1 (mem_filter.1 he).1).2

/-- The finite check behind the construction. -/
lemma coloring_check : ∀ (ψ : Fin 6 → Fin 3) (g : Finset (Fin 6)), g ∈ F₀.edges →
    (∀ e ∈ F₀.edges, e ≠ g → e.image ψ = univ) →
    ¬ (g.image ψ = univ ∨ ∃ i, g.image ψ = {i}) := by
  have key : ∀ (ψ : Fin 6 → Fin 3), ∀ g ∈ F₀.edges,
    (∀ e ∈ F₀.edges, e ≠ g → e.image ψ = univ) →
    ¬ (g.image ψ = univ ∨ ∃ i, g.image ψ = {i}) := by decide +kernel
  exact fun ψ g hg => key ψ g hg

/-- One enlarged member and otherwise 3-partite members give no rainbow copy of `F₀`. -/
lemma rainbow_free {k : ℕ} (χ : V → Fin 3) (i₀ : Fin k) :
    ¬ ContainsRainbow (fun i => if i = i₀ then enlarged χ else transversal χ) F₀ := by
  rintro ⟨φ, c, hc, h⟩
  have him : ∀ e : Finset (Fin 6), (e.map φ).image χ = e.image (χ ∘ φ) := by
    intro e; rw [map_eq_image, image_image]
  have hT : ∀ e : {e // e ∈ F₀.edges}, c e ≠ i₀ → e.1.image (χ ∘ φ) = univ := by
    intro e he
    have := h e
    simp only [ite_eq_right he] at this
    rw [← him]; exact (mem_filter.1 this).2
  have hE : ∀ e : {e // e ∈ F₀.edges},
      e.1.image (χ ∘ φ) = univ ∨ ∃ i, e.1.image (χ ∘ φ) = {i} := by
    intro e
    by_cases he : c e = i₀
    · have := h e
      simp only [ite_eq_left he] at this
      rw [← him]; exact (mem_filter.1 this).2
    · exact Or.inl (hT e he)
  by_cases hex : ∃ g, c g = i₀
  · obtain ⟨g, hg⟩ := hex
    refine coloring_check (χ ∘ φ) g.1 g.2 (fun e he hne => hT ⟨e, he⟩ fun h' => hne ?_) (hE g)
    exact congrArg Subtype.val (hc (h'.trans hg.symm))
  · push Not at hex
    exact coloring_check (χ ∘ φ) {0, 1, 2} (by decide) (fun e he _ => hT ⟨e, he⟩ (hex _))
      (hE ⟨{0, 1, 2}, by decide⟩)

/-- A 3-partite system contains no copy of `F₀`. -/
lemma transversal_free (χ : V → Fin 3) : ¬ Contains (transversal χ) F₀ := by
  rintro ⟨φ, h⟩
  have hT : ∀ e ∈ F₀.edges, e.image (χ ∘ φ) = univ := by
    intro e he
    have := (mem_filter.1 (h e he)).2
    rwa [map_eq_image, image_image] at this
  exact coloring_check (χ ∘ φ) {0, 1, 2} (by decide) (fun e he _ => hT e he)
    (Or.inl (hT _ (by decide)))

/-! ### Counting the construction -/

/-- The residue classes modulo three. -/
def residue (n : ℕ) (v : Fin n) : Fin 3 := ⟨v.1 % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The point `3 * a + i`. -/
def pt {n : ℕ} (i : Fin 3) (a : Fin (n / 3)) : Fin n := ⟨3 * a.1 + i.1, by omega⟩

lemma residue_pt {n : ℕ} (i : Fin 3) (a : Fin (n / 3)) : residue n (pt i a) = i := by
  ext; simp [residue, pt]

lemma pt_inj {n : ℕ} {i j : Fin 3} {a b : Fin (n / 3)} (h : pt (n := n) i a = pt j b) :
    i = j ∧ a = b := by
  have h1 := congrArg (residue n) h
  rw [residue_pt, residue_pt] at h1
  subst h1
  refine ⟨rfl, ?_⟩
  have := congrArg Fin.val h
  simp only [pt] at this
  ext; omega

lemma card_transversal_ge (n : ℕ) : (n / 3) ^ 3 ≤ (transversal (residue n)).edges.card := by
  have : (univ : Finset (Fin 3 → Fin (n / 3))).card = (n / 3) ^ 3 := by simp
  rw [← this]
  refine card_le_card_of_injOn (fun a => univ.image fun i => pt i (a i)) ?_ ?_
  · intro a _
    refine mem_coe.2 (mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, ?_⟩)
    · rw [card_image_of_injective _ fun i j h => (pt_inj h).1]; simp
    · rw [image_image]
      rw [show (residue n ∘ fun i => pt i (a i)) = id from funext fun i => residue_pt i (a i)]
      exact image_id
  · intro a _ b _ h
    funext i
    have hm : pt i (a i) ∈ univ.image fun i => pt (n := n) i (b i) := by
      have h' : (univ.image fun i => pt (n := n) i (a i)) = univ.image fun i => pt i (b i) := h
      rw [← h']
      exact mem_image_of_mem _ (mem_univ i)
    obtain ⟨j, -, hj⟩ := mem_image.1 hm
    obtain ⟨rfl, h2⟩ := pt_inj hj
    exact h2.symm

lemma card_enlarged_ge (n : ℕ) : (transversal (residue n)).edges.card + 3 * (n / 3).choose 3 ≤
    (enlarged (residue n)).edges.card := by
  set I : Finset (Finset (Fin n)) :=
    ((univ : Finset (Fin 3)) ×ˢ powersetCard 3 (univ : Finset (Fin (n / 3)))).image
      fun p => p.2.image (pt p.1) with hI
  have himg : ∀ (i : Fin 3) (s : Finset (Fin (n / 3))), s.card = 3 →
      (s.image (pt (n := n) i)).image (residue n) = {i} := by
    intro i s hs
    rw [image_image]
    have hne : s.Nonempty := card_pos.1 (by omega)
    rw [show residue n ∘ pt i = fun _ => i from funext fun a => residue_pt i a]
    exact image_const hne i
  have hcardI : I.card = 3 * (n / 3).choose 3 := by
    rw [hI, card_image_of_injOn, card_product]
    · simp
    · rintro ⟨i, s⟩ hs ⟨j, t⟩ ht h
      simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hs ht h
      have h1 := himg i s hs.2.2
      rw [h, himg j t ht.2.2, singleton_inj] at h1
      subst h1
      rw [image_injective (fun a b h => (pt_inj h).2) h]
  have hdisj : Disjoint (transversal (residue n)).edges I := by
    rw [disjoint_left]
    intro e he heI
    obtain ⟨⟨i, s⟩, hs, rfl⟩ := mem_image.1 heI
    have h1 := (mem_filter.1 he).2
    rw [himg i s (mem_powersetCard.1 (mem_product.1 hs).2).2] at h1
    have := congrArg card h1
    simp at this
  rw [← hcardI, ← card_union_of_disjoint hdisj]
  refine card_le_card (union_subset (fun e he => ?_) fun e he => ?_)
  · obtain ⟨h1, h2⟩ := mem_filter.1 he
    exact mem_filter.2 ⟨h1, Or.inl h2⟩
  · obtain ⟨⟨i, s⟩, hs, rfl⟩ := mem_image.1 he
    have hs3 := (mem_powersetCard.1 (mem_product.1 hs).2).2
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, Or.inr ⟨i, himg i s hs3⟩⟩
    rw [card_image_of_injective _ fun a b h => (pt_inj h).2, hs3]

/-! ### The extremal numbers -/

lemma RGraph.card_edges_le {r n : ℕ} (H : RGraph r (Fin n)) : H.edges.card ≤ n.choose r := by
  have : H.edges ⊆ powersetCard r univ :=
    fun e he => mem_powersetCard.2 ⟨subset_univ _, H.card_eq e he⟩
  simpa using card_le_card this

lemma le_ex {r n : ℕ} {W : Type*} {𝓕 : Set (RGraph r W)} (H : RGraph r (Fin n))
    (h : ∀ F ∈ 𝓕, ¬ Contains H F) : H.edges.card ≤ ex n 𝓕 :=
  le_csSup ⟨n.choose r, by rintro _ ⟨H, -, rfl⟩; exact H.card_edges_le⟩ ⟨H, h, rfl⟩

lemma le_exk {r k n : ℕ} {W : Type*} {𝓕 : Set (RGraph r W)} (G : Fin k → RGraph r (Fin n))
    (h : ∀ F ∈ 𝓕, ¬ ContainsRainbow G F) : ∑ i, (G i).edges.card ≤ exk k n 𝓕 := by
  refine le_csSup ⟨k * n.choose r, ?_⟩ ⟨G, h, rfl⟩
  rintro _ ⟨G, -, rfl⟩
  calc ∑ i, (G i).edges.card ≤ ∑ _i : Fin k, n.choose r := sum_le_sum fun i _ => (G i).card_edges_le
    _ = k * n.choose r := by simp

/-- `ex` is at most any bound that holds for every admissible hypergraph. -/
lemma ex_le {r n : ℕ} {W : Type*} {𝓕 : Set (RGraph r W)} {B : ℕ}
    (h : ∀ H : RGraph r (Fin n), (∀ F ∈ 𝓕, ¬ Contains H F) → H.edges.card ≤ B) :
    ex n 𝓕 ≤ B := by
  unfold ex
  rcases Set.eq_empty_or_nonempty
    {N | ∃ H : RGraph r (Fin n), (∀ F ∈ 𝓕, ¬ Contains H F) ∧ H.edges.card = N} with h0 | h0
  · rw [h0]; simp
  · exact csSup_le h0 (by rintro _ ⟨H, hH, rfl⟩; exact h H hH)

lemma choose_two_le (n : ℕ) : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  rw [Nat.cast_choose_two]
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

/-- `ex³(n, F₀) ≤ n ^ 3 / 27 + 3 n ^ 2 / 2`. -/
theorem ex_F₀_le (n : ℕ) : (ex n {F₀} : ℝ) ≤ (n : ℝ) ^ 3 / 27 + 3 / 2 * (n : ℝ) ^ 2 := by
  have h : ex n {F₀} ≤ (n ^ 3 + 81 * n.choose 2) / 27 := ex_le fun H hH => by
    have := card_le_of_free H (hH F₀ rfl)
    rw [Fintype.card_fin] at this
    omega
  have h2 : 27 * ex n {F₀} ≤ n ^ 3 + 81 * n.choose 2 := by omega
  have h3 : (27 : ℝ) * ex n {F₀} ≤ (n : ℝ) ^ 3 + 81 * n.choose 2 := by exact_mod_cast h2
  linarith [choose_two_le n]

/-- `ex³(n, F₀(1)) ≤ 3 n ^ 2 / 2`. -/
theorem ex_deleteOne_F₀_le (n : ℕ) : (ex n (deleteOne F₀) : ℝ) ≤ 3 / 2 * (n : ℝ) ^ 2 := by
  have h : ex n (deleteOne F₀) ≤ 3 * n.choose 2 := ex_le fun H hH => by
    simpa using card_le_of_deleteOne_free H hH
  have h3 : (ex n (deleteOne F₀) : ℝ) ≤ 3 * n.choose 2 := by exact_mod_cast h
  linarith [choose_two_le n]

lemma div_three_bounds (n : ℕ) : ((n : ℝ) - 2) / 3 ≤ ((n / 3 : ℕ) : ℝ) ∧
    ((n / 3 : ℕ) : ℝ) ≤ (n : ℝ) / 3 := by
  have h1 : n ≤ 3 * (n / 3) + 2 := by omega
  have h2 : 3 * (n / 3) ≤ n := by omega
  have h1' : (n : ℝ) ≤ 3 * ((n / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast h1
  have h2' : 3 * ((n / 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast h2
  constructor <;> linarith

lemma cube_div_three_ge (n : ℕ) :
    (n : ℝ) ^ 3 / 27 - 2 / 9 * (n : ℝ) ^ 2 ≤ ((n / 3 : ℕ) : ℝ) ^ 3 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> norm_num
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast h
  have h1 := pow_le_pow_left₀ (by linarith) (div_three_bounds n).1 3
  nlinarith

/-- `ex³(n, F₀) ≥ n ^ 3 / 27 - 2 n ^ 2 / 9`. -/
theorem ex_F₀_ge (n : ℕ) : (n : ℝ) ^ 3 / 27 - 2 / 9 * (n : ℝ) ^ 2 ≤ ex n {F₀} := by
  have h := (card_transversal_ge n).trans
    (le_ex (𝓕 := {F₀}) _ (by rintro F rfl; exact transversal_free _))
  have h' : ((n / 3 : ℕ) : ℝ) ^ 3 ≤ ex n {F₀} := by exact_mod_cast h
  exact (cube_div_three_ge n).trans h'

/-- The number of triples in the collection. -/
lemma exk_F₀_ge_nat {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    k * (n / 3) ^ 3 + 3 * (n / 3).choose 3 ≤ exk k n {F₀} := by
  let i₀ : Fin k := ⟨0, hk⟩
  refine le_trans ?_ (le_exk (𝓕 := {F₀})
    (fun i => if i = i₀ then enlarged (residue n) else transversal (residue n))
    (by rintro F rfl; exact rainbow_free _ i₀))
  rw [← add_sum_erase univ _ (mem_univ i₀)]
  have h1 : ∑ i ∈ univ.erase i₀,
      (if i = i₀ then enlarged (residue n) else transversal (residue n)).edges.card =
      (k - 1) * (transversal (residue n)).edges.card := by
    rw [sum_congr rfl fun i hi => by rw [ite_eq_right (ne_of_mem_erase hi)]]
    simp
  rw [h1, ite_eq_left rfl]
  have h2 := card_transversal_ge n
  have h3 := card_enlarged_ge n
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h4 := Nat.mul_le_mul_left j h2
  simp only [Nat.add_sub_cancel]
  linarith

/-- An explicit bound for all `k ≥ 1` and all `n`. -/
theorem exk_F₀_ge {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (k : ℝ) * ex n {F₀} + (n : ℝ) ^ 3 / 54 - 2 * k * (n : ℝ) ^ 2 ≤ exk k n {F₀} := by
  have h : ((k * (n / 3) ^ 3 + 3 * (n / 3).choose 3 : ℕ) : ℝ) ≤ exk k n {F₀} := by
    exact_mod_cast exk_F₀_ge_nat hk n
  refine le_trans ?_ h
  push_cast
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc := cube_div_three_ge n
  obtain ⟨-, hm⟩ := div_three_bounds n
  set m : ℕ := n / 3
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have hch : ((m : ℝ) ^ 3 - 3 * (m : ℝ) ^ 2) / 6 ≤ m.choose 3 := by
    rcases Nat.lt_or_ge m 3 with h | h
    · interval_cases m <;> norm_num [Nat.choose]
    · rw [Nat.cast_choose_eq_descPochhammer_div]
      simp [descPochhammer, Nat.factorial]
      nlinarith
  have hsq : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 / 9 := by nlinarith
  have hu := mul_le_mul_of_nonneg_left (ex_F₀_le n) (by linarith : (0 : ℝ) ≤ k)
  have hc' := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ k)
  have hkn : (n : ℝ) ^ 2 ≤ k * (n : ℝ) ^ 2 := le_mul_of_one_le_left (by positivity) hk'
  nlinarith

/-! ### The results -/

/-- **Strong form.** For every `k ≥ 1` the multicolor Turán number of `F₀` exceeds
`k ex³(n, F₀)` by at least `n ^ 3 / 108` once `n ≥ 216 k`. -/
public theorem exk_F₀_gap (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (hn : 216 * k ≤ n) :
    (k : ℝ) * ex n {F₀} + 1 / 108 * (n : ℝ) ^ 3 ≤ exk k n {F₀} := by
  have h := exk_F₀_ge hk n
  have hn' : (216 : ℝ) * k ≤ n := by exact_mod_cast hn
  nlinarith [mul_nonneg (sub_nonneg.2 hn') (sq_nonneg (n : ℝ))]

/-- Statement (ii) of Conjecture 1.8 holds for `F₀`. -/
public theorem statementII_F₀ : StatementII F₀ := by
  refine ⟨1 / 54, by norm_num, 93, fun n hn => ?_⟩
  have hn' : (93 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := ex_F₀_ge n
  have h2 := ex_deleteOne_F₀_le n
  nlinarith [mul_nonneg (sub_nonneg.2 hn') (sq_nonneg (n : ℝ))]

/-- Statement (i) of Conjecture 1.8 fails for `F₀`. -/
public theorem not_statementI_F₀ : ¬ StatementI F₀ := by
  rintro ⟨k₀, h⟩
  obtain ⟨n₀, hn₀⟩ := h (k₀ + 1) (by omega)
  have h1 := hn₀ (n₀ + 216 * (k₀ + 1)) (by omega)
  have h2 := exk_F₀_gap (k₀ + 1) (by omega) (n₀ + 216 * (k₀ + 1)) (by omega)
  rw [h1] at h2
  have h3 : (0 : ℝ) < ((n₀ + 216 * (k₀ + 1) : ℕ) : ℝ) ^ 3 := by positivity
  push_cast at h2 h3
  linarith

/-- Conjecture 1.8 fails for `r = 3`. -/
public theorem not_conjecture18For_three : ¬ Conjecture18For 3 := fun h =>
  not_statementI_F₀ ((h 6 F₀ (by decide)).2 statementII_F₀)

/-- **Conjecture 1.8 is false.** -/
public theorem not_conjecture18 : ¬ Conjecture18 := fun h =>
  not_conjecture18For_three (h 3 (by norm_num))

end MulticolorTuran
