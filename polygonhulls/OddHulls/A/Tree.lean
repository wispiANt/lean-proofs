module

public import OddHulls.Interface
public import EvenHulls.CrossingTree
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Combinatorics of a connected graph with `m` edges on `m + 1` vertices: every edge cuts it in two, the cuts are
laminar, and a tree with all degrees at most 2 is a path. No geometry. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.A
open Relation Finset
open scoped Classical

variable {m : ℕ} {u v : Fin m → Fin (m + 1)}

/-- Edge `e` joins `i` and `j`. -/
def Joins (u v : Fin m → Fin (m + 1)) (e : Fin m) (i j : Fin (m + 1)) : Prop := (u e = i ∧ v e = j) ∨ (u e = j ∧ v e = i)

def Linked (u v : Fin m → Fin (m + 1)) : Prop := ∀ i j, ReflTransGen (fun i j => ∃ e, Joins u v e i j) i j

/-- Edges at a vertex. -/
def inc (u v : Fin m → Fin (m + 1)) (l : Fin (m + 1)) : Finset (Fin m) := univ.filter fun e => u e = l ∨ v e = l

/-- `x` and `y` lie on different sides of `e`. -/
def Sep (u v : Fin m → Fin (m + 1)) (e : Fin m) (x y : Fin (m + 1)) : Prop := ¬ (Far u v e x ↔ Far u v e y)

theorem Joins.symm {e : Fin m} {i j : Fin (m + 1)} (h : Joins u v e i j) : Joins u v e j i := Or.symm h

theorem mem_inc {e : Fin m} {l : Fin (m + 1)} : e ∈ inc u v l ↔ ∃ j, Joins u v e l j := by
  simp only [inc, mem_filter, mem_univ, true_and, Joins]
  constructor
  · rintro (h | h)
    · exact ⟨_, .inl ⟨h, rfl⟩⟩
    · exact ⟨_, .inr ⟨rfl, h⟩⟩
  · rintro ⟨j, h | h⟩
    · exact .inl h.1
    · exact .inr h.2

theorem far_v (e : Fin m) : Far u v e (v e) := ReflTransGen.refl

theorem far_congr {e f : Fin m} (h : f ≠ e) {i j : Fin (m + 1)} (hf : Joins u v f i j) :
    Far u v e i ↔ Far u v e j :=
  ⟨fun H => H.tail ⟨f, h, hf⟩, fun H => H.tail ⟨f, h, hf.symm⟩⟩

/-- A connected graph with `m` edges on `m + 1` vertices has no superfluous edge. -/
theorem not_far_u (H : Linked u v) (e : Fin m) : ¬ Far u v e (u e) := by
  intro h
  have all : ∀ i, Far u v e i := by
    intro i
    induction H (v e) i with
    | refl => exact far_v e
    | @tail a b _ hab ih =>
      obtain ⟨f, hf⟩ := hab
      by_cases hfe : f = e
      · subst hfe
        rcases hf with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact far_v f
        · exact h
      · exact (far_congr hfe hf).mp ih
  let E : Set (Sym2 (Fin (m + 1))) := (fun f => s(u f, v f)) '' (↑(univ.erase e) : Set (Fin m))
  let G := SimpleGraph.fromEdgeSet E
  have reach : ∀ i, G.Reachable (v e) i := by
    intro i
    induction all i with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail a b _ hab ih =>
      obtain ⟨f, hfe, hf⟩ := hab
      by_cases hab : a = b
      · exact hab ▸ ih
      · refine ih.trans (SimpleGraph.Adj.reachable ?_)
        rw [SimpleGraph.fromEdgeSet_adj]
        refine ⟨⟨f, by simpa using hfe, ?_⟩, hab⟩
        rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
  have hc : G.Connected := ⟨fun i j => (reach i).symm.trans (reach j)⟩
  have h1 := hc.card_vert_le_card_edgeSet_add_one
  have h2 : Nat.card G.edgeSet ≤ m - 1 := by
    have hE : E.Finite := (Finset.finite_toSet _).image _
    calc Nat.card G.edgeSet ≤ Nat.card E := Nat.card_mono hE (by
          rw [SimpleGraph.edgeSet_fromEdgeSet]; exact Set.sdiff_subset)
      _ ≤ (univ.erase e).card := by
          rw [Nat.card_coe_set_eq]
          exact (Set.ncard_image_le (Finset.finite_toSet _)).trans (by rw [Set.ncard_coe_finset])
      _ = m - 1 := by rw [card_erase_of_mem (mem_univ e), card_univ, Fintype.card_fin]
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  have := e.isLt; omega

theorem Joins.sep (H : Linked u v) {e : Fin m} {i j : Fin (m + 1)} (h : Joins u v e i j) : Sep u v e i j := by
  have h1 := far_v (u := u) (v := v) e
  have h2 := not_far_u H e
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold Sep <;> tauto

theorem Joins.ne (H : Linked u v) {e : Fin m} {i j : Fin (m + 1)} (h : Joins u v e i j) : i ≠ j := by
  rintro rfl; exact h.sep H Iff.rfl

theorem Joins.congr {e f : Fin m} {i j x : Fin (m + 1)} (h : Joins u v e i j) (hne : e ≠ f) :
    Sep u v f i x ↔ Sep u v f j x := by unfold Sep; rw [far_congr hne h]

/-- The other end of an edge. -/
theorem Joins.other {e : Fin m} {a l l' : Fin (m + 1)} (h : Joins u v e a l) (h' : Joins u v e a l') : l = l' := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> subst_vars <;> simp_all

theorem Joins.eq (H : Linked u v) {e f : Fin m} {i j : Fin (m + 1)} (h : Joins u v e i j) (h' : Joins u v f i j) :
    e = f := by
  by_contra hne
  exact h.sep H (far_congr (Ne.symm hne) h')

/-- Both sides of a cut are connected without the edge. -/
theorem side_conn (H : Linked u v) (e : Fin m) {i j : Fin (m + 1)} (h : Far u v e i ↔ Far u v e j) :
    ReflTransGen (fun a b => (∃ f, f ≠ e ∧ Joins u v f a b) ∧ (Far u v e a ↔ Far u v e i) ∧ (Far u v e b ↔ Far u v e i)) i j := by
  let R := fun a b => ∃ f, f ≠ e ∧ Joins u v f a b
  have hR : ∀ a b, R a b → R b a := fun a b ⟨f, h1, h2⟩ => ⟨f, h1, h2.symm⟩
  have sym : ∀ a b, ReflTransGen R a b → ReflTransGen R b a := fun a b hab => by
    induction hab with
    | refl => exact .refl
    | tail _ h ih => exact (ReflTransGen.single (hR _ _ h)).trans ih
  have near : ∀ a, Far u v e a ∨ ReflTransGen R (u e) a := by
    intro a
    induction H (v e) a with
    | refl => exact .inl (far_v e)
    | @tail a b _ hab ih =>
      obtain ⟨f, hf⟩ := hab
      by_cases hfe : f = e
      · subst hfe
        rcases hf with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact .inl (far_v f)
        · exact .inr .refl
      · rcases ih with ih | ih
        · exact .inl ((far_congr hfe hf).mp ih)
        · exact .inr (ih.tail ⟨f, hfe, hf⟩)
  have path : ReflTransGen R i j := by
    by_cases hi : Far u v e i
    · exact (sym _ _ hi).trans (h.mp hi)
    · exact (sym _ _ ((near i).resolve_left hi)).trans ((near j).resolve_left (mt h.mpr hi))
  clear h
  induction path with
  | refl => exact .refl
  | @tail a b hia hab ih =>
    obtain ⟨f, hfe, hf⟩ := hab
    have ha : Far u v e a ↔ Far u v e i := by
      clear ih hf
      induction hia with
      | refl => rfl
      | tail _ h ih => obtain ⟨g, hg, hg'⟩ := h; exact (far_congr hg hg').symm.trans ih
    exact ih.tail ⟨⟨f, hfe, hf⟩, ha, (far_congr hfe hf).symm.trans ha⟩

/-- A side of `f` without the ends of `e` lies on one side of `e`. -/
theorem same_side (H : Linked u v) {e f : Fin m} {i j : Fin (m + 1)} (h : Far u v f i ↔ Far u v f j)
    (h' : Sep u v f i (u e)) (hef : e ≠ f) : Far u v e i ↔ Far u v e j := by
  have := side_conn H f h
  clear h
  induction this with
  | refl => rfl
  | @tail a b _ hab ih =>
    obtain ⟨⟨g, hg, hg'⟩, ha, hb⟩ := hab
    refine ih.trans (far_congr ?_ hg')
    rintro rfl
    rcases hg' with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact h' ha.symm
    · exact h' hb.symm

/-- The sides away from a root `r` are laminar. -/
theorem laminar (H : Linked u v) (r : Fin (m + 1)) (e f : Fin m) :
    EvenHulls.Laminar (fun x => Sep u v e x r) (fun x => Sep u v f x r) := by
  by_cases hef : e = f
  · subst hef; exact .inl fun _ h => h
  by_cases h : Sep u v f (u e) r
  · refine .inl fun x hx => ?_
    by_contra hn
    refine hx (same_side H (not_not.mp hn) (fun h' => h ?_) hef)
    rw [← h']; exact not_not.mp hn
  · by_cases hx : ∃ x, Sep u v f x r ∧ Sep u v e x r
    · obtain ⟨x, h1, h2⟩ := hx
      refine .inr (.inl fun y hy => ?_)
      have hxy : Far u v f x ↔ Far u v f y := by unfold Sep at h1 hy; tauto
      have := same_side H hxy (fun h' => h1 (h'.trans (not_not.mp h))) hef
      unfold Sep at *; tauto
    · exact .inr (.inr fun x h1 h2 => hx ⟨x, h2, h1⟩)

/-- The branches at a vertex are disjoint. -/
theorem branch (H : Linked u v) {e f : Fin m} {l : Fin (m + 1)} (he : e ∈ inc u v l) (hf : f ∈ inc u v l)
    (hef : e ≠ f) (x : Fin (m + 1)) (h1 : Sep u v e x l) (h2 : Sep u v f x l) : False := by
  obtain ⟨a, ha⟩ := mem_inc.mp he
  obtain ⟨b, hb⟩ := mem_inc.mp hf
  rcases laminar H l e f with h | h | h
  · exact h a (ha.symm.sep H) (far_congr hef ha).symm
  · exact h b (hb.symm.sep H) (far_congr hef.symm hb).symm
  · exact h x h1 h2

/-- Among the edges at `l`, some edge separates `l` from any other vertex. -/
theorem sep_inc (H : Linked u v) {l x : Fin (m + 1)} (h : x ≠ l) : ∃ e ∈ inc u v l, Sep u v e x l := by
  refine Or.resolve_left (?_ : x = l ∨ _) h
  clear h
  induction H l x with
  | refl => exact .inl rfl
  | @tail a b _ hab ih =>
    obtain ⟨f, hf⟩ := hab
    rcases ih with rfl | ⟨e, he, hs⟩
    · exact .inr ⟨f, mem_inc.mpr ⟨_, hf⟩, hf.symm.sep H⟩
    · by_cases hfe : f = e
      · subst hfe
        left
        obtain ⟨c, hc⟩ := mem_inc.mp he
        by_contra hb
        have : a = l := by
          rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hc with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> subst_vars <;> simp_all
        subst this; exact hs Iff.rfl
      · exact .inr ⟨e, he, (hf.congr hfe).mp hs⟩

/-- At most two edges at a vertex separate two given vertices, at most one at the vertex itself. -/
theorem sep_two (H : Linked u v) (l s t : Fin (m + 1)) : ((inc u v l).filter fun e => Sep u v e s t).card ≤ 2 ∧
    (l = s ∨ l = t → ((inc u v l).filter fun e => Sep u v e s t).card ≤ 1) := by
  have one : ∀ x, ((inc u v l).filter fun e => Sep u v e x l).card ≤ 1 := fun x =>
    card_le_one.mpr fun e he f hf => by
      by_contra hef
      exact branch H (mem_filter.mp he).1 (mem_filter.mp hf).1 hef x (mem_filter.mp he).2 (mem_filter.mp hf).2
  constructor
  · refine (card_le_card (t := (inc u v l).filter (fun e => Sep u v e s l) ∪ (inc u v l).filter fun e => Sep u v e t l) ?_).trans
      ((card_union_le _ _).trans (Nat.add_le_add (one s) (one t)))
    intro e he
    simp only [mem_filter, mem_union] at he ⊢; unfold Sep at *; tauto
  · rintro (rfl | rfl)
    · refine (card_le_card ?_).trans (one t)
      intro e he; simp only [mem_filter] at he ⊢; unfold Sep at *; tauto
    · exact one s

theorem inc_pos (H : Linked u v) (hm : 0 < m) (l : Fin (m + 1)) : 0 < (inc u v l).card := by
  obtain ⟨x, hx⟩ : ∃ x : Fin (m + 1), x ≠ l := by
    have : Nontrivial (Fin (m + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    exact exists_ne l
  obtain ⟨e, he, -⟩ := sep_inc H hx
  exact card_pos.mpr ⟨e, he⟩

theorem handshake (H : Linked u v) : ∑ l, (inc u v l).card = 2 * m := by
  have : ∀ e, (univ.filter fun l => u e = l ∨ v e = l).card = 2 := fun e => by
    rw [show (univ.filter fun l => u e = l ∨ v e = l) = {u e, v e} by ext; simp [eq_comm]]
    exact card_pair (Joins.ne H (.inl ⟨rfl, rfl⟩))
  simp only [inc, card_filter] at this ⊢
  rw [sum_comm, sum_congr rfl fun e _ => this e]; simp [mul_comm]

/-- If a pair is separated by all edges but `e₀`, then `e₀` hangs a leaf `j` on a path. -/
theorem leaf_split (H : Linked u v) {e₀ : Fin m} {s t : Fin (m + 1)} (h₀ : ¬ Sep u v e₀ s t)
    (h : ∀ e, e ≠ e₀ → Sep u v e s t) : ∃ i j, Joins u v e₀ i j ∧ (inc u v j).card = 1 ∧ (inc u v i).card ≤ 3 ∧
      (∀ l, l ≠ i → (inc u v l).card ≤ 2) ∧ j ≠ s ∧ j ≠ t ∧
      ((inc u v i).card = 3 → s ≠ t ∧ (inc u v s).card = 1 ∧ (inc u v t).card = 1) := by
  obtain ⟨i, j, hij, hj⟩ : ∃ i j, Joins u v e₀ i j ∧ Sep u v e₀ s j := by
    have := Joins.sep H (e := e₀) (.inl ⟨rfl, rfl⟩)
    by_cases h' : Sep u v e₀ s (v e₀)
    · exact ⟨_, _, .inl ⟨rfl, rfl⟩, h'⟩
    · exact ⟨_, _, .inr ⟨rfl, rfl⟩, by unfold Sep at *; tauto⟩
  have hjt : Sep u v e₀ t j := by unfold Sep at *; tauto
  have hm : 0 < m := e₀.pos
  have rest : ∀ l, (inc u v l).erase e₀ ⊆ (inc u v l).filter fun e => Sep u v e s t := fun l e he =>
    mem_filter.mpr ⟨mem_of_mem_erase he, h e (ne_of_mem_erase he)⟩
  have c1 : ∀ l, e₀ ∉ inc u v l → (inc u v l).card = ((inc u v l).erase e₀).card := fun l hl => by
    rw [erase_eq_of_notMem hl]
  have c2 : ∀ l, (inc u v l).card ≤ ((inc u v l).erase e₀).card + 1 := fun l => by
    have := pred_card_le_card_erase (s := inc u v l) (a := e₀); omega
  have only : ∀ l, e₀ ∈ inc u v l → l = i ∨ l = j := fun l hl => by
    simp only [inc, mem_filter, mem_univ, true_and] at hl
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hj1 : (inc u v j).card = 1 := by
    refine le_antisymm (card_le_one.mpr ?_) (inc_pos H hm j)
    have : ∀ e ∈ inc u v j, e = e₀ := fun e he => by
      by_contra hne
      have h1 := h e hne
      have b := branch H he (mem_inc.mpr ⟨i, hij.symm⟩) hne
      by_cases hs : Sep u v e s j
      · exact b s hs hj
      · exact b t (by unfold Sep at *; tauto) hjt
    exact fun a ha b hb => (this a ha).trans (this b hb).symm
  have hjs : j ≠ s := by rintro rfl; exact hj Iff.rfl
  have hjt' : j ≠ t := by rintro rfl; exact hjt Iff.rfl
  refine ⟨i, j, hij, hj1, (c2 i).trans (Nat.succ_le_succ ((card_le_card (rest i)).trans (sep_two H i s t).1)), ?_,
    hjs, hjt', fun h3 => ?_⟩
  · intro l hl
    by_cases h' : e₀ ∈ inc u v l
    · rcases only l h' with rfl | rfl
      · exact absurd rfl hl
      · omega
    · rw [c1 l h']; exact (card_le_card (rest l)).trans (sep_two H l s t).1
  · have ends : ∀ l, l = s ∨ l = t → l ≠ i := by
      rintro l hl rfl
      have := (card_le_card (rest l)).trans ((sep_two H l s t).2 hl)
      have := c2 l; omega
    have hend : ∀ l, l = s ∨ l = t → l ≠ j → (inc u v l).card = 1 := fun l hl hlj => by
      refine le_antisymm ?_ (inc_pos H hm l)
      rw [c1 l fun h' => (only l h').elim (ends l hl) hlj]
      exact (card_le_card (rest l)).trans ((sep_two H l s t).2 hl)
    refine ⟨?_, hend s (.inl rfl) hjs.symm, hend t (.inr rfl) hjt'.symm⟩
    rintro rfl
    have hz : ((inc u v i).erase e₀).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      exact fun e he => h e (ne_of_mem_erase he) Iff.rfl
    have := c2 i; omega

/-! ### Paths -/

/-- Number of edges between two vertices. -/
def depth (u v : Fin m → Fin (m + 1)) (z l : Fin (m + 1)) : ℕ := (univ.filter fun e => Sep u v e l z).card

theorem parent (H : Linked u v) {z l : Fin (m + 1)} (h : l ≠ z) :
    ∃ a e, Joins u v e a l ∧ ¬ Sep u v e a z ∧ depth u v z l = depth u v z a + 1 := by
  obtain ⟨e, he, hs⟩ := sep_inc H h.symm
  obtain ⟨a, ha⟩ := mem_inc.mp he
  have h1 := ha.sep H
  have h2 : ¬ Sep u v e a z := by unfold Sep at *; tauto
  refine ⟨a, e, ha.symm, h2, ?_⟩
  have : (univ.filter fun f => Sep u v f l z) = insert e (univ.filter fun f => Sep u v f a z) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    by_cases hf : f = e
    · subst hf; refine iff_of_true ?_ (.inl rfl); unfold Sep at *; tauto
    · rw [ha.congr (Ne.symm hf)]; simp [hf]
  rw [depth, this, card_insert_of_notMem (by simpa using h2)]; rfl

theorem depth_inj (H : Linked u v) {z : Fin (m + 1)} (hz : (inc u v z).card ≤ 1) (h2 : ∀ l, (inc u v l).card ≤ 2) :
    Function.Injective (depth u v z) := by
  have hz0 : depth u v z z = 0 := by simp [depth, Sep]
  suffices ∀ n l l', depth u v z l = n → depth u v z l' = n → l = l' from fun l l' h => this _ l l' rfl h.symm
  intro n
  induction n with
  | zero =>
    have : ∀ l, depth u v z l = 0 → l = z := fun l hl => by
      by_contra hne
      obtain ⟨a, e, _, _, h⟩ := parent H hne; omega
    exact fun l l' h h' => (this l h).trans (this l' h').symm
  | succ n ih =>
    intro l l' h h'
    obtain ⟨a, e, he, hs, hd⟩ := parent H (show l ≠ z by rintro rfl; omega)
    obtain ⟨a', e', he', hs', hd'⟩ := parent H (show l' ≠ z by rintro rfl; omega)
    obtain rfl := ih a a' (by omega) (by omega)
    by_cases hee : e = e'
    · subst hee; exact he.other he'
    exfalso
    have m1 : e ∈ inc u v a := mem_inc.mpr ⟨_, he⟩
    have m2 : e' ∈ inc u v a := mem_inc.mpr ⟨_, he'⟩
    by_cases haz : a = z
    · subst haz; exact hee (card_le_one.mp hz e m1 e' m2)
    · obtain ⟨f, hf, hfs⟩ := sep_inc H (Ne.symm haz)
      have hfs' : Sep u v f a z := fun h => hfs h.symm
      have : ({f, e, e'} : Finset (Fin m)).card ≤ 2 := (card_le_card (by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)).trans (h2 a)
      rw [card_eq_three.mpr ⟨f, e, e', fun h => hs (h ▸ hfs'), fun h => hs' (h ▸ hfs'), hee, rfl⟩] at this
      omega

/-- A tree with all degrees at most 2, in order from an end `z`. -/
theorem path_order (H : Linked u v) {z : Fin (m + 1)} (hz : (inc u v z).card ≤ 1) (h2 : ∀ l, (inc u v l).card ≤ 2) :
    ∃ o : Equiv.Perm (Fin (m + 1)), (∀ i : Fin m, ∃ e, Joins u v e (o i.castSucc) (o i.succ)) ∧ o 0 = z ∧
      (∀ e, Sep u v e (o (Fin.last m)) z) ∧ ∀ l, (∀ e, Sep u v e l z) → l = o (Fin.last m) := by
  have inj := depth_inj H hz h2
  have le : ∀ l, depth u v z l < m + 1 := fun l =>
    Nat.lt_succ_of_le ((card_le_univ _).trans (by rw [Fintype.card_fin]))
  let d : Fin (m + 1) → Fin (m + 1) := fun l => ⟨depth u v z l, le l⟩
  have hd : Function.Bijective d := Finite.injective_iff_bijective.mp fun a b h => inj (congrArg Fin.val h)
  let D := Equiv.ofBijective d hd
  have key : ∀ x, depth u v z (D.symm x) = x.val := fun x => congrArg Fin.val (D.apply_symm_apply x)
  have hz0 : depth u v z z = 0 := by simp [depth, Sep]
  refine ⟨D.symm, fun i => ?_, inj (by rw [key, hz0]; rfl), fun e => ?_, fun l hl => inj ?_⟩
  · obtain ⟨a, e, he, _, hd'⟩ := parent H (z := z) (l := D.symm i.succ) (fun h => by
      have := key i.succ; rw [h, hz0] at this; simp at this)
    refine ⟨e, ?_⟩
    rw [key] at hd'
    rwa [show D.symm i.castSucc = a from inj (by rw [key]; simp at hd' ⊢; omega)]
  · have : (univ.filter fun e => Sep u v e (D.symm (Fin.last m)) z) = univ :=
      (card_eq_iff_eq_univ _).mp (by rw [Fintype.card_fin]; exact key _)
    have h : e ∈ univ.filter fun e => Sep u v e (D.symm (Fin.last m)) z := by rw [this]; exact mem_univ e
    exact (mem_filter.mp h).2
  · rw [key, depth, filter_true_of_mem fun e _ => hl e]; simp

theorem exists_end (H : Linked u v) : ∃ z, (inc u v z).card ≤ 1 := by
  by_contra! h
  have := sum_le_sum fun l (_ : l ∈ (univ : Finset (Fin (m + 1)))) => Nat.succ_le_of_lt (h l)
  rw [handshake H] at this; simp at this; omega

end OddHulls.A
