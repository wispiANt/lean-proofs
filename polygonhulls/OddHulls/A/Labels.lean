module

public import OddHulls.A.Corners
public import OddHulls.A.Tree
public import EvenHulls.Cuts

/-! Labels of tree edges. Each hull corner is tied to the centre of its cell by a spoke. Tree and spokes are a plane
graph, so `EvenHulls.planar_cut_nonalternating` applies. Intervals and crossings as in `EvenHulls.gap_decomposition`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.A
open Real MeasureTheory Set Relation
open Chains (ang rad ang_facts)
open EvenHulls (det dot gapAtom Nonalternating)
open scoped Classical

section
variable {k n : ℕ} {P : Fin n → Point} {σ : Fin n → ℤ}

theorem center_interior (hk : 5 ≤ k) (p : Point) (z : ℤ) : p ∈ interior (tile k p z) :=
  disc_interior hk z (by simp [dot])

/-- The interior of a cell misses the other closed cells. -/
theorem Animal.miss (hk : 5 ≤ k) (A : Animal k P σ) {i j : Fin n} (h : i ≠ j) :
    Disjoint (interior (tile k (P i) (σ i))) (tile k (P j) (σ j)) := by
  have h1 := (A.disjoint i j h).closure_right isOpen_interior
  rw [(tile_convex (P j) (σ j)).closure_interior_eq_closure_of_nonempty_interior ⟨_, center_interior hk _ _⟩] at h1
  exact h1.mono_right subset_closure

theorem Corners.mem_tile {M : ℕ} {x : ℕ → Fin n} {p : ℕ → ℤ} (C : Corners k P σ M x p) {g : ℕ} (hg : g ≤ M) :
    corner k P x p g ∈ tile k (P (x g)) (σ (x g)) := vert_mem _ (C.index g hg)

/-- A spoke stays off all other cells. -/
theorem spoke_miss (hk : 5 ≤ k) (A : Animal k P σ) {M : ℕ} {x : ℕ → Fin n} {p : ℕ → ℤ} (C : Corners k P σ M x p)
    {g : ℕ} (hg : g < M) {c : Fin n} (hc : c ≠ x g) :
    Disjoint (segment ℝ (P (x g)) (corner k P x p g)) (tile k (P c) (σ c)) := by
  rw [disjoint_left]
  intro z hz hz'
  by_cases he : z = corner k P x p g
  · subst he; exact hc (C.owner g hg c hz')
  · refine disjoint_left.mp (Animal.miss hk A hc.symm) ?_ hz'
    by_cases h0 : z = P (x g)
    · subst h0; exact center_interior hk _ _
    exact (tile_convex _ _).openSegment_interior_closure_subset_interior (center_interior hk (P (x g)) (σ (x g)))
      (subset_closure (Corners.mem_tile C hg.le)) (mem_openSegment_of_ne_left_right (Ne.symm h0) (Ne.symm he) hz)

/-- The segment between two neighbours stays in the two cells. -/
theorem edge_cover (hk : 5 ≤ k) {i j : Fin n} {h : ℤ} (S : Step k P σ i h j) :
    segment ℝ (P i) (P j) ⊆ tile k (P i) (σ i) ∪ tile k (P j) (σ j) := by
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  have hd := Step.dist S
  have e1 : dot (a • P i + b • P j - P i) (a • P i + b • P j - P i) = b ^ 2 * dot (P i - P j) (P i - P j) := by
    rw [show a = 1 - b by linarith]; simp [dot]; ring
  have e2 : dot (a • P i + b • P j - P j) (a • P i + b • P j - P j) = a ^ 2 * dot (P i - P j) (P i - P j) := by
    rw [show b = 1 - a by linarith]; simp [dot]; ring
  rcases le_total b a with h | h
  · exact .inl (disc_tile hk _ (by rw [e1, hd]; nlinarith))
  · exact .inr (disc_tile hk _ (by rw [e2, hd]; nlinarith))

theorem centre_ne (hk : 5 ≤ k) {M : ℕ} {x : ℕ → Fin n} {p : ℕ → ℤ} (C : Corners k P σ M x p)
    {g : ℕ} (hg : g < M) (c : Fin n) : P c ≠ corner k P x p g := by
  intro h
  obtain rfl := C.owner g hg c (h ▸ interior_subset (center_interior hk _ _))
  have h1 : rad k • unit (p g * ang k) = 0 := left_eq_add.mp h
  have hr := (ang_facts hk).2.2.2.2.2.2.2.1
  have h2 := sin_sq_add_cos_sq (p g * ang k)
  rcases smul_eq_zero.mp h1 with h1 | h1
  · exact hr.ne' h1
  · have a1 := congrArg Prod.fst h1; have a2 := congrArg Prod.snd h1
    simp only [unit, Prod.fst_zero, Prod.snd_zero] at a1 a2
    rw [a1, a2] at h2; norm_num at h2

/-- Every corner is the strict maximum of a linear functional on the hull. -/
theorem corner_support {M : ℕ} {x : ℕ → Fin n} {p : ℕ → ℤ} (C : Corners k P σ M x p) {g : ℕ} (hg : g < M) :
    ∃ w : Point, ∀ z ∈ hull k P σ, z ≠ corner k P x p g → dot w z < dot w (corner k P x p g) := by
  obtain ⟨w, hw⟩ := EvenHulls.Crossing.support_ccw (corner k P x p) C.three C.convex g hg
  refine ⟨w, fun z hz hne => ?_⟩
  rw [← C.hull] at hz
  refine (convexHull_min ?_ (EvenHulls.Crossing.support_hull w (corner k P x p g)) hz).resolve_left hne
  rintro _ ⟨j, hj, rfl⟩
  by_cases h : j = g
  · exact .inl (by rw [h])
  · exact .inr (hw j hj h)

end

section
variable {k m : ℕ} {P : Fin (m + 1) → Point} {σ : Fin (m + 1) → ℤ} {u v : Fin m → Fin (m + 1)} {h : Fin m → ℤ}

theorem Joins.step (hk : 5 ≤ k) (ho : Odd k) (T : Tree u v h k P σ) {e : Fin m} {i j : Fin (m + 1)}
    (hj : Joins u v e i j) : ∃ d, Step k P σ i d j := by
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, T.step e⟩
  · exact ⟨_, Step.symm hk ho (T.step e)⟩

/-- Tree and spokes. -/
def Adj (u v : Fin m → Fin (m + 1)) {M : ℕ} (x : ℕ → Fin (m + 1)) : Fin (m + 1) ⊕ Fin M → Fin (m + 1) ⊕ Fin M → Prop
  | .inl i, .inl j => ∃ f, Joins u v f i j
  | .inl i, .inr g => i = x g
  | .inr g, .inl i => i = x g
  | .inr _, .inr _ => False

def place (k : ℕ) (P : Fin (m + 1) → Point) {M : ℕ} (x : ℕ → Fin (m + 1)) (p : ℕ → ℤ) : Fin (m + 1) ⊕ Fin M → Point :=
  Sum.elim P fun g => corner k P x p g

theorem spokes_plane (hk : 5 ≤ k) (ho : Odd k) (A : Animal k P σ) (T : Tree u v h k P σ) {M : ℕ}
    {x : ℕ → Fin (m + 1)} {p : ℕ → ℤ} (C : Corners k P σ M x p) (a b c d : Fin (m + 1) ⊕ Fin M)
    (hab : Adj u v x a b) (hcd : Adj u v x c d) (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) :
    Disjoint (segment ℝ (place k P x p a) (place k P x p b)) (segment ℝ (place k P x p c) (place k P x p d)) := by
  have ee : ∀ i j i' j' : Fin (m + 1), (∃ f, Joins u v f i j) → (∃ f, Joins u v f i' j') → i ≠ i' → i ≠ j' →
      j ≠ i' → j ≠ j' → Disjoint (segment ℝ (P i) (P j)) (segment ℝ (P i') (P j')) := by
    refine EvenHulls.Crossing.shortest_plane (p := P) (adj := fun i j => ∃ f, Joins u v f i j) one_pos
      (fun a b hab => Animal.dist hk A hab) ?_
    rintro a b ⟨f, hf⟩
    obtain ⟨d, hd⟩ := Joins.step hk ho T hf; exact (Step.dist hd).le
  have es : ∀ (i j : Fin (m + 1)) (g : Fin M), (∃ f, Joins u v f i j) → i ≠ x g → j ≠ x g →
      Disjoint (segment ℝ (P i) (P j)) (segment ℝ (P (x g)) (corner k P x p g)) := by
    rintro i j g ⟨f, hf⟩ hi hj
    obtain ⟨d, hd⟩ := Joins.step hk ho T hf
    exact Disjoint.mono_left (edge_cover hk hd)
      (disjoint_union_left.mpr ⟨(spoke_miss hk A C g.isLt hi).symm, (spoke_miss hk A C g.isLt hj).symm⟩)
  have ss : ∀ g g' : Fin M, x g ≠ x g' → Disjoint (segment ℝ (P (x g)) (corner k P x p g))
      (segment ℝ (P (x g')) (corner k P x p g')) := fun g g' hg =>
    (spoke_miss hk A C g.isLt hg.symm).mono_right ((tile_convex _ _).segment_subset
      (interior_subset (center_interior hk _ _)) (Corners.mem_tile C g'.isLt.le))
  have kind : ∀ a b : Fin (m + 1) ⊕ Fin M, Adj u v x a b → (∃ i j, a = .inl i ∧ b = .inl j ∧ ∃ f, Joins u v f i j) ∨
      ∃ g : Fin M, (a = .inl (x g) ∨ b = .inl (x g)) ∧
        segment ℝ (place k P x p a) (place k P x p b) = segment ℝ (P (x g)) (corner k P x p g) := by
    rintro (i | g) (j | g') hab
    · exact .inl ⟨i, j, rfl, rfl, hab⟩
    · obtain rfl : i = x g' := hab
      exact .inr ⟨g', .inl rfl, rfl⟩
    · obtain rfl : j = x g := hab
      exact .inr ⟨g, .inr rfl, segment_symm ..⟩
    · exact hab.elim
  have ne : ∀ {i j : Fin (m + 1)}, (.inl i : Fin (m + 1) ⊕ Fin M) ≠ .inl j → i ≠ j := fun h h' => h (congrArg _ h')
  rcases kind a b hab with ⟨i, j, rfl, rfl, hf⟩ | ⟨g, hg, hs⟩ <;>
    rcases kind c d hcd with ⟨i', j', rfl, rfl, hf'⟩ | ⟨g', hg', hs'⟩
  · exact ee _ _ _ _ hf hf' (ne h1) (ne h2) (ne h3) (ne h4)
  · rw [hs']
    rcases hg' with rfl | rfl
    · exact es _ _ _ hf (ne h1) (ne h3)
    · exact es _ _ _ hf (ne h2) (ne h4)
  · rw [hs]
    rcases hg with rfl | rfl
    · exact (es _ _ _ hf' (ne h1.symm) (ne h2.symm)).symm
    · exact (es _ _ _ hf' (ne h3.symm) (ne h4.symm)).symm
  · rw [hs, hs']
    refine ss _ _ ?_
    rcases hg with rfl | rfl <;> rcases hg' with rfl | rfl
    exacts [ne h1, ne h2, ne h3, ne h4]

/-- The two sides of a tree edge do not alternate around the hull. -/
theorem cut_nonalternating (hk : 5 ≤ k) (ho : Odd k) (A : Animal k P σ) (T : Tree u v h k P σ) {M : ℕ}
    {x : ℕ → Fin (m + 1)} {p : ℕ → ℤ} (C : Corners k P σ M x p) (e : Fin m) :
    Nonalternating M (fun g => Far u v e (x g)) := by
  let base : Fin (m + 1) ⊕ Fin M → Fin (m + 1) := Sum.elim id fun g => x g
  let w : ℕ → Fin (m + 1) ⊕ Fin M := fun g => if hg : g < M then .inr ⟨g, hg⟩ else .inl 0
  have hw : ∀ g (hg : g < M), w g = .inr ⟨g, hg⟩ := fun g hg => by simp [w, hg]
  have qw : ∀ g, g < M → place k P x p (w g) = corner k P x p g := fun g hg => by rw [hw g hg]; rfl
  have key := EvenHulls.planar_cut_nonalternating (n := M) (place k P x p) w (Adj u v x) (fun a => Far u v e (base a)) ?_ ?_ ?_ ?_
  · intro a b c d hab hbc hcd hd
    have := key a b c d hab hbc hcd hd
    simpa only [hw a (by omega), hw b (by omega), hw c (by omega), hw d hd, base, Sum.elim_inr] using this
  · intro g hg
    obtain ⟨z, hz⟩ := corner_support C hg
    refine EvenHulls.Crossing.extreme_of_support (v := z) fun j hj => ?_
    rw [qw g hg]
    rcases j with c | g'
    · exact hz _ (tile_hull c (interior_subset (center_interior hk _ _))) (centre_ne hk C hg c)
    · refine hz _ (tile_hull _ (Corners.mem_tile C g'.isLt.le)) fun h => hj ?_
      have hm := Corners.mem_tile C g'.isLt.le
      change corner k P x p g' = corner k P x p g at h
      rw [hw g hg]
      by_contra hne
      have hne : (g' : ℕ) ≠ g := fun h' => hne (congrArg Sum.inr (Fin.ext h'))
      obtain ⟨z', hz'⟩ := EvenHulls.Crossing.support_ccw (corner k P x p) C.three C.convex g hg
      have := hz' g' g'.isLt hne
      rw [h] at this; exact lt_irrefl _ this
  · intro a b c hab hbc hc
    rw [qw a (by omega), qw b (by omega), qw c hc]; exact C.convex a b c hab hbc hc
  · exact spokes_plane hk ho A T C
  · -- both sides are connected
    have mid : ∀ a b : Fin (m + 1), (Far u v e a ↔ Far u v e b) → ReflTransGen (fun s t => Adj u v x s t ∧
        (Far u v e (base s) ↔ Far u v e a) ∧ (Far u v e (base t) ↔ Far u v e a)) (.inl a) (.inl b) := by
      intro a b hab
      have := side_conn T.linked e hab
      clear hab
      induction this with
      | refl => exact .refl
      | tail _ hst ih => obtain ⟨⟨f, _, hf⟩, h1, h2⟩ := hst; exact ih.tail ⟨⟨f, hf⟩, h1, h2⟩
    intro a b hab
    have ha : ReflTransGen (fun s t => Adj u v x s t ∧ (Far u v e (base s) ↔ Far u v e (base a)) ∧
        (Far u v e (base t) ↔ Far u v e (base a))) a (.inl (base a)) := by
      rcases a with a | g
      · exact .refl
      · exact .single ⟨rfl, Iff.rfl, Iff.rfl⟩
    have hb : ReflTransGen (fun s t => Adj u v x s t ∧ (Far u v e (base s) ↔ Far u v e (base a)) ∧
        (Far u v e (base t) ↔ Far u v e (base a))) (.inl (base b)) b := by
      rcases b with b | g
      · exact .refl
      · exact .single ⟨rfl, hab.symm, hab.symm⟩
    exact (ha.trans (mid _ _ hab)).trans hb

/-- Any function on the cells is the sum of its increments along the tree. -/
theorem potential (H : Linked u v) (r : Fin (m + 1)) (y : Fin (m + 1) → Point) (i : Fin (m + 1)) :
    y i = y r + ∑ e, if Sep u v e i r then (if Far u v e r then (-1 : ℝ) else 1) • (y (v e) - y (u e)) else 0 := by
  induction H r i with
  | refl => simp [Sep]
  | @tail a b _ hab ih =>
    obtain ⟨f, hf⟩ := hab
    have hs := hf.sep H
    have : y b - y a = ∑ e, ((if Sep u v e b r then (if Far u v e r then (-1 : ℝ) else 1) • (y (v e) - y (u e)) else 0) -
        if Sep u v e a r then (if Far u v e r then (-1 : ℝ) else 1) • (y (v e) - y (u e)) else 0) := by
      rw [Finset.sum_eq_single f]
      · have h1 := far_v (u := u) (v := v) f
        have h2 := not_far_u H f
        rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> by_cases h3 : Far u v f r <;> simp [Sep, h1, h2, h3]
      · intro e _ hne
        have := hf.congr (Ne.symm hne) (x := r)
        by_cases h1 : Sep u v e b r
        · simp [h1, this.mpr h1]
        · simp [h1, mt this.mp h1]
      · simp
    rw [Finset.sum_sub_distrib] at this
    have e2 := sub_eq_iff_eq_add.mp this
    rw [e2, ih]; abel

end

theorem root_alt {a b c d r : Prop} (h : ¬(a ↔ b) → (a ↔ c) → ¬(b ↔ d)) :
    ¬(¬(a ↔ r) ↔ ¬(b ↔ r)) → (¬(a ↔ r) ↔ ¬(c ↔ r)) → ¬(¬(b ↔ r) ↔ ¬(d ↔ r)) := by tauto

theorem root_cut {a b r : Prop} (h : ¬(a ↔ r) ↔ b) : a ↔ (r ↔ ¬b) := by tauto

theorem labels : Target.labels := by
  intro k m P σ u v h M x p hk ho A T C
  have H := T.linked
  have hM : 0 < M := by have := C.three; omega
  have alt : ∀ e, Nonalternating M (fun g => Sep u v e (x g) (x 0)) := by
    intro e i j l l' h1 h2 h3 h4
    exact root_alt (cut_nonalternating hk ho A T C e i j l l' h1 h2 h3 h4)
  have cuts : ∀ e, ∃ a b, a ≤ b ∧ b < M ∧ ∀ g ≤ M, Sep u v e (x g) (x 0) ↔ a < g ∧ g ≤ b := fun e =>
    EvenHulls.cut_interval hM (alt e) (fun h => h Iff.rfl) (fun h => h (by rw [C.closed.1]))
  choose a b hab using cuts
  have lam : ∀ e f, EvenHulls.LaminarCuts M (fun g => Sep u v e (x g) (x 0)) fun g => Sep u v f (x g) (x 0) := by
    intro e f
    rcases laminar H (x 0) e f with h | h | h
    · exact .inl fun g _ => h (x g)
    · exact .inr (.inl fun g _ => h (x g))
    · exact .inr (.inr fun g _ => h (x g))
  have nc := fun e f => EvenHulls.cuts_no_cross (hab e).2.1 (hab f).2.1 (hab e).2.2 (hab f).2.2 (lam e f)
  refine ⟨a, b, fun e => if Far u v e (x 0) then -1 else 1, C, ⟨fun e => ⟨(hab e).1, (hab e).2.1⟩, ?_⟩, ?_, ?_, ?_⟩
  · intro e f h1 h2 h3 h4
    have := nc e f; have := nc f e; have := (hab e).1; have := (hab f).1
    omega
  · intro e g hg
    exact root_cut ((hab e).2.2 g hg)
  · exact fun e => ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩
  · intro y g hg
    rw [potential H (x 0) y (x (g + 1)), potential H (x 0) y (x g), add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [(hab e).2.2 (g + 1) hg, (hab e).2.2 g hg.le]
    exact EvenHulls.cut_jump (hab e).1 _

end OddHulls.A
