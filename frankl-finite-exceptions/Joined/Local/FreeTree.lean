module

public import Joined.Local.Bridge

@[expose] public section

open Finset Window WindowRanks WindowLong WindowMean Window.Pairs
open scoped BigOperators

namespace WindowLocal

section
variable (r m N K g : ℕ)

/-- The parameters of the free labels: `m` inside, `N` outside, rows of `K + g` labels. -/
def freePar : Parameters := ⟨r, 0, m + N, K + g⟩

def freeSpl : Split (freePar r m N K g) := ⟨m, K⟩

theorem freeSpl_N : (freeSpl r m N K g).N = N := Nat.add_sub_cancel_left m N
theorem freeSpl_g : (freeSpl r m N K g).g = g := Nat.add_sub_cancel_left K g
theorem freeSpl_le : (freeSpl r m N K g).m ≤ (freePar r m N K g).n := Nat.le_add_right m N

end

variable {r m N K g n : ℕ}

/-- The labelling of the free labels. -/
def freeJoin {α : Type*} (σ : Fin m → α) (τ : Fin N → α) (x : Fin (m + N)) : α := Fin.addCases σ τ x

theorem inside_val {a : Parameters} (b : Split a) (hm : b.m ≤ a.n) (x : Fin b.m) :
    (rankPairInside b hm x).val = x.val := by
  have h : (initialSegment a.n b.m).orderEmbOfFin (card_initialSegment hm) =
      Fin.castLEOrderEmb hm := by
    refine (orderEmbOfFin_unique' _ fun x => ?_).symm
    simp [initialSegment]
  change ((initialSegment a.n b.m).orderEmbOfFin (card_initialSegment hm) x).val = _
  rw [h]; rfl

theorem outside_val {a : Parameters} (b : Split a) (hm : b.m ≤ a.n) (x : Fin b.N) :
    (rankPairOutside b hm x).val = b.m + x.val := by
  have hN : b.N = a.n - b.m := rfl
  let e : Fin b.N ↪o Fin a.n := OrderEmbedding.ofStrictMono
    (fun x => ⟨b.m + x.val, by have := x.isLt; omega⟩) fun x y h => by
      change b.m + x.val < b.m + y.val
      have : x.val < y.val := h
      omega
  have hc : ((initialSegment a.n b.m)ᶜ).card = b.N := by
    rw [card_compl, Fintype.card_fin, card_initialSegment hm]; rfl
  have h : (initialSegment a.n b.m)ᶜ.orderEmbOfFin hc = e := by
    refine (orderEmbOfFin_unique' _ fun x => ?_).symm
    simp only [initialSegment, mem_compl, mem_filter, mem_univ, true_and, not_lt]
    exact Nat.le_add_right _ _
  change ((initialSegment a.n b.m)ᶜ.orderEmbOfFin hc x).val = _
  rw [h]; rfl

theorem join_inside {α : Type*} (σ : Fin m → α) (τ : Fin N → α) (x : Fin m) :
    freeJoin σ τ (rankPairInside (freeSpl r m N K g) (freeSpl_le r m N K g) x) = σ x := by
  have : rankPairInside (freeSpl r m N K g) (freeSpl_le r m N K g) x = Fin.castAdd N x :=
    Fin.ext (inside_val _ _ _)
  rw [this]; exact Fin.addCases_left _

theorem join_outside {α : Type*} (σ : Fin m → α) (τ : Fin N → α) (x : Fin (freeSpl r m N K g).N) :
    freeJoin σ τ (rankPairOutside (freeSpl r m N K g) (freeSpl_le r m N K g) x) =
      τ (Fin.cast (freeSpl_N r m N K g) x) := by
  have : rankPairOutside (freeSpl r m N K g) (freeSpl_le r m N K g) x =
      Fin.natAdd m (Fin.cast (freeSpl_N r m N K g) x) := Fin.ext (outside_val _ _ _)
  rw [this]; exact Fin.addCases_right _

/-- The labels of a row in the full ground set, with the repeats `F`. -/
def fullRow (σ : Fin m → Fin n) (τ : Fin N → Fin n) (F : Row n) (X : Row (m + N)) : Row n :=
  X.image (freeJoin σ τ) ∪ F

theorem fullRow_pair (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (F : Row n) (X : Row m)
    (Y : Row (freeSpl r m N K g).N) :
    fullRow σ τ F (rankPairRow (freeSpl r m N K g) (freeSpl_le r m N K g) (X, Y)) =
      (X.map σ ∪ (Y.map (finCongr (freeSpl_N r m N K g)).toEmbedding).map τ) ∪ F := by
  unfold fullRow
  congr 1
  unfold rankPairRow
  rw [show (X, Y).1 = X from rfl, show (X, Y).2 = Y from rfl]
  ext z
  constructor
  · intro h
    obtain ⟨w, hw, h⟩ := mem_image.mp h
    rw [mem_union, mem_map, mem_map]
    have hw' := (@mem_union _ (_) _ _ _).mp hw
    obtain ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ := hw'.imp mem_map.mp mem_map.mp
    · exact Or.inl ⟨x, hx, by rw [← h]; exact (join_inside _ _ _).symm⟩
    · exact Or.inr ⟨_, mem_map_of_mem _ hy, by rw [← h]; exact (join_outside _ _ _).symm⟩
  · intro h
    rw [mem_union, mem_map, mem_map] at h
    refine mem_image.mpr ?_
    obtain ⟨x, hx, rfl⟩ | ⟨w, hw, rfl⟩ := h
    · exact ⟨_, (@mem_union _ (_) _ _ _).mpr (Or.inl (mem_map_of_mem _ hx)), join_inside _ _ _⟩
    · obtain ⟨y, hy, rfl⟩ := mem_map.mp hw
      exact ⟨_, (@mem_union _ (_) _ _ _).mpr (Or.inr (mem_map_of_mem _ hy)), join_outside _ _ _⟩

/-- The test of a row which receives the repeats `F`: membership of the full row in `E`. -/
noncomputable def rowTest (σ : Fin m → Fin n) (τ : Fin N → Fin n) (F : Row n) (E : Family n)
    (M L : ℕ) (j : ℤ) (X : Row (m + N)) : Bool :=
  @decide (j = -(M:ℤ) ∨ (j ≤ L ∧ fullRow σ τ F X ∈ E)) (Classical.propDecidable _)

/-- The private tests of a row on the free labels, with one continuation. -/
noncomputable def rowTests (r K g : ℕ) (σ : Fin m → Fin n) (τ : Fin N → Fin n) (F : Row n)
    (E : Family n) (M L : ℕ) : PrivateRankTests (freeSpl r m N K g) M L :=
  ⟨1, fun _ => 1, fun _ => rowTest σ τ F E M L⟩

theorem rowTest_pair (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (F : Row n) (E : Family n) {M L : ℕ}
    {i : ℤ} (hi : i ≤ L) (X : Row m) (Y : Row (freeSpl r m N K g).N) :
    nodeTrial σ τ F M E i X (Y.map (finCongr (freeSpl_N r m N K g)).toEmbedding) =
      rowTest σ τ F E M L i (rankPairRow (freeSpl r m N K g) (freeSpl_le r m N K g) (X, Y)) := by
  unfold nodeTrial rowTest
  rw [fullRow_pair]
  exact decide_eq_decide.mpr (by simp only [hi, true_and])

/-- The bridge with the outside labels numbered by `Fin N`. -/
theorem trial_gain_le_cast {a : Parameters} {b : Split a} {N₀ : ℕ} (eN : b.N = N₀) (hm : b.m ≤ a.n)
    {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L) (u : Fin f.count) {A₁ A₂ : Row b.m}
    {B₁ B₂ : Row N₀} (hA₁ : A₁.card = b.K) (hA₂ : A₂.card = b.K) (hB₁ : B₁.card = b.g)
    (hB₂ : B₂.card = b.g) {P : ℝ} (hP : 0 < P) (c : Fin a.n → ℝ) {weight : ℝ → ℝ}
    (hw : ∀ t, 0 ≤ weight t) {F₁ F₂ : ℤ → Row b.m → Row N₀ → Bool} {G : ℤ → Row a.n → Bool}
    {c₁ : Fin b.m → ℝ} {c₂ : Fin N₀ → ℝ} (hc₁ : ∀ x, c (rankPairInside b hm x) = c₁ x)
    (hc₂ : ∀ y, c (rankPairOutside b hm y) = c₂ (Fin.cast eN y))
    (hF₁ : ∀ i ∈ Icc (-(M:ℤ)) L, ∀ X Y, F₁ i X (Y.map (finCongr eN).toEmbedding) =
      f.test u i (rankPairRow b hm (X, Y)))
    (hF₂ : ∀ i ∈ Icc (-(M:ℤ)) L, ∀ X Y, F₂ i X (Y.map (finCongr eN).toEmbedding) =
      G i (rankPairRow b hm (X, Y)))
    {U V : ℤ → TrialOrders (Fin b.m) (Fin N₀) → ℤ}
    (hU : ∀ z ∈ Icc (-(M:ℤ) + -(M:ℤ)) (L+L), TrialReads A₁ B₁ true (-(M:ℤ)) L
      ((A₁.card : ℤ)+A₂.card+z) ((B₁.card : ℤ)+B₂.card-z) F₁ (U z))
    (hV : ∀ z ∈ Icc (-(M:ℤ) + -(M:ℤ)) (L+L), TrialReads A₂ B₂ false (-(M:ℤ)) L
      ((A₁.card : ℤ)+A₂.card+z) ((B₁.card : ℤ)+B₂.card-z) F₂ (V z))
    {W : ℕ} (hN : W ≤ M + M ∧ (W : ℤ) ≤ L + L) :
    trialGain b f u hm c P weight (clippedTest (-(M:ℤ)) L G) W ≤
      splitGain A₁ A₂ B₁ B₂ (-(M:ℤ)) L c₁ c₂ P weight U V := by
  subst eN
  have e (Y : Row b.N) : Y.map (finCongr (rfl : b.N = b.N)).toEmbedding = Y := by
    ext y; simp
  simp only [e] at hF₁ hF₂
  have h1 : c₁ = fun x => c (rankPairInside b hm x) := funext fun x => (hc₁ x).symm
  have h2 : c₂ = fun x => c (rankPairOutside b hm x) := funext fun x => (hc₂ x).symm
  rw [h1, h2]
  exact trial_gain_le hm f u hA₁ hA₂ hB₁ hB₂ hP c hw hF₁ hF₂ hU hV hN

end WindowLocal
