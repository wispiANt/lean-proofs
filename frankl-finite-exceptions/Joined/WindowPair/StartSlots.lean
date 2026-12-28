module

public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Joined.WindowPair.PairLemma
public import Joined.WindowPair.StartBound

@[expose] public section

/-! The rows of the pair as functions of the letters of the triples. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge
open scoped BigOperators ENNReal

attribute [local instance] startLettersMeasurable startLettersSingleton finsetMeasurable

section Split
variable {P Λ ι : Type*} [Fintype P] [DecidableEq P] [Fintype Λ] [DecidableEq Λ]
  [Fintype ι] [DecidableEq ι]

/-- The labels of `S` off the slots, and one label for each slot. -/
def slotRead (S : Finset P) (p : ι → P) (e : P ≃ Λ) (y : ι → Λ) : Finset Λ :=
  (S \ univ.image p).map e.toEmbedding ∪ univ.image y

theorem pathAt_read {S : Finset P} {p q : ι → P} (hp : Function.Injective p) (hpS : ∀ i, p i ∈ S)
    (e : P ≃ Λ) (x : ι → ℝ × ℝ) (s : ℝ) : pathAt S p q e x s =
      slotRead S p e fun i => if Moved (x i) s then e (q i) else e (p i) := by
  ext z
  simp only [pathAt,slotRead,movedSlots,mem_union,mem_sdiff,mem_image,mem_filter,mem_univ,true_and,
    mem_map_equiv]
  constructor
  · rintro (⟨h₁,h₂⟩|⟨i,hi,rfl⟩)
    · by_cases h : ∃ i, p i = e.symm z
      · obtain ⟨i,hi⟩ := h
        have hz : e (p i) = z := by rw [hi]; simp
        exact Or.inr ⟨i,by rw [if_neg fun hm => h₂ ⟨i,hm,hz⟩]; exact hz⟩
      · exact Or.inl ⟨h₁,h⟩
    · exact Or.inr ⟨i,by rw [if_pos hi]⟩
  · rintro (⟨h₁,h₂⟩|⟨i,hi⟩)
    · exact Or.inl ⟨h₁,fun ⟨i,_,hi⟩ => h₂ ⟨i,by rw [← hi]; simp⟩⟩
    · split_ifs at hi with hm
      · exact Or.inr ⟨i,hm,hi⟩
      · refine Or.inl ⟨by rw [← hi]; simpa using hpS i,?_⟩
        rintro ⟨j,hj,h⟩
        rw [← hi] at h
        exact hm (hp (e.injective h) ▸ hj)

theorem pathMid_read {S : Finset P} {a b o : ι → P} (hb : Function.Injective b)
    (hbS : ∀ i, b i ∈ S) (e : P ≃ Λ) (x : ι → (ℝ × ℝ) × (ℝ × ℝ)) {s z : ℝ}
    (hx : ∀ i, ¬(Moved (x i).1 s ∧ Moved (x i).2 z)) : pathMid S a b o e x s z =
      slotRead S b e fun i =>
        if Moved (x i).1 s then e (a i) else if Moved (x i).2 z then e (o i) else e (b i) := by
  ext y
  simp only [pathMid,midOf,slotRead,movedSlots,mem_union,mem_sdiff,mem_image,mem_filter,mem_univ,
    true_and,mem_map_equiv]
  constructor
  · rintro (⟨⟨h₁,h₂⟩,h₃⟩|(⟨i,hi,rfl⟩|⟨i,hi,rfl⟩))
    · by_cases h : ∃ i, b i = e.symm y
      · obtain ⟨i,hi⟩ := h
        have hz : e (b i) = y := by rw [hi]; simp
        exact Or.inr ⟨i,by rw [if_neg fun hm => h₂ ⟨i,hm,hz⟩,if_neg fun hm => h₃ ⟨i,hm,hz⟩]; exact hz⟩
      · exact Or.inl ⟨h₁,h⟩
    · exact Or.inr ⟨i,by rw [if_pos hi]⟩
    · exact Or.inr ⟨i,by rw [if_neg fun hm => hx i ⟨hm,hi⟩,if_pos hi]⟩
  · rintro (⟨h₁,h₂⟩|⟨i,hi⟩)
    · exact Or.inl ⟨⟨h₁,fun ⟨i,_,hi⟩ => h₂ ⟨i,by rw [← hi]; simp⟩⟩,
        fun ⟨i,_,hi⟩ => h₂ ⟨i,by rw [← hi]; simp⟩⟩
    · split_ifs at hi with hm hm'
      · exact Or.inr (Or.inl ⟨i,hm,hi⟩)
      · exact Or.inr (Or.inr ⟨i,hm',hi⟩)
      · refine Or.inl ⟨⟨by rw [← hi]; simpa using hbS i,?_⟩,?_⟩
        · rintro ⟨j,hj,h⟩; rw [← hi] at h; exact hm (hb (e.injective h) ▸ hj)
        · rintro ⟨j,hj,h⟩; rw [← hi] at h; exact hm' (hb (e.injective h) ▸ hj)
end Split

section Slots
variable {d k N : ℕ} {J : Finset (Fin d)}

/-- The three positions of a slot. -/
def slotPos : J × Fin 3 ↪ PPos d k where
  toFun x := ![aPos x.1,bPos x.1,oPos x.1] x.2
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have key : x = y ∧ i = j := by
      fin_cases x <;> fin_cases y <;> first
        | exact ⟨rfl,pairPos.inja h⟩
        | exact ⟨rfl,pairPos.injb h⟩
        | exact ⟨rfl,pairPos.injo h⟩
        | (exfalso; change (Sum.inl _ : PPos d k) = Sum.inr _ at h; cases h)
        | (exfalso; change (Sum.inr _ : PPos d k) = Sum.inl _ at h; cases h)
        | (exfalso; have h' := Sum.inr.inj h; cases h')
    rw [key.1,key.2]

theorem slotPos_a (i : J) : slotPos (k := k) (i,0) = aPos i := rfl
theorem slotPos_b (i : J) : slotPos (k := k) (i,1) = bPos i := rfl
theorem slotPos_o (i : J) : slotPos (k := k) (i,2) = oPos i := rfl

/-- A permutation of the letters in each slot. -/
noncomputable def slotPerm (σ : J → Equiv.Perm (Fin 3)) : Equiv.Perm (PPos d k) :=
  Equiv.Perm.viaEmbedding (Equiv.prodShear (Equiv.refl J) σ) slotPos

theorem slotPerm_pos (σ : J → Equiv.Perm (Fin 3)) (i : J) (x : Fin 3) :
    slotPerm (k := k) σ (slotPos (i,x)) = slotPos (i,σ i x) := by
  unfold slotPerm; rw [Equiv.Perm.viaEmbedding_apply]; rfl

theorem slotPerm_off (σ : J → Equiv.Perm (Fin 3)) {p : PPos d k} (h : ∀ (i : J) x, slotPos (i,x) ≠ p) :
    slotPerm σ p = p :=
  Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ fun ⟨y,hy⟩ => h y.1 y.2 hy

/-- The row with the letter `x i` in the slot `i`, for the order `e`. -/
noncomputable def letterRow (S : Finset (PPos d k)) (p : J → PPos d k) (e : PPos d k ≃ Fin N)
    (x : J → Fin 3) : Finset (Fin N) := slotRead S p e fun i => e (slotPos (i,x i))

theorem slotRead_perm {S : Finset (PPos d k)} {p : J → PPos d k} (σ : J → Equiv.Perm (Fin 3))
    (e : PPos d k ≃ Fin N) (hS : ∀ (i : J) x, slotPos (i,x) ∈ S → slotPos (i,x) ∈ univ.image p)
    (y : J → Fin N) : slotRead S p ((slotPerm σ).trans e) y = slotRead S p e y := by
  unfold slotRead
  congr 1
  ext z
  simp only [mem_map]
  constructor <;> rintro ⟨q,hq,rfl⟩ <;> refine ⟨q,hq,?_⟩ <;>
    · have := slotPerm_off σ (p := q) fun i x h => (mem_sdiff.mp hq).2
        (h ▸ hS i x (h ▸ (mem_sdiff.mp hq).1))
      simp [this]

theorem slots_rowA (i : J) (x : Fin 3) (h : slotPos (i,x) ∈ rowA d k) :
    slotPos (k := k) (i,x) ∈ univ.image (aPos (J := J)) := by
  have hp := pairPos (d := d) (k := k) (J := J)
  fin_cases x
  · exact mem_image_of_mem _ (mem_univ i)
  · exact absurd (hp.hb i) (disjoint_left.mp hp.disj h)
  · exact absurd h (hp.hoA i)

theorem slots_rowB (i : J) (x : Fin 3) (h : slotPos (i,x) ∈ rowB d k) :
    slotPos (k := k) (i,x) ∈ univ.image (bPos (J := J)) := by
  have hp := pairPos (d := d) (k := k) (J := J)
  fin_cases x
  · exact absurd h (disjoint_left.mp hp.disj (hp.ha i))
  · exact mem_image_of_mem _ (mem_univ i)
  · exact absurd h (hp.hoB i)

theorem rowA_letters (σ : J → Equiv.Perm (Fin 3)) (e : PPos d k ≃ Fin N)
    (x : J → (ℝ × ℝ) × (ℝ × ℝ)) (s : ℝ) :
    pathAt (rowA d k) aPos bPos ((slotPerm σ).trans e) (marks₁ x) s =
      letterRow (rowA d k) aPos e fun i => letterA (σ i) (x i) s := by
  rw [pathAt_read pairPos.inja pairPos.ha,slotRead_perm σ e slots_rowA]
  unfold letterRow
  congr 1; funext i
  simp only [letterA,marks₁,Equiv.trans_apply,← slotPos_a,← slotPos_b,slotPerm_pos]
  split_ifs <;> rfl

theorem rowB_letters (σ : J → Equiv.Perm (Fin 3)) (e : PPos d k ≃ Fin N)
    (x : J → (ℝ × ℝ) × (ℝ × ℝ)) {s z : ℝ} (hx : ∀ i, ¬(Moved (x i).1 s ∧ Moved (x i).2 z)) :
    pathMid (rowB d k) aPos bPos oPos ((slotPerm σ).trans e) x s z =
      letterRow (rowB d k) bPos e fun i => letterB (σ i) (x i) s z := by
  rw [pathMid_read pairPos.injb pairPos.hb _ _ hx,slotRead_perm σ e slots_rowB]
  unfold letterRow
  congr 1; funext i
  simp only [letterB,Equiv.trans_apply,← slotPos_a,← slotPos_b,← slotPos_o,slotPerm_pos]
  split_ifs <;> rfl

theorem signedStart_excl {u s z : ℝ} (hs : |s| ≤ u) (hz : |z| ≤ u) (x : StartOneTriple) :
    ¬(Moved (signedStart u x).2.1 s ∧ Moved (signedStart u x).2.2 z) := by
  have h₁ := not_moved_noMark hs
  have h₂ := not_moved_noMark hz
  unfold signedStart
  split_ifs <;> simp [h₁,h₂]

theorem av_slotPerm {F : (PPos d k ≃ Fin N) → ℝ} :
    av F = av fun e => av fun σ : J → Equiv.Perm (Fin 3) => F ((slotPerm σ).trans e) := by
  rw [av_comm]
  have h (σ : J → Equiv.Perm (Fin 3)) : av (fun e => F ((slotPerm σ).trans e)) = av F :=
    av_equiv (⟨fun e => (slotPerm σ).trans e,fun e => (slotPerm σ).symm.trans e,
      fun e => by ext; simp,fun e => by ext; simp⟩ : (PPos d k ≃ Fin N) ≃ (PPos d k ≃ Fin N)) F
  simp only [h,av_const]
end Slots
end WindowPair
