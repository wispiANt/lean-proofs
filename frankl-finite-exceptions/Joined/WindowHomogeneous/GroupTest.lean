module

public import Joined.WindowHomogeneous.Average

@[expose] public section

/-! §18.1: rows after few exchanges, and the group tests. -/

namespace WindowHomogeneous

open Finset Window
open scoped BigOperators

variable {N d m : ℕ}

/-- A partition of `U` into `m` rows of size `d`. -/
structure RowPartition (d m : ℕ) (U : Row N) (R : Fin m → Row N) : Prop where
  card : ∀ i, (R i).card = d
  disj : ∀ i j, i ≠ j → Disjoint (R i) (R j)
  cover : univ.biUnion R = U

/-- Some partition of `U` into `m` rows can be changed into `m` rows of `A` by at most
`k` exchanges in total. The new rows may overlap. -/
def Repairable (A : Family N) (d m : ℕ) (U : Row N) (k : ℕ) : Prop :=
  ∃ R T : Fin m → Row N, RowPartition d m U R ∧ (∀ i, T i ∈ A ∧ (T i).card = d) ∧
    ∑ i, (R i \ T i).card ≤ k

/-- The condition of a shifted family, for right shifts within the slice. -/
def RightClosed (A : Family N) : Prop :=
  ∀ X ∈ A, ∀ x ∈ X, ∀ y ∉ X, x < y → rightShift X x y ∈ A

theorem Repairable.mono {A : Family N} {U : Row N} {k l : ℕ} (h : Repairable A d m U k)
    (hkl : k ≤ l) : Repairable A d m U l := by
  obtain ⟨R,T,h₁,h₂,h₃⟩ := h
  exact ⟨R,T,h₁,h₂,h₃.trans hkl⟩

theorem RowPartition.card_eq {U : Row N} {R : Fin m → Row N} (h : RowPartition d m U R) :
    U.card = m*d := by
  rw [← h.cover,card_biUnion fun i _ j _ hij => h.disj i j hij]
  simp [h.card]

theorem RowPartition.score_eq {U : Row N} {R : Fin m → Row N} (h : RowPartition d m U R)
    (v : Fin N → ℝ) : score v U = ∑ i, score v (R i) := by
  unfold score
  rw [← h.cover,sum_biUnion fun i _ j _ hij => h.disj i j hij]

/-- One right shift of the pool does not increase the distance of the shifted row. -/
theorem shift_target {R T : Row N} {x y : Fin N} (hxy : x < y) (hx : x ∈ R) (hy : y ∉ R)
    {A : Family N} (hA : RightClosed A) (hT : T ∈ A) :
    ∃ T' ∈ A, T'.card = T.card ∧ ((rightShift R x y) \ T').card ≤ (R \ T).card := by
  have hne : x ≠ y := hxy.ne
  by_cases h : x ∈ T ∧ y ∉ T
  · refine ⟨rightShift T x y,hA T hT x h.1 y h.2 hxy,?_,?_⟩
    · unfold rightShift
      rw [card_insert_of_notMem (by simp [h.2]),card_erase_add_one h.1]
    · apply card_le_card
      intro z hz
      simp only [rightShift,mem_sdiff,mem_insert,mem_erase,not_or,not_and] at hz ⊢
      obtain ⟨h₁,h₂,h₃⟩ := hz
      rcases h₁ with h₁ | h₁
      · exact absurd h₁ h₂
      · exact ⟨h₁.2,h₃ h₁.1⟩
  · refine ⟨T,hT,rfl,?_⟩
    by_cases hyT : y ∈ T
    · apply card_le_card
      intro z hz
      simp only [rightShift,mem_sdiff,mem_insert,mem_erase] at hz ⊢
      rcases hz.1 with h₁ | h₁
      · exact absurd (h₁ ▸ hyT) hz.2
      · exact ⟨h₁.2,hz.2⟩
    · have hxT : x ∉ T := fun hh => h ⟨hh,hyT⟩
      have hsub : rightShift R x y \ T ⊆ insert y ((R \ T).erase x) := by
        intro z hz
        simp only [rightShift,mem_sdiff,mem_insert,mem_erase] at hz ⊢
        tauto
      refine (card_le_card hsub).trans ((card_insert_le _ _).trans (le_of_eq ?_))
      exact card_erase_add_one (mem_sdiff.mpr ⟨hx,hxT⟩)

theorem Repairable.shift {A : Family N} (hA : RightClosed A) {U : Row N} {k : ℕ}
    (h : Repairable A d m U k) {x y : Fin N} (hxy : x < y) (hx : x ∈ U) (hy : y ∉ U) :
    Repairable A d m (rightShift U x y) k := by
  classical
  obtain ⟨R,T,hR,hT,hk⟩ := h
  have hxU := hx
  rw [← hR.cover,mem_biUnion] at hxU
  obtain ⟨a,_,ha⟩ := hxU
  have hyR (i) : y ∉ R i := fun hh => hy (hR.cover ▸ mem_biUnion.mpr ⟨i,mem_univ i,hh⟩)
  have hxR (i) (hi : i ≠ a) : x ∉ R i := fun hh =>
    (disjoint_left.mp (hR.disj i a hi)) hh ha
  obtain ⟨T',hT',hc,hd⟩ := shift_target hxy ha (hyR a) hA (hT a).1
  refine ⟨Function.update R a (rightShift (R a) x y),Function.update T a T',⟨?_,?_,?_⟩,?_,?_⟩
  · intro i
    by_cases hi : i = a
    · subst hi
      rw [Function.update_self]; unfold rightShift
      rw [card_insert_of_notMem (by simp [hyR i]),card_erase_add_one ha,hR.card]
    · rw [Function.update_of_ne hi,hR.card]
  · have key (j) (hj : j ≠ a) : Disjoint (rightShift (R a) x y) (R j) := by
      rw [disjoint_left]
      intro z hz hzj
      rcases mem_insert.mp hz with rfl | hz
      · exact hyR j hzj
      · exact disjoint_left.mp (hR.disj a j hj.symm) (mem_erase.mp hz).2 hzj
    intro i j hij
    by_cases hi : i = a
    · subst hi
      rw [Function.update_self,Function.update_of_ne hij.symm]; exact key j hij.symm
    · by_cases hj : j = a
      · subst hj
        rw [Function.update_self,Function.update_of_ne hij]; exact (key i hij).symm
      · rw [Function.update_of_ne hi,Function.update_of_ne hj]; exact hR.disj i j hij
  · ext z
    simp only [mem_biUnion,mem_univ,true_and]
    have hz : z ∈ U ↔ ∃ i, z ∈ R i := by rw [← hR.cover]; simp
    constructor
    · rintro ⟨i,hi⟩
      by_cases hia : i = a
      · subst hia
        rw [Function.update_self] at hi
        rcases mem_insert.mp hi with rfl | hi
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hi).1,hz.mpr ⟨i,(mem_erase.mp hi).2⟩⟩)
      · rw [Function.update_of_ne hia] at hi
        exact mem_insert_of_mem (mem_erase.mpr ⟨fun h => hxR i hia (h ▸ hi),hz.mpr ⟨i,hi⟩⟩)
    · intro hh
      rcases mem_insert.mp hh with rfl | hh
      · exact ⟨a,by rw [Function.update_self]; exact mem_insert_self _ _⟩
      · obtain ⟨hne,hh⟩ := mem_erase.mp hh
        obtain ⟨i,hi⟩ := hz.mp hh
        by_cases hia : i = a
        · subst hia
          exact ⟨i,by rw [Function.update_self]; exact mem_insert_of_mem (mem_erase.mpr ⟨hne,hi⟩)⟩
        · exact ⟨i,by rwa [Function.update_of_ne hia]⟩
  · intro i
    by_cases hi : i = a
    · subst hi; rw [Function.update_self]; exact ⟨hT',hc.trans (hT i).2⟩
    · rw [Function.update_of_ne hi]; exact hT i
  · refine le_trans (sum_le_sum fun i _ => ?_) hk
    by_cases hi : i = a
    · subst hi; rw [Function.update_self,Function.update_self]; exact hd
    · rw [Function.update_of_ne hi,Function.update_of_ne hi]

theorem Repairable.union {A : Family N} {a b k l : ℕ} {U V : Row N}
    (h : Repairable A d a U k) (h' : Repairable A d b V l) (hUV : Disjoint U V) :
    Repairable A d (a+b) (U ∪ V) (k+l) := by
  classical
  obtain ⟨R,T,hR,hT,hk⟩ := h
  obtain ⟨R',T',hR',hT',hl⟩ := h'
  have hsub (i) : R i ⊆ U := hR.cover ▸ subset_biUnion_of_mem R (mem_univ i)
  have hsub' (i) : R' i ⊆ V := hR'.cover ▸ subset_biUnion_of_mem R' (mem_univ i)
  refine ⟨Fin.append R R',Fin.append T T',⟨?_,?_,?_⟩,?_,?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hR.card i
    | right i => rw [Fin.append_right]; exact hR'.card i
  · intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left,Fin.append_left]
        exact hR.disj i j fun h => hij (h ▸ rfl)
      | right j =>
        rw [Fin.append_left,Fin.append_right]
        exact hUV.mono (hsub i) (hsub' j)
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left,Fin.append_right]
        exact (hUV.mono (hsub j) (hsub' i)).symm
      | right j =>
        rw [Fin.append_right,Fin.append_right]
        exact hR'.disj i j fun h => hij (h ▸ rfl)
  · ext z
    rw [← hR.cover,← hR'.cover]
    simp only [mem_biUnion,mem_univ,true_and,mem_union]
    constructor
    · rintro ⟨i,hi⟩
      induction i using Fin.addCases with
      | left i => exact Or.inl ⟨i,by rwa [Fin.append_left] at hi⟩
      | right i => exact Or.inr ⟨i,by rwa [Fin.append_right] at hi⟩
    · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
      · exact ⟨Fin.castAdd b i,by rwa [Fin.append_left]⟩
      · exact ⟨Fin.natAdd a i,by rwa [Fin.append_right]⟩
  · intro i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hT i
    | right i => rw [Fin.append_right]; exact hT' i
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    exact add_le_add hk hl

/-- §18.1, groups of `m ≥ q` rows, with `k` exchanges allowed: (G1) and (G2). -/
def GroupPass (A : Family N) (v : Fin N → ℝ) (C₀ : ℝ) (d m k : ℕ) (U : Row N) : Prop :=
  -(m:ℝ) ≤ score v U ∧ (C₀*m ≤ score v U ∨ Repairable A d m U k)

theorem score_shift_le {v : Fin N → ℝ} (hv : Monotone v) {U : Row N} {x y : Fin N}
    (hxy : x < y) (hx : x ∈ U) (hy : y ∉ U) : score v U ≤ score v (rightShift U x y) := by
  unfold score rightShift
  rw [sum_insert (fun h => hy (mem_erase.mp h).2),← add_sum_erase U v hx]
  exact add_le_add (hv hxy.le) le_rfl

/-- §18.1: the group tests are shifted. -/
theorem GroupPass.shift {A : Family N} (hA : RightClosed A) {v : Fin N → ℝ}
    (hv : Monotone v) {C₀ : ℝ} {k : ℕ} {U : Row N} (h : GroupPass A v C₀ d m k U)
    {x y : Fin N} (hxy : x < y) (hx : x ∈ U) (hy : y ∉ U) :
    GroupPass A v C₀ d m k (rightShift U x y) := by
  have hs := score_shift_le hv hxy hx hy
  exact ⟨h.1.trans hs,h.2.imp (fun h => h.trans hs) (fun h => h.shift hA hxy hx hy)⟩

theorem score_union (v : Fin N → ℝ) {U V : Row N} (h : Disjoint U V) :
    score v (U ∪ V) = score v U+score v V := sum_union h

/-- Lemma 18.3, both children passing: the parent passes unless its score is in
`[C₀m/6,C₀m)` and (G2) fails. -/
theorem child_repair {A : Family N} {v : Fin N → ℝ} {C₀ : ℝ} (hC₀ : 9 ≤ C₀) {a b k l : ℕ}
    (hab : a ≤ 3*b) (hba : b ≤ 3*a) {U V : Row N} (hUV : Disjoint U V)
    (h : GroupPass A v C₀ d a k U) (h' : GroupPass A v C₀ d b l V) :
    GroupPass A v C₀ d (a+b) (k+l) (U ∪ V) ∨
      (C₀*((a+b:ℕ):ℝ)/6 ≤ score v (U ∪ V) ∧ score v (U ∪ V) < C₀*((a+b:ℕ):ℝ) ∧
        ¬ Repairable A d (a+b) (U ∪ V) (k+l)) := by
  have hs := score_union v hUV
  have hab' : (a:ℝ) ≤ 3*b := by exact_mod_cast hab
  have hba' : (b:ℝ) ≤ 3*a := by exact_mod_cast hba
  have ha₀ : (0:ℝ) ≤ a := Nat.cast_nonneg _
  have hb₀ : (0:ℝ) ≤ b := Nat.cast_nonneg _
  have hG : -((a+b:ℕ):ℝ) ≤ score v (U ∪ V) := by
    push_cast; linarith [h.1,h'.1]
  by_cases hR : Repairable A d (a+b) (U ∪ V) (k+l)
  · exact Or.inl ⟨hG,Or.inr hR⟩
  by_cases hC : C₀*((a+b:ℕ):ℝ) ≤ score v (U ∪ V)
  · exact Or.inl ⟨hG,Or.inl hC⟩
  refine Or.inr ⟨?_,not_le.mp hC,hR⟩
  push_cast
  rcases h.2 with h₁ | h₁
  · nlinarith [h'.1]
  · rcases h'.2 with h₂ | h₂
    · nlinarith [h.1]
    · exact absurd (h₁.union h₂ hUV) hR

/-- §18.4: a partition into rows of `supp f₀` passes the first group test, unless its score
is at least `δ/2` and (G2) fails. -/
theorem first_group {A B : Family N} {v : Fin N → ℝ} {C₀ η δ : ℝ} {k : ℕ} {U : Row N}
    {R : Fin m → Row N} (hR : RowPartition d m U R) (hB : ∀ i, R i ∈ B)
    (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hmη : m*η ≤ δ/2) (hlow : ∀ X ∈ B, -η ≤ score v X)
    (hhigh : ∀ X ∈ B, X ∉ A → δ < score v X) :
    GroupPass A v C₀ d m k U ∨ (δ/2 ≤ score v U ∧ score v U < C₀*m ∧
      ¬ Repairable A d m U k) := by
  classical
  have hs := hR.score_eq v
  have hm₀ : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hsum : -(m*η) ≤ score v U := by
    rw [hs]
    calc
      -(m*η) = ∑ _i : Fin m, -η := by simp
      _ ≤ _ := sum_le_sum fun i _ => hlow _ (hB i)
  have hG : -(m:ℝ) ≤ score v U := by nlinarith
  by_cases hrep : Repairable A d m U k
  · exact Or.inl ⟨hG,Or.inr hrep⟩
  by_cases hC : C₀*m ≤ score v U
  · exact Or.inl ⟨hG,Or.inl hC⟩
  refine Or.inr ⟨?_,not_le.mp hC,hrep⟩
  have : ∃ i, R i ∉ A := by
    by_contra! hall
    exact hrep ⟨R,R,hR,fun i => ⟨hall i,hR.card i⟩,by simp⟩
  obtain ⟨i,hi⟩ := this
  have hi' := hhigh _ (hB i) hi
  have hrest : -(m*η) ≤ ∑ j ∈ univ.erase i, score v (R j) := by
    calc
      -(m*η) ≤ ∑ _j ∈ univ.erase i, -η := by
        rw [sum_const,nsmul_eq_mul]
        have : ((univ.erase i).card:ℝ) ≤ m := by
          exact_mod_cast (card_le_univ _).trans (Fintype.card_fin m).le
        nlinarith
      _ ≤ _ := sum_le_sum fun j _ => hlow _ (hB j)
  rw [hs,← add_sum_erase univ _ (mem_univ i)]
  linarith

/-- Targets reached with `k` exchanges leave at most `k` labels of `U` uncovered. -/
theorem uncovered_le {U : Row N} {R T : Fin m → Row N} (hR : RowPartition d m U R) :
    (U \ univ.biUnion T).card ≤ ∑ i, (R i \ T i).card := by
  classical
  refine (card_le_card ?_).trans card_biUnion_le
  intro z hz
  obtain ⟨hzU,hzT⟩ := mem_sdiff.mp hz
  rw [← hR.cover,mem_biUnion] at hzU
  obtain ⟨i,_,hi⟩ := hzU
  exact mem_biUnion.mpr ⟨i,mem_univ i,mem_sdiff.mpr
    ⟨hi,fun h => hzT (mem_biUnion.mpr ⟨i,mem_univ i,h⟩)⟩⟩

/-- Lemma 18.8, the deterministic part: the two top groups cannot both pass on a pool
and its complement. -/
theorem top_groups_exclusive {A : Family N} {v : Fin N → ℝ} (hv : ∑ x, v x = 0) {C₀ ε : ℝ}
    {a b k l : ℕ} (ha : 0 < a) (hb : 0 < b) (hba : (b:ℝ) < C₀*a) (hab : (a:ℝ) < C₀*b)
    (hkl : ((k+l:ℕ):ℝ) < ε*(a+b:ℕ))
    (hadm : ∀ X : Fin (a+b) → Row N, (∀ i, X i ∈ A ∧ (X i).card = d) →
      ε*(a+b:ℕ) ≤ ((univ \ univ.biUnion X).card:ℝ)) (U : Row N)
    (h : GroupPass A v C₀ d a k U) (h' : GroupPass A v C₀ d b l Uᶜ) : False := by
  classical
  have hs : score v U+score v Uᶜ = 0 := by
    unfold score; rw [sum_add_sum_compl,hv]
  rcases h.2 with h₁ | h₁
  · linarith [h'.1]
  · rcases h'.2 with h₂ | h₂
    · linarith [h.1]
    · obtain ⟨R,T,hR,hT,hk⟩ := h₁.union h₂ disjoint_compl_right
      have h₃ := hadm T hT
      have h₄ := (uncovered_le (T := T) hR).trans hk
      rw [union_compl] at h₄
      have h₅ : ((univ \ univ.biUnion T).card:ℝ) ≤ ((k+l:ℕ):ℝ) := by exact_mod_cast h₄
      linarith

end WindowHomogeneous
