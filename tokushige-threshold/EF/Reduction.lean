module

public import EF.Canonical

@[expose] public section

/-! Reduction to nonempty downsets at or above the candidate maximum. -/
open Finset
namespace EF
variable {r n t : ℕ}

theorem M_pos (r n t : ℕ) : 0 < M r n t := by
  have h : score (1 : ℕ) r n t (n-t) ≤ M r n t :=
    le_sup (f := score (1 : ℕ) r n t) (mem_range.mpr (Nat.lt_succ_self _))
  apply lt_of_lt_of_le _ h
  simp [score,S]

theorem down_contains (F : Family n) : F ⊆ down F :=
  fun X hx => mem_down.mpr ⟨X,hx,Subset.rfl⟩

theorem down_closed (F : Family n) : Downward (down F) := by
  intro X hx Y hy
  obtain ⟨Z,hz,hs⟩ := mem_down.mp hx
  exact mem_down.mpr ⟨Z,hz,hy.trans hs⟩

/-- The common-block cover goal for competing downsets. The definition does not
require balanced caps or a maximizing block size. -/
def CoverGoal (r n t : ℕ) : Prop :=
  ∀ G : Fin r → Family n, UnionBound (n-t) G →
    (∀ i, (G i).Nonempty) → (∀ i, Downward (G i)) →
    M r n t ≤ (∏ i, (G i).card) →
    ∃ l ≤ n-t, ∃ C : PointSet n, C.card = n-l ∧ ∃ a : Fin r → ℕ,
      (∑ i, a i) = n-t-l ∧ ∀ i, G i ⊆ ball C (a i)

def ProductAt (r n t : ℕ) : Prop :=
    (∃ F : Fin r → Family n, Cross t F ∧ (∏ i, (F i).card) = M r n t) ∧
    ∀ F : Fin r → Family n, Cross t F →
      (∏ i, (F i).card) ≤ M r n t ∧
      ((∏ i, (F i).card) = M r n t ↔
        ∃ l ≤ n-t, score (1 : ℕ) r n t l = M r n t ∧ Block t l F)

theorem product_at_of_cover (hr : 3 ≤ r) (htn : t ≤ n) (hc : CoverGoal r n t) :
    ProductAt r n t := by
  have hr' : 0 < r := by omega
  refine ⟨attainment hr' htn,?_⟩
  intro F h
  suffices key : M r n t ≤ (∏ i, (F i).card) →
      (∏ i, (F i).card) ≤ M r n t ∧
      ∃ l ≤ n-t, score (1 : ℕ) r n t l = M r n t ∧ Block t l F by
    refine ⟨le_of_not_gt fun hh => hh.not_ge (key hh.le).1,fun he => (key he.ge).2,?_⟩
    rintro ⟨l,hl,he,hb⟩
    exact (hb.card hr' (by omega)).trans he
  intro hbig
  let G := fun i => down (dual (F i))
  have hg : UnionBound (n-t) G := ((cross_iff htn F).mp h).downward
  have hge : M r n t ≤ ∏ i, (G i).card := hbig.trans
    (prod_le_prod fun i _ => by simpa [G] using card_le_card (down_contains (dual (F i))))
  have hn (i) : (G i).Nonempty := card_pos.mp (Nat.pos_of_ne_zero
    (prod_ne_zero_iff.mp ((M_pos _ _ _).trans_le hge).ne' i (mem_univ _)))
  obtain ⟨l,hl,C,hC,a,ha,hsub⟩ := hc G hg hn (fun _ => down_closed _) hge
  obtain ⟨hle,he⟩ := covered (F := F) hr' hl hC a ha
    (fun i => (down_contains _).trans (hsub i))
  exact ⟨hle,l,hl,he (hle.antisymm hbig)⟩

theorem product_of_cover (hc : ∀ r n t, 3 ≤ r → 1 ≤ t → t ≤ n → CoverGoal r n t) :
    ProductTheorem :=
  fun r n t hr ht htn => product_at_of_cover hr htn (hc r n t hr ht htn)

theorem cover_zero (r n : ℕ) : CoverGoal r n n := by
  intro G hg hn _ _
  refine ⟨0,by simp,univ,by simp,fun _ => 0,by simp,?_⟩
  intro i A ha
  choose X hx using hn
  have hh := hg (Function.update X i A) (fun j => by
    by_cases he : j = i
    · subst j; simpa using ha
    simpa [he] using hx j)
  have sub : A ⊆ univ.biUnion (Function.update X i A) := by
    intro x h
    exact mem_biUnion.mpr ⟨i,mem_univ _,by simpa using h⟩
  apply mem_ball.mpr
  rw [inter_univ]
  exact (card_le_card sub).trans (by simpa using hh)
end EF
