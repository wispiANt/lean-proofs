module

public import FK.Bound
import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

/-! The sharp upper bound when deleting one edge leaves a two-point cover. -/

open Finset
namespace FK

variable {n k : ℕ} {a b : Fin n} {F : Finset (Finset (Fin n))}

/-- Double-count disjoint pairs between the complement of L and R.
Every vertex on the left has full degree. -/
private theorem missing_sum {S : Finset (Fin n)} {L R : Finset (Finset (Fin n))}
    (hs : 2*k ≤ S.card) (hl : L ⊆ S.powersetCard k) (hr : R ⊆ S.powersetCard k)
    (h : ∀ X ∈ S.powersetCard k, ∀ Y ∈ S.powersetCard k, Disjoint X Y → X ∈ L ∨ Y ∈ R) :
    (S.powersetCard k).card ≤ L.card + R.card := by
  let D := (S.card - k).choose k
  have deg {X : Finset (Fin n)} (hx : X ∈ S.powersetCard k) :
      ((S \ X).powersetCard k).card = D := by
    obtain ⟨s, c⟩ := mem_powersetCard.mp hx
    rw [card_powersetCard, card_sdiff_of_subset s, c]
  have count : (S.powersetCard k \ L).card * D ≤ R.card * D := by
    apply card_mul_le_card_mul Disjoint
    · intro X hx
      obtain ⟨xs, xl⟩ := mem_sdiff.mp hx
      rw [← deg xs]
      apply card_le_card
      intro Y hy
      obtain ⟨s, c⟩ := mem_powersetCard.mp hy
      obtain ⟨sy, d⟩ := subset_sdiff.mp s
      exact mem_filter.mpr ⟨(h X xs Y (mem_powersetCard.mpr ⟨sy,c⟩) d.symm).resolve_left xl,
        d.symm⟩
    · intro Y hy
      rw [← deg (hr hy)]
      apply card_le_card
      intro X hx
      obtain ⟨m, d⟩ := mem_filter.mp hx
      obtain ⟨s, c⟩ := mem_powersetCard.mp (mem_sdiff.mp m).1
      exact mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨s,d⟩, c⟩
  have := Nat.le_of_mul_le_mul_right count (Nat.choose_pos (by omega))
  rw [card_sdiff_of_subset hl] at this
  omega

private theorem pairCovered_add {B : Finset (Fin n)}
    (hk : 1 ≤ k) (hn : 2*(k-1) ≤ n-2-B.card) (hu : ∀ X ∈ F, X.card = k)
    (hab : a ≠ b) (ha : a ∉ B) (hb : b ∉ B) (cov : ∀ X ∈ F, a ∈ X ∨ b ∈ X)
    (cross : ∀ U ∈ F, ∀ V ∈ F, Disjoint U B → Disjoint V B → ¬ Disjoint U V) :
    F.card + (n-2-B.card).choose (k-1) ≤ n.choose k - (n-2).choose k := by
  let S := (insert a (insert b B))ᶜ
  have cs : S.card = n - 2 - B.card := by
    unfold S
    rw [card_compl, Fintype.card_fin, card_insert_of_notMem (by simp [hab, ha]),
      card_insert_of_notMem hb]
    omega
  let U := S.powersetCard (k-1)
  have away {X} (hx : X ∈ U) : a ∉ X ∧ b ∉ X ∧ Disjoint X B := by
    have d := subset_compl_iff_disjoint_right.mp (mem_powersetCard.mp hx).1
    simpa only [disjoint_insert_right] using d
  let miss (x : Fin n) := U.filter fun X => insert x X ∉ F
  have lower : U.card ≤ (miss a).card + (miss b).card := by
    apply missing_sum (by omega) (filter_subset _ _) (filter_subset _ _)
    intro X hx Y hy d
    by_cases ax : insert a X ∈ F
    · refine Or.inr (mem_filter.mpr ⟨hy, fun by' => ?_⟩)
      obtain ⟨_,bx,dx⟩ := away hx
      obtain ⟨ay,_,dy⟩ := away hy
      apply cross _ ax _ by' (disjoint_insert_left.mpr ⟨ha,dx⟩)
        (disjoint_insert_left.mpr ⟨hb,dy⟩)
      simp [disjoint_insert_left, disjoint_insert_right, hab.symm, ay, bx, d]
    · exact Or.inl (mem_filter.mpr ⟨hx,ax⟩)
  let star := (univ : Finset (Fin n)).powersetCard k \ ({a,b} : Finset (Fin n))ᶜ.powersetCard k
  have ms {X} : X ∈ star ↔ X.card = k ∧ (a ∈ X ∨ b ∈ X) := by
    simp only [star, mem_sdiff, mem_powersetCard, subset_univ, subset_compl_iff_disjoint_right,
      disjoint_insert_right, disjoint_singleton_right]
    tauto
  have cstar : star.card = n.choose k - (n - 2).choose k := by
    unfold star
    rw [card_sdiff_of_subset, card_powersetCard, card_powersetCard, card_compl, card_pair hab,
      card_univ, Fintype.card_fin]
    intro X hx
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hx).2⟩
  let M (x : Fin n) := (miss x).image (insert x)
  have aux (x : Fin n) (e : x = a ∨ x = b) :
      (M x).card = (miss x).card ∧ M x ⊆ star \ F := by
    have absent {X} (hx : X ∈ miss x) : x ∉ X := by
      have q := away (mem_filter.mp hx).1
      rcases e with rfl | rfl
      · exact q.1
      · exact q.2.1
    constructor
    · apply card_image_iff.mpr
      intro X hx Y hy eq
      simpa only [erase_insert (absent hx), erase_insert (absent hy)] using
        congrArg (fun T : Finset (Fin n) => T.erase x) eq
    · intro Y hy
      obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
      refine mem_sdiff.mpr ⟨ms.mpr ⟨?_,?_⟩, (mem_filter.mp hx).2⟩
      · rw [card_insert_of_notMem (absent hx), (mem_powersetCard.mp (mem_filter.mp hx).1).2]
        omega
      · rcases e with rfl | rfl <;> simp
  obtain ⟨ca,sa⟩ := aux a (.inl rfl)
  obtain ⟨cc,sb⟩ := aux b (.inr rfl)
  have dis : Disjoint (M a) (M b) := by
    apply disjoint_left.mpr
    intro Z za zb
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp zb
    obtain ⟨X,_,eq⟩ := mem_image.mp za
    have am : a ∈ insert b Y := eq ▸ mem_insert_self _ _
    exact (away (mem_filter.mp hy).1).1 ((mem_insert.mp am).resolve_left hab)
  have miss_le := card_le_card (union_subset sa sb)
  rw [card_union_of_disjoint dis,ca,cc] at miss_le
  have sub : F ∪ (star \ F) ⊆ star :=
    union_subset (fun X hx => ms.mpr ⟨hu X hx,cov X hx⟩) sdiff_subset
  have total := card_le_card sub
  rw [card_union_of_disjoint (disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx)] at total
  unfold U at lower
  rw [card_powersetCard,cs] at lower
  omega

/-- A two-point cover and an intersecting restriction outside Y force a deficit
in the union of the two stars. -/
theorem pairCovered {r : ℕ} {Y : Finset (Fin n)}
    (hr : 1 ≤ r) (hn : 2*(r-1) ≤ n-2-Y.card) (hu : ∀ X ∈ F, X.card = r)
    (hab : a ≠ b) (ha : a ∉ Y) (hb : b ∉ Y) (cov : ∀ X ∈ F, a ∈ X ∨ b ∈ X)
    (cross : ∀ U ∈ F, ∀ V ∈ F, Disjoint U Y → Disjoint V Y → ¬ Disjoint U V) :
    F.card ≤ n.choose r - (n-2).choose r - (n-2-Y.card).choose (r-1) := by
  have := pairCovered_add hr hn hu hab ha hb cov cross
  omega

/-- If exactly one member avoids a given pair, the Hilton–Milner bound holds. -/
theorem oneOutside (hk : 2 ≤ k) (hn : 3*k ≤ n) (h : Admissible k F) (hab : a ≠ b)
    (hout : (F.filter fun X => Disjoint X ({a,b} : Finset (Fin n))).card = 1) :
    F.card ≤ hmSize n k := by
  obtain ⟨B, hB⟩ := card_eq_one.mp hout
  obtain ⟨bf, db⟩ := mem_filter.mp (show B ∈ F.filter (fun X => Disjoint X ({a,b} :
    Finset (Fin n))) by rw [hB]; simp)
  have cb := h.uniform B bf
  obtain ⟨ha,hb⟩ := (show a ∉ B ∧ b ∉ B by simpa [disjoint_insert_right] using db)
  have cov : ∀ X ∈ F.erase B, a ∈ X ∨ b ∈ X := by
    intro X hx
    obtain ⟨ne,xf⟩ := mem_erase.mp hx
    by_contra! d
    have m : X ∈ F.filter (fun Z => Disjoint Z ({a,b} : Finset (Fin n))) :=
      mem_filter.mpr ⟨xf, by simp [disjoint_insert_right,d.1,d.2]⟩
    rw [hB,mem_singleton] at m
    exact ne m
  have deficit := pairCovered_add (by omega : 1 ≤ k) (by omega : 2*(k-1) ≤ n-2-B.card)
    (fun X hx => h.uniform X (mem_of_mem_erase hx)) hab ha hb cov
    (fun U hu V hv du dv d => h.noThree ⟨U,mem_of_mem_erase hu,V,mem_of_mem_erase hv,B,bf,d,du,dv⟩)
  rw [card_erase_of_mem bf,cb] at deficit
  unfold hmSize
  omega

end FK
