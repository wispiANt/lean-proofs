module

public import FK.Layers
public import FK.Reassemble
public import FK.ShiftedUpper

@[expose] public section

open Finset UniformEMC
namespace FK

variable {n k b : ℕ}

private theorem no_pair_cover (hn : 2 ≤ n) {F : Finset (Finset (Fin n))}
    (hs : Shifted F) {X : Finset (Fin n)} (hx : X ∈ F) (d : Disjoint X (block n 2))
    {a b : Fin n} (ab : a ≠ b) (cov : ∀ Y ∈ F, a ∈ Y ∨ b ∈ Y) : False := by
  have move {i j : Fin n} (hi : i ∈ block n 2) (hj : j ∈ X) : i < j := by
    have iv : i.val < 2 := (mem_filter.mp hi).2
    have jv : ¬ j.val < 2 := fun h => disjoint_left.mp d hj (mem_filter.mpr ⟨mem_univ _,h⟩)
    omega
  have many : 1 < (block n 2).card := by rw [card_block hn]; decide
  have ax : a ∈ X := by
    by_contra ha
    obtain ⟨i,hi,ia⟩ := exists_mem_ne many a
    have bx := (cov X hx).resolve_left ha
    have := cov _ (hs X hx i b (move hi bx) bx (disjoint_right.mp d hi))
    simp [ia.symm,ha,(move hi bx).ne'] at this
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp many
  by_cases bx : b ∈ X
  · have Y := hs X hx i a (move hi ax) ax (disjoint_right.mp d hi)
    have Z := hs _ Y j b (move hj bx) (by simp [ab.symm,bx])
      (by simp [ij.symm,disjoint_right.mp d hj])
    have := cov _ Z
    simp [(move hi ax).ne',(move hj ax).ne',(move hj bx).ne'] at this
  · obtain ⟨l,hl,lb⟩ := exists_mem_ne many b
    have := cov _ (hs X hx l a (move hl ax) ax (disjoint_right.mp d hl))
    simp [lb.symm,bx,(move hl ax).ne'] at this

/-- Reassembly preserves size at a maximum. The resulting shifted family
cannot be extended further, so it already has a disjoint pair. -/
theorem maximal_shifted (hk : 2 ≤ k) (hn : 3*k ≤ n)
    {F : Finset (Finset (Fin n))} (h : Admissible k F) :
    ∃ G : Finset (Finset (Fin n)), F.card ≤ G.card ∧ Admissible k G ∧ Shifted G := by
  classical
  let S := (univ : Finset (Finset (Finset (Fin n)))).filter (Admissible k)
  have mem (A) : A ∈ S ↔ Admissible k A := by simp [S]
  obtain ⟨A,ha,maxA⟩ := exists_max_image S card ⟨F,(mem F).mpr h⟩
  obtain ⟨G,ag,hs,hu,ht,X,hx,d⟩ := reassemble hk hn ((mem A).mp ha)
  rcases extend_or_cover (by omega) (by omega) hu ht with ⟨B,sub,hb⟩|⟨a,b,ab,cov⟩
  · have eq := eq_of_subset_of_card_le sub ((maxA _ ((mem B).mpr hb)).trans ag)
    exact ⟨G,(maxA _ ((mem F).mpr h)).trans ag,eq.symm ▸ hb,hs⟩
  · exact (no_pair_cover (by omega) hs hx d ab cov).elim

theorem ShiftedUpper.le (h : ShiftedUpper n k b) (hk : 2 ≤ k) (hn : 3*k ≤ n)
    {F : Finset (Finset (Fin n))} (hf : Admissible k F) : F.card ≤ b := by
  obtain ⟨G,c,s,u,t,e⟩ := reassemble hk hn hf
  exact c.trans (h G s u t e)

theorem propagate_shifted (initial : ∀ k ≥ 3, ShiftedUpper (start k) k (hmSize (start k) k))
    (hk : 2 ≤ k) (hn : start k ≤ n) : HMUpper n k := by
  induction n generalizing k with
  | zero => unfold start at hn; split_ifs at hn <;> omega
  | succ m ih =>
    by_cases h₂ : k = 2
    · subst k
      change 8 ≤ m+1 at hn
      intro F h
      rw [hmSize_two (by omega)]
      exact (graph_upper h (by omega)).trans (max_le (by omega) le_rfl)
    have hk' : 3 ≤ k := by omega
    rcases hn.eq_or_lt with he|hl
    · rw [← he]
      exact fun _ h => (initial k hk').le hk
        (by unfold start; split_ifs <;> omega) h
    have h₁ : start (k-1) ≤ m := by
      unfold start at *
      split_ifs at * <;> omega
    have hm : 3*k ≤ m := by unfold start at hl; split_ifs at hl <;> omega
    intro F h
    obtain ⟨G,c,hg,s⟩ := maximal_shifted hk (by omega) h
    exact c.trans (shifted_step hk' hm (ih hk (by omega)) (ih (by omega) h₁) hg s)

/-- Count the missing sets according to whether they use zero or one of
the first five points. -/
theorem card_A_two (hk : 2 ≤ k) (hn : 5 ≤ n) :
    (A n k 2).card = n.choose k - ((n-5).choose k + 5 * (n-5).choose (k-1)) := by
  let B := block n 5
  let U := (univ : Finset (Fin n)).powersetCard k
  let D := Bᶜ.powersetCard (k-1)
  let L (a : Fin n) := D.image (insert a)
  have cb : B.card = 5 := card_block hn
  have cc : Bᶜ.card = n-5 := by rw [card_compl,Fintype.card_fin,cb]
  have hit (a : Fin n) (ha : a ∈ B) (X : Finset (Fin n)) (hx : X ∈ L a) :
      X.card = k ∧ X ∩ B = {a} := by
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨s,c⟩ := mem_powersetCard.mp hy
    have d := subset_compl_iff_disjoint_right.mp s
    rw [card_insert_of_notMem (disjoint_right.mp d ha),c]
    refine ⟨by omega,?_⟩
    ext x
    simp only [mem_inter,mem_insert,mem_singleton]
    exact ⟨fun h => h.1.resolve_right (disjoint_right.mp d h.2),by
      rintro rfl; exact ⟨Or.inl rfl,ha⟩⟩
  have eq : U \ A n k 2 = Bᶜ.powersetCard k ∪ B.biUnion L := by
    ext X
    change X ∈ U \ threshold k 2 B ↔ _
    simp only [U,mem_sdiff,mem_powersetCard,subset_univ,true_and,mem_threshold,
      mem_union,mem_biUnion,subset_compl_iff_disjoint_right]
    constructor
    · rintro ⟨c,neg⟩
      by_cases d : Disjoint X B
      · exact Or.inl ⟨d,c⟩
      have pos := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp d)
      have small : ¬ 2 ≤ (X ∩ B).card := fun l => neg ⟨c,l⟩
      obtain ⟨a,ha⟩ := card_eq_one.mp (show (X ∩ B).card = 1 by omega)
      obtain ⟨ax,ab⟩ := mem_inter.mp (show a ∈ X ∩ B by simp [ha])
      refine Or.inr ⟨a,ab,mem_image.mpr ⟨X.erase a,mem_powersetCard.mpr
        ⟨subset_compl_iff_disjoint_right.mpr ?_,by rw [card_erase_of_mem ax,c]⟩,insert_erase ax⟩⟩
      apply disjoint_left.mpr
      intro y hy yb
      obtain ⟨ne,yx⟩ := mem_erase.mp hy
      exact ne (mem_singleton.mp (ha ▸ (mem_inter.mpr ⟨yx,yb⟩ : y ∈ X ∩ B)))
    · rintro (⟨d,c⟩|⟨a,ha,hx⟩)
      · simp [c,disjoint_iff_inter_eq_empty.mp d]
      · obtain ⟨c,e⟩ := hit a ha X hx
        simp [c,e]
  have dj : Disjoint (Bᶜ.powersetCard k) (B.biUnion L) := by
    apply disjoint_left.mpr
    intro X hx hy
    obtain ⟨a,ha,hax⟩ := mem_biUnion.mp hy
    have d := subset_compl_iff_disjoint_right.mp (mem_powersetCard.mp hx).1
    have e := (hit a ha X hax).2
    simp [disjoint_iff_inter_eq_empty.mp d] at e
  have pw : (↑B : Set (Fin n)).PairwiseDisjoint L := by
    intro a ha b hb ne
    apply disjoint_left.mpr
    intro X hx hy
    exact ne (singleton_inj.mp ((hit a ha X hx).2.symm.trans (hit b hb X hy).2))
  have size : (B.biUnion L).card = 5 * (n-5).choose (k-1) := by
    rw [card_biUnion pw]
    have e : ∀ a ∈ B, (L a).card = (n-5).choose (k-1) := by
      intro a ha
      have miss : ∀ X ∈ D, a ∉ X := fun X hx =>
        disjoint_right.mp (subset_compl_iff_disjoint_right.mp (mem_powersetCard.mp hx).1) ha
      unfold L D
      rw [card_image_of_injOn,card_powersetCard,cc]
      intro X hx Y hy hxy
      simpa [erase_insert (miss X hx),erase_insert (miss Y hy)] using
        congrArg (fun T : Finset (Fin n) => T.erase a) hxy
    rw [sum_congr rfl e,sum_const,smul_eq_mul,cb]
  have sub : A n k 2 ⊆ U := filter_subset _ _
  have c := card_sdiff_of_subset sub
  rw [eq,card_union_of_disjoint dj,card_powersetCard,cc,size,
    show U.card = n.choose k by simp [U]] at c
  have le := card_le_card sub
  simp [U] at le
  omega

/-- Numerical extremal size. Above the diagonal the five-point family wins
strictly at (k,n) = (2,7), (3,10), (3,11), (4,13), (4,14), (5,16).
The branch starting at `start k` includes ties. -/
def sharpSize (n k : ℕ) :=
  if n < 3*k then n.choose k
  else if n = 3*k then (3*k-1).choose k
  else if n < start k then n.choose k - ((n-5).choose k + 5*(n-5).choose (k-1))
  else hmSize n k

theorem sharpSize_le_bound (hk : 2 ≤ k) (hn : 2*k ≤ n) :
    sharpSize n k ≤ bound n k := by
  unfold sharpSize
  split_ifs with hl he hs
  · exact (bound_below hk hn hl).ge
  · exact clique_le_bound hk (by omega)
  · rw [← card_A_two hk (by omega)]
    exact A_le_bound _ le_rfl hk
  · exact le_max_left _ _

/-- The nine numerical rows and the critical layers suffice for every rank
and every ground set admitting two disjoint edges. -/
theorem all_layers
    (s10 : ShiftedUpper 10 3 60)
    (s11 : ShiftedUpper 11 3 70)
    (s12 : ShiftedUpper 12 3 80)
    (s13 : ShiftedUpper 13 4 365)
    (s14 : ShiftedUpper 14 4 455)
    (s15 : ShiftedUpper 15 4 567)
    (s16 : ShiftedUpper 16 5 2256)
    (s17 : ShiftedUpper 17 5 2976)
    (s19 : ShiftedUpper 19 6 14295)
    (critical : ∀ r ≥ 7, ShiftedUpper (3*r+1) r (hmSize (3*r+1) r))
    {n k : ℕ} (hk : 2 ≤ k) (hn : 2*k ≤ n) :
    ∀ F : Finset (Finset (Fin n)), Admissible k F → F.card ≤ sharpSize n k := by
  intro F h
  unfold sharpSize
  split_ifs with hl he hs
  · rw [← bound_below hk hn hl]
    exact below hl h
  · exact EMC.diagonal_le he (by omega) h.uniform h.noThree
  · by_cases h₂ : k = 2
    · subst k
      change n < 8 at hs
      have : n = 7 := by omega
      subst n
      exact (graph_upper h (by decide)).trans (by decide)
    have hg : 3*k < n := by omega
    have cases : (n = 10 ∧ k = 3) ∨ (n = 11 ∧ k = 3) ∨ (n = 13 ∧ k = 4) ∨
        (n = 14 ∧ k = 4) ∨ (n = 16 ∧ k = 5) := by
      unfold start at hs
      split_ifs at hs <;> omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (s10.le hk hg.le h).trans (by decide +kernel)
    · exact (s11.le hk hg.le h).trans (by decide +kernel)
    · exact (s13.le hk hg.le h).trans (by decide +kernel)
    · exact (s14.le hk hg.le h).trans (by decide +kernel)
    · exact (s16.le hk hg.le h).trans (by decide +kernel)
  have initial : ∀ r ≥ 3, ShiftedUpper (start r) r (hmSize (start r) r) := by
    intro r hr
    by_cases large : 7 ≤ r
    · rw [show start r = 3*r+1 by unfold start; split_ifs <;> omega]
      exact critical r large
    interval_cases r
    · rw [show hmSize (start 3) 3 = 80 by decide +kernel]
      exact s12
    · rw [show hmSize (start 4) 4 = 567 by decide +kernel]
      exact s15
    · rw [show hmSize (start 5) 5 = 2976 by decide +kernel]
      exact s17
    · rw [show hmSize (start 6) 6 = 14295 by decide +kernel]
      exact s19
  exact propagate_shifted initial hk (by omega) F h

end FK
