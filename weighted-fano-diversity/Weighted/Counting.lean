module

public import Weighted.Prefix
public import Weighted.Reduction

@[expose] public section
open Finset
namespace Weighted
variable {n k r t : ℕ} {C : ℝ} {F G : Family n} {U V T : PointSet n}

structure Large (k r : ℕ) (U : PointSet n) (F : Family n) : Prop where
  sized : OnLayer U r F
  rank : r ≤ k
  room : #U + (k-r) ≤ n
  big : 500 * B n k ≤ #F
  main : r = k → 10^12 * B n k ≤ #F

lemma Large.extensions (h : Large k r U F) {T : PointSet n} :
    #(F.filter fun X => T ⊆ X) ≤ extCount n k (#T+(k-r)) := by
  let G := F.filter fun X => T ⊆ X
  rcases eq_empty_or_nonempty G with e|⟨W,hw⟩
  · change #G ≤ _
    simp [e]
  obtain ⟨w,tw⟩ := mem_filter.mp hw
  have s := tw.trans (h.sized _ w).1
  have l := (card_le_card tw).trans (h.sized _ w).2.le
  have e : ∀ X ∈ G, T ∪ (X \ T) = X := fun X hx =>
    union_sdiff_of_subset (mem_filter.mp hx).2
  have a : #G ≤ #((U \ T).powersetCard (r-#T)) := by
    apply card_le_card_of_injOn (fun X => X \ T)
    · intro X hx
      obtain ⟨x,t⟩ := mem_filter.mp hx
      obtain ⟨u,v⟩ := h.sized _ x
      exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff u Subset.rfl,by
        rw [card_sdiff_of_subset t,v]⟩
    intro X x Y y eq
    exact (e X x).symm.trans ((congrArg (T ∪ ·) eq).trans (e Y y))
  rw [card_powersetCard,card_sdiff_of_subset s] at a
  have := h.rank
  have := h.room
  have := card_le_card s
  rw [extCount,ite_eq_left (by omega : #T+(k-r) ≤ k),show k-(#T+(k-r))=r-#T by omega]
  exact a.trans (Nat.choose_le_choose _ (by omega))

def rich (F : Family n) (T : PointSet n) (t : ℕ) :=
  F.filter fun X => t ≤ #(T ∩ X)

lemma Large.rich_bound (h : Large k r U F) (T : PointSet n) (t : ℕ) :
    #(rich F T t) ≤ (#T).choose t * extCount n k (t+(k-r)) := by
  let f := fun Y : PointSet n => F.filter fun X => Y ⊆ X
  have sub : rich F T t ⊆ (T.powersetCard t).biUnion f := by
    intro X hx
    obtain ⟨x,m⟩ := mem_filter.mp hx
    obtain ⟨Y,y,c⟩ := exists_subset_card_eq m
    exact mem_biUnion.mpr ⟨Y,mem_powersetCard.mpr ⟨y.trans inter_subset_left,c⟩,
      mem_filter.mpr ⟨x,y.trans inter_subset_right⟩⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  rw [← card_powersetCard,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro Y y
  rw [← (mem_powersetCard.mp y).2]
  exact h.extensions

def high (F : Family n) := univ.filter fun i => #F < 20 * deg F i

lemma Large.high_bound (p : Scale n k C) (h : Large k r U F) : #(high F) < 100 := by
  by_contra! b
  obtain ⟨S,s,e⟩ := exists_subset_card_eq b
  have low : #S * #F ≤ 20 * ∑ X ∈ F, #(S ∩ X) := by
    rw [← incidences,mul_sum,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => (mem_filter.mp (s hi)).2.le
  have up : ∑ X ∈ F, #(S ∩ X) ≤ 4*#F + 100*#(rich F S 5) := by
    rw [rich,card_filter,card_eq_sum_ones F,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro X _
    have := card_le_card (inter_subset_left : S ∩ X ⊆ S)
    split_ifs <;> omega
  have v := h.rich_bound S 5
  rw [e] at low v
  have u : #(rich F S 5) ≤ 100^5 * extCount n k 5 :=
    v.trans (Nat.mul_le_mul (Nat.choose_le_pow _ _) (mono_ext
      (by have := p.room; omega : k ≤ n) (by omega)))
  have q : 10^16*extCount n k 5 ≤ B n k := p.decay 4
  have := p.posB
  have := h.big
  omega

lemma Large.fours (p : Scale n k C) (h : Large k r U F) (ht : #T ≤ 207) :
    4 * #(rich F T 4) < #F := by
  have v := h.rich_bound T 4
  have l := (Nat.choose_le_pow (#T) 4).trans (Nat.pow_le_pow_left ht 4)
  have := p.posB
  by_cases e : r = k
  · rw [e,Nat.sub_self,Nat.add_zero] at v
    have u : #(rich F T 4) ≤ 207^4 * B n k := v.trans (Nat.mul_le_mul_right _ l)
    have := h.main e
    omega
  have := h.rank
  have b := h.big
  have u : #(rich F T 4) ≤ 207^4 * extCount n k 5 :=
    v.trans (Nat.mul_le_mul l (mono_ext (by have := p.room; omega : k ≤ n) (by omega)))
  have q : 10^16*extCount n k 5 ≤ B n k := p.decay 4
  omega

open scoped Classical in
noncomputable def crowded (F : Family n) (V : PointSet n) (t : ℕ) :=
  F.filter fun X => ∃ j, t ≤ j ∧ j ≤ #(first V (2*j) ∩ X)

lemma Large.crowd_bound (p : Scale n k C) (h : Large k r U F) (V : PointSet n) (t : ℕ) :
    #(crowded F V t) ≤ 2 * 4^t * extCount n k t := by
  classical
  induction hw : k+1-t using Nat.strong_induction_on generalizing t with
  | _ w ih =>
    subst w
    by_cases e : k < t
    · have emp : crowded F V t = ∅ := by
        apply filter_false_of_mem
        rintro X hx ⟨j,tj,b⟩
        have := b.trans (card_le_card inter_subset_right)
        have := (h.sized X hx).2
        have := h.rank
        omega
      simp [emp]
    have sub : crowded F V t ⊆ rich F (first V (2*t)) t ∪ crowded F V (t+1) := by
      intro X hx
      obtain ⟨x,j,l,m⟩ := mem_filter.mp hx
      rcases l.eq_or_lt with rfl|u
      · exact mem_union_left _ (mem_filter.mpr ⟨x,m⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨x,j,u,m⟩)
    have a : #(rich F (first V (2*t)) t) ≤ 4^t * extCount n k t := by
      apply (h.rich_bound _ _).trans
      apply Nat.mul_le_mul _ (mono_ext (by have := p.room; omega : k ≤ n) (by omega))
      apply (Nat.choose_le_two_pow _ _).trans
      simpa only [pow_mul,show (2:ℕ)^2=4 by decide] using
        Nat.pow_le_pow_right (by decide : 0 < 2) (first_le V (2*t))
    have l := ih _ (show k+1-(t+1) < k+1-t by omega) (t+1) rfl
    rw [pow_succ] at l
    have b := Nat.mul_le_mul_left (4^t) (p.decay t)
    apply ((card_le_card sub).trans (card_union_le _ _)).trans
    nlinarith
end Weighted
