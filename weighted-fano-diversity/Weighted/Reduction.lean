module

public import Weighted.Recovery

@[expose] public section
open Finset
namespace Weighted
variable {n k : ℕ} {C : ℝ} {H F G : Family n} {S : PointSet n}

lemma sum_bound {α β : Type} [DecidableEq β] {I : Finset α} {f : α → Finset β}
    {r b : ℕ} (h : ∀ i ∈ I, r * #(f i) ≤ b) : r * #(I.biUnion f) ≤ #I * b := by
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
  rw [mul_sum,← smul_eq_mul,← sum_const]
  exact sum_le_sum h

lemma contained_count (size : ∀ X ∈ F, #X = k) {r : ℕ} (s : ∀ T ∈ H, #T = r)
    (h : ∀ X ∈ F, Contains H X) : #F ≤ #H * extCount n k r := by
  let f := fun T : PointSet n => F.filter fun X => T ⊆ X
  have sub : F ⊆ H.biUnion f := by
    intro X hx
    obtain ⟨T,t,u⟩ := h X hx
    exact mem_biUnion.mpr ⟨T,t,mem_filter.mpr ⟨hx,u⟩⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro T t
  rw [← s T t]
  exact extension_bound (fun _ m => size _ (mem_filter.mp m).1) (fun _ m => (mem_filter.mp m).2)

lemma inc_bound (sub : G ⊆ F) (S : PointSet n) :
    ∑ X ∈ G, #(S ∩ X) ≤ #S * delta F := by
  rw [← incidences]
  apply le_trans _ (degree_sum F S)
  exact sum_le_sum fun i _ => card_le_card (filter_subset_filter _ sub)

lemma three_inc (h : TripleSystem H) (s : supp H ⊆ S) :
    3 * #F ≤ #S * delta F + 3 * #(residue F H) := by
  classical
  apply le_trans _ (Nat.add_le_add_right (inc_bound (Subset.rfl : F ⊆ F) S) _)
  rw [residue,card_filter,card_eq_sum_ones F,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro X hx
  split
  · omega
  next m =>
    obtain ⟨T,t,u⟩ := not_not.mp m
    have l := card_le_card (subset_inter ((in_supp t).trans s) u)
    rw [h.size _ t] at l
    omega

structure Approx (n k : ℕ) (F H : Family n) : Prop where
  cross : Cross H H
  size : ∀ T ∈ H, #T ≤ 3
  heavy : ∀ T ∈ H, #T = 3 → 10*B n k ≤ #(F.filter fun X => T ⊆ X)
  small : #(residue F H) ≤ 10^12 * B n k

lemma six_numeric (p : Scale n k C) {g l d e : ℝ}
    (dg : 3*g ≤ 6*d) (dl : 4*g ≤ 6*d+l) (dn : 0 ≤ d)
    (err : e ≤ (10:ℝ)^12 * B n k)
    (cases : l ≤ 9*((A n k : ℝ) + D n k) ∨
      l ≤ 10*((A n k : ℝ) + D n k) ∧ 100*e ≤ D n k) :
    g+e-C*d < target n k C := by
  have lo := p.lo
  have hi := p.hi
  have tiny : (10:ℝ)^16 * B n k ≤ A n k := by exact_mod_cast p.tiny
  have b : (0:ℝ) < B n k := by exact_mod_cast p.posB
  have db : (D n k : ℝ) ≤ B n k := by exact_mod_cast p.DB
  have bd : (B n k : ℝ) ≤ 2*D n k := by exact_mod_cast p.BD
  have a : (0:ℝ) < A n k := by linarith
  unfold target
  have q := mul_nonneg (le_max_left (0:ℝ) (28-16*C)) (Nat.cast_nonneg (α := ℝ) (D n k))
  by_cases c : 2 ≤ C
  · nlinarith [p.error]
  have top : g - C*d ≤ (1-C/2)*l := by
    have u : 0 ≤ 1-C/2 := by linarith
    have v : 0 ≤ 2*C-3 := by linarith
    linear_combination (1-C/2)*dl + ((2*C-3)/3)*dg
  have f := show 0 ≤ 1-C/2 by linarith
  rcases cases with sm|⟨sm,y⟩
  · have h := mul_le_mul_of_nonneg_left sm f
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) a.le,
      mul_nonneg (sub_nonneg.mpr lo) (Nat.cast_nonneg (α := ℝ) (D n k))]
  have h := mul_le_mul_of_nonneg_left sm f
  have v := mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) (28-16*C))
    (Nat.cast_nonneg (α := ℝ) (D n k))
  nlinarith [mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ 2*(A n k : ℝ)-11*D n k by linarith)]

lemma exclude_six (p : Scale n k C) (size : ∀ X ∈ F, #X = k) (meet : Cross F F)
    (app : Approx n k F H) (h : TripleSystem H) (s : supp H ⊆ S) (sz : #S = 6) :
    score C F < target n k C := by
  let L := layer k S H
  let G := F.filter fun X => X ∈ L ∨ 4 ≤ #(X ∩ S)
  let E := F \ G
  have sub : G ⊆ F := filter_subset _ _
  have hl : OnLayer S 3 H := fun T ht => ⟨(in_supp ht).trans s,h.size _ ht⟩
  have eq : #L = #H * (A n k + D n k) := by
    have := p.room
    have := p.rank
    have l := Nat.choose_succ_succ (n-7) (k-4)
    simp only [Nat.succ_eq_add_one,show n-7+1=n-6 by omega,show k-4+1=k-3 by omega] at l
    rw [show L = _ from rfl,layer_count hl (by omega : 3 ≤ k),sz,l,A,D,ite_eq_left p.rank,add_comm]
  have tr : ∀ X ∈ G, #(X ∩ S) = 3 ∧ X ∈ L ∨ 4 ≤ #(X ∩ S) := by
    intro X hx
    exact (mem_filter.mp hx).2.imp_left fun t => ⟨h.size _ (mem_layer.mp t).2,t⟩
  have u := inc_bound sub S
  rw [sz] at u
  have f : 3 * #G ≤ 6*delta F := by
    apply le_trans _ u
    rw [card_eq_sum_ones G,mul_sum]
    apply sum_le_sum
    intro X hx
    rw [inter_comm]; have := tr _ hx; omega
  have g : 4 * #G ≤ 6*delta F + #L := by
    apply le_trans _ (Nat.add_le_add u (card_le_card (inter_subset_right : G ∩ L ⊆ L)))
    rw [show G ∩ L = G.filter (· ∈ L) by ext; simp,card_filter (fun x => x ∈ L) G,card_eq_sum_ones G,
      mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro X hx
    rw [inter_comm]; have := tr _ hx; split_ifs <;> grind
  have miss : ∀ X ∈ E, X ∈ F ∧ X ∩ S ∉ H ∧ #(X ∩ S) ≤ 3 := by
    intro X hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    simp only [G,L,mem_filter,a,mem_layer,size _ a,true_and,not_or,not_le] at b
    exact ⟨a,b.1,by omega⟩
  have e : #E ≤ 10^12 * B n k := by
    apply le_trans _ app.small
    apply card_le_card
    intro X hx
    obtain ⟨a,b,c⟩ := miss X hx
    refine mem_residue.mpr ⟨a,?_⟩
    rintro ⟨T,t,z⟩
    exact b ((eq_of_subset_of_card_le (subset_inter z (hl _ t).1)
      (c.trans (h.size _ t).ge)) ▸ t)
  have sum : #F = #G + #E := by unfold E; rw [add_comm,card_sdiff_add_card_eq_card sub]
  rw [score,sum,Nat.cast_add]
  apply six_numeric p (by exact_mod_cast f) (l := #L) (by exact_mod_cast g)
    (by positivity) (by exact_mod_cast e)
  obtain ⟨b,o⟩ := six_bound h sz s
  by_cases full : #H = 10
  · right
    constructor
    · exact_mod_cast (by rw [eq,full] : #L ≤ 10*(A n k+D n k))
    let bad := fun T => sectionAt F T ∅
    have es : E ⊆ H.biUnion bad := by
      intro X hx
      obtain ⟨a,m,r⟩ := miss X hx
      obtain ⟨T,z,v,d⟩ := exists_subsuperset_card_eq (inter_subset_right : X ∩ S ⊆ S) r
        (by omega : 3 ≤ #S)
      have dis : ∃ U ∈ H, Disjoint X U := by
        by_cases t : T ∈ H
        · by_cases l : #(X ∩ S) = 3
          · exact (m ((eq_of_subset_of_card_le z (by omega)).symm ▸ t)).elim
          obtain ⟨i,j,ij⟩ : ∃ i j, ∀ a ∈ X ∩ S, a = i ∨ a = j := by
            obtain ⟨V,y,_,c⟩ := exists_subsuperset_card_eq (inter_subset_right : X ∩ S ⊆ S)
              (by omega : #(X ∩ S) ≤ 2) (by omega)
            obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp c
            exact ⟨i,j,fun a ha => by simpa using y ha⟩
          obtain ⟨U,u,iu,ju⟩ := h.miss i j
          exact ⟨U,u,disjoint_left.mpr fun a ax au => by
            have := ij a (mem_inter.mpr ⟨ax,(hl _ u).1 au⟩); grind⟩
        have t' := not_not.mp (mt (o full T (mem_powersetCard.mpr ⟨v,d⟩)).mpr t)
        exact ⟨_,t',disjoint_left.mpr fun i ix iu => (mem_sdiff.mp iu).2
          (z (mem_inter.mpr ⟨ix,(mem_sdiff.mp iu).1⟩))⟩
      obtain ⟨U,u,d⟩ := dis
      exact mem_biUnion.mpr ⟨_,u,mem_filter.mpr ⟨a,disjoint_iff_inter_eq_empty.mp d⟩⟩
    have q := sum_bound (f := bad) (I := H) (fun T t =>
      heavy_avoid p size meet (h.size _ t) (app.heavy _ t (h.size _ t)))
    have := card_le_card es
    rw [full] at q
    have := p.BD
    exact_mod_cast (show 100 * #E ≤ D n k by omega)
  left
  exact_mod_cast (show #L ≤ 9 * (A n k + D n k) by
    rw [eq]; exact Nat.mul_le_mul_right _ (by omega))
end Weighted
