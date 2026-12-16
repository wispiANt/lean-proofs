module

public import Weighted.Shadow
public import Weighted.Scale

@[expose] public section
open Finset
namespace Weighted
variable {n k b : ℕ} {C : ℝ} {U : PointSet n} {F M : Family n}

lemma shadow_one (h : OnLayer U b F) (ne : F.Nonempty) {r : ℕ}
    (miss : ∀ X ∈ F, ∀ Y : PointSet n, Y ⊆ U → #Y = r → Disjoint X Y → Y ∈ M) :
    (#U-b).choose r ≤ #M := by
  obtain ⟨X,x⟩ := ne
  obtain ⟨s,t⟩ := h X x
  rw [← t,← card_sdiff_of_subset s,← card_powersetCard]
  apply card_le_card
  intro Y y
  obtain ⟨a,d⟩ := mem_powersetCard.mp y
  exact miss X x Y (a.trans sdiff_subset) d (disjoint_left.mpr
    fun _ i j => (mem_sdiff.mp (a j)).2 i)

lemma choose_up {r s t : ℕ} (l : r ≤ s) (u : 2*s ≤ t) :
    t.choose r ≤ t.choose s := by
  induction s,l using Nat.le_induction with
  | base => exact le_rfl
  | succ s _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma choose_gap {a t j : ℕ} (l : j+2 ≤ a) (u : 4*a ≤ t) :
    t.choose j ≤ (t-1).choose (a-1) := by
  have b := choose_up (by omega : j ≤ a-2) (by omega : 2*(a-2) ≤ t)
  have h : t.choose (a-2) ≤ 2 * (t-1).choose (a-2) := by
    by_cases e : a = 2
    · simp [e]
    have eq := Nat.choose_succ_succ (t-1) (a-3)
    simp only [Nat.succ_eq_add_one,show t-1+1=t by omega,show a-3+1=a-2 by omega] at eq
    have := choose_up (by omega : a-3 ≤ a-2) (by omega : 2*(a-2) ≤ t-1)
    omega
  apply b.trans (h.trans _)
  have e := Nat.choose_succ_right_eq (t-1) (a-2)
  rw [show a-2+1=a-1 by omega] at e
  apply Nat.le_of_mul_le_mul_right _ (show 0 < a-1 by omega)
  rw [e,mul_assoc,mul_left_comm]
  exact Nat.mul_le_mul_left _ (by omega)

/-- Strict integer KK, with positive shadow rank k-3. The first crossing of
the binomial budget avoids a real-valued version of Lovász's theorem. -/
lemma shadow_rate (p : Scale n k C) (hu : n-7 ≤ #U) (hb : b ≤ k)
    (h : OnLayer U b F)
    (miss : ∀ X ∈ F, ∀ Y : PointSet n, Y ⊆ U → #Y = k-3 → Disjoint X Y → Y ∈ M)
    (small : #M < (#U-5).choose (k-3)) : #F * n ≤ 2 * k * #M := by
  classical
  rcases eq_empty_or_nonempty F with e|ne
  · simp [e]
  have := p.rank
  have := p.room
  have one := shadow_one h ne miss
  have ex : ∃ t, #M < Nat.choose t (k-3) := ⟨_,small⟩
  let t := Nat.find ex
  have lt : #M < t.choose (k-3) := Nat.find_spec ex
  have top : t ≤ #U-5 := Nat.find_min' ex small
  have low : #U-b < t := by
    by_contra! e
    exact lt.not_ge ((Nat.choose_le_choose _ e).trans one)
  have prev : (t-1).choose (k-3) ≤ #M := le_of_not_gt
    (Nat.find_min ex (show t-1 < t by omega))
  have l := few_of_missing_shadow (fun X hx => (h X hx).1) (fun X hx => (h X hx).2)
    (by omega : k-3 ≤ #U-b) low.le (by omega) miss lt
  rw [← Nat.choose_symm low.le] at l
  have v := l.le.trans (choose_gap (by omega : t-(#U-b)+2 ≤ k-3) (by omega))
  have r := Nat.choose_succ_right_eq (t-1) (k-3-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k-3)] at r
  have z := Nat.mul_le_mul v (show n ≤ 2*(t-1-(k-3-1)) by omega)
  have f := Nat.mul_le_mul prev (Nat.sub_le k 3)
  nlinarith

lemma shadow_heavy (p : Scale n k C) (hu : #U = n-3)
    (h : OnLayer U k F)
    (miss : ∀ X ∈ F, ∀ Y : PointSet n, Y ⊆ U → #Y = k-3 → Disjoint X Y → Y ∈ M)
    (small : #M < (#U-5).choose (k-3)) : 10^16 * #F ≤ B n k := by
  rcases eq_empty_or_nonempty F with e|ne
  · simp [e]
  have := p.rank
  have := p.room
  have one := shadow_one h ne miss
  have low : #U-k < #U-5 := by
    by_contra! e
    exact small.not_ge ((Nat.choose_le_choose _ e).trans one)
  have l := few_of_missing_shadow (fun X hx => (h X hx).1) (fun X hx => (h X hx).2)
    (by omega : k-3 ≤ #U-k) low.le (by omega) miss small
  rw [← Nat.choose_symm low.le, show #U-5-(#U-k)=k-5 by omega] at l
  have z : #F ≤ extCount n k (4+1) := by
    rw [extCount,ite_eq_left (show 4+1 ≤ k by omega)]
    exact l.le.trans (Nat.choose_le_choose _ (by omega))
  exact (Nat.mul_le_mul_left _ z).trans (p.decay 4)

variable {S T R : PointSet n}

def sectionAt (F : Family n) (S R : PointSet n) := F.filter fun X => X ∩ S = R

lemma section_image (size : ∀ X ∈ F, #X = k) (S R : PointSet n) :
    let G := (sectionAt F S R).image (fun X => X \ S);
    #G = #(sectionAt F S R) ∧ OnLayer Sᶜ (k-#R) G := by
  have e : ∀ X ∈ sectionAt F S R, R ∪ (X \ S) = X := by
    intro X hx
    rw [← (mem_filter.mp hx).2]
    ext; simp; tauto
  constructor
  · apply card_image_of_injOn
    intro X x Y y eq
    exact (e _ x).symm.trans ((congrArg (R ∪ ·) eq).trans (e _ y))
  intro X hx
  obtain ⟨Y,y,rfl⟩ := mem_image.mp hx
  obtain ⟨t,m⟩ := mem_filter.mp y
  have b := card_inter_add_card_sdiff Y S
  rw [m,size _ t] at b
  exact ⟨fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2,by omega⟩

lemma section_missing (cross : Cross F F)
    (st : T ⊆ S) (ht : #T = 3) (hk : 4 ≤ k) (dis : Disjoint R T) :
    ∃ M : Family n, #M = #(layer k S {T} \ F) ∧
      ∀ X ∈ (sectionAt F S R).image (fun X => X \ S),
        ∀ Y : PointSet n, Y ⊆ Sᶜ → #Y = k-3 → Disjoint X Y → Y ∈ M := by
  let E := layer k S {T} \ F
  have sub : sectionAt E S T = E :=
    filter_true_of_mem fun _ hx => mem_singleton.mp (mem_layer.mp (mem_sdiff.mp hx).1).2
  obtain ⟨e,_⟩ := section_image (F := E) (k := k)
    (fun _ hx => (mem_layer.mp (mem_sdiff.mp hx).1).1) S T
  rw [sub] at e
  refine ⟨_,e,?_⟩
  intro X hx Y sy cy d
  obtain ⟨Z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨z,rz⟩ := mem_filter.mp hz
  have dy : Disjoint Y S := disjoint_left.mpr fun i hi => mem_compl.mp (sy hi)
  refine mem_image.mpr ⟨T ∪ Y,mem_sdiff.mpr ⟨mem_layer.mpr ⟨?_,?_⟩,?_⟩,?_⟩
  · rw [card_union_of_disjoint (dy.symm.mono_left st),ht,cy]; omega
  · rw [union_inter_distrib_right,inter_eq_left.mpr st,disjoint_iff_inter_eq_empty.mp dy]
    simp
  · intro m
    apply cross Z z _ m
    apply disjoint_left.mpr
    intro i iz iu
    rcases mem_union.mp iu with it|iy
    · exact disjoint_left.mp dis (rz ▸ mem_inter.mpr ⟨iz,st it⟩) it
    exact disjoint_left.mp d (mem_sdiff.mpr ⟨iz,mem_compl.mp (sy iy)⟩) iy
  ext i
  simp only [mem_sdiff,mem_union]
  exact ⟨fun ⟨h,u⟩ => h.resolve_left (fun it => u (st it)),
    fun iy => ⟨Or.inr iy,mem_compl.mp (sy iy)⟩⟩

lemma Scale.loss (p : Scale n k C) {s : ℕ} (hs : 3 ≤ s) (ht : s ≤ 7) :
    (n-s).choose (k-3) ≤ (n-s-5).choose (k-3) + 5*B n k := by
  have := p.room
  have := p.rank
  have e := Nat.choose_succ_succ (n-s-1) (k-4)
  simp only [Nat.succ_eq_add_one,show n-s-1+1=n-s by omega,show k-4+1=k-3 by omega] at e
  have l := choose_loss (by omega : n-s-5 ≤ n-s-1) (by omega : 0 < k-3)
  rw [show n-s-1-(n-s-5)=4 by omega,show k-3-1=k-4 by omega] at l
  have b : (n-s-1).choose (k-4) ≤ B n k := by
    rw [B,extCount,ite_eq_left p.rank]
    exact Nat.choose_le_choose _ (by omega)
  omega

lemma heavy_avoid (p : Scale n k C) (size : ∀ X ∈ F, #X = k) (cross : Cross F F)
    (ht : #T = 3) (heavy : 10 * B n k ≤ #(F.filter fun X => T ⊆ X)) :
    10^16 * #(sectionAt F T ∅) ≤ B n k := by
  obtain ⟨M,e,m⟩ := section_missing cross (Subset.rfl : T ⊆ T) ht p.rank
    (disjoint_empty_left (s := T))
  obtain ⟨v,g⟩ := section_image size T ∅
  rw [card_empty,Nat.sub_zero] at g
  have c : #Tᶜ = n-3 := by simp [card_compl,ht]
  rw [← v]
  apply shadow_heavy p c g m
  rw [e,c]
  have eq : layer k T {T} ∩ F = F.filter (fun X => T ⊆ X) := by
    ext X
    simp only [mem_inter,mem_layer,mem_singleton,mem_filter,inter_eq_right]
    grind
  have b := card_inter_add_card_sdiff (layer k T {T}) F
  rw [eq,trace_count (Subset.rfl) (by have := p.rank; omega : #T ≤ k),ht] at b
  have := p.loss (s := 3) le_rfl (by decide)
  have := p.posB
  omega
end Weighted
