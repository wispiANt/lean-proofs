module

public import Weighted.Avoid
public import Weighted.Construction

@[expose] public section
open Finset
namespace Weighted
variable {n k : ℕ} {C : ℝ} {H F : Family n}

open scoped Classical in
noncomputable def residue (F H : Family n) := F.filter fun X => ¬ Contains H X

lemma mem_residue {X : PointSet n} : X ∈ residue F H ↔ X ∈ F ∧ ¬Contains H X := by classical exact mem_filter

lemma bad_bound (p : Scale n k C) (pl : Plane H) (size : ∀ X ∈ F, #X = k)
    (cross : Cross F F) (small : 2 * #(lineLayer k H \ F) ≤ A n k) :
    #(residue F H) * n ≤ 256 * k * #(lineLayer k H \ F) := by
  let S := supp H
  have sev : #S = 7 := pl.seven
  have c : #Sᶜ = n-7 := by simp [card_compl,sev]
  let W := residue F H
  have bound : ∀ R ∈ S.powerset, #(sectionAt W S R)*n ≤ 2*k*#(lineLayer k H \ F) := by
    intro R hr
    have s := mem_powerset.mp hr
    rcases eq_empty_or_nonempty (sectionAt W S R) with e|ne
    · simp [e]
    obtain ⟨X,hx⟩ := ne
    obtain ⟨x,r⟩ := mem_filter.mp hx
    have not : ¬Contains H R := by
      rintro ⟨T,t,u⟩
      rw [← r] at u
      exact (mem_residue.mp x).2 ⟨T,t,u.trans inter_subset_left⟩
    rw [pl.dual s] at not
    push Not at not
    obtain ⟨T,t,dis⟩ := not
    obtain ⟨M,e,m⟩ := section_missing cross (in_supp t) (pl.size _ t) p.rank dis
    have u : #M ≤ #(lineLayer k H \ F) := by
      rw [e]
      apply card_le_card
      intro Y hy
      obtain ⟨a,b⟩ := mem_sdiff.mp hy
      obtain ⟨l,g⟩ := mem_layer.mp a
      rw [mem_singleton] at g
      exact mem_sdiff.mpr ⟨mem_layer.mpr ⟨l,by rw [g]; exact t⟩,b⟩
    have tight : #M < (#Sᶜ-5).choose (k-3) := by
      rw [c]
      have := p.tiny
      have := p.posB
      have := p.loss (s := 7) (by decide) le_rfl
      unfold A at *
      omega
    obtain ⟨v,g⟩ := section_image size S R
    have inc : sectionAt W S R ⊆ sectionAt F S R := by
      intro Y y
      obtain ⟨m',e'⟩ := mem_filter.mp y
      exact mem_filter.mpr ⟨(mem_residue.mp m').1,e'⟩
    apply (Nat.mul_le_mul_right n (card_le_card inc)).trans
    rw [← v]
    exact (shadow_rate p c.ge (Nat.sub_le k _) g m tight).trans (Nat.mul_le_mul_left _ u)
  have l := sum_le_sum bound
  rw [← sum_mul,sum_const,smul_eq_mul,card_powerset,sev] at l
  have e : #W = ∑ R ∈ S.powerset, #(sectionAt W S R) :=
    fibers (fun X => X ∩ S) (fun _ _ => mem_powerset.mpr inter_subset_right)
  rw [← e] at l
  exact l.trans (by ring_nf; exact le_rfl)

lemma core_estimate (pl : Plane H) (size : ∀ X ∈ F, #X = k) :
    5 * #F ≤ (∑ i ∈ supp H, deg F i) + 2 * #(F ∩ lineLayer k H) +
      #(F ∩ quads k H) + 5 * #(residue F H) := by
  classical
  have a : ∀ G : Family n, F ∩ G = F.filter (· ∈ G) := by intro G; ext; simp
  rw [incidences,a,a,residue,card_filter,card_filter,card_filter,card_eq_sum_ones F,
    mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro X hx
  rw [inter_comm]
  by_cases h : Contains H X
  · obtain ⟨T,t,u⟩ := h
    have z := subset_inter u (in_supp t)
    have m : Contains H (X ∩ supp H) := ⟨_,t,z⟩
    have b := card_le_card z
    rw [pl.size T t] at b
    by_cases l : #(X ∩ supp H) = 3
    · have e := eq_of_subset_of_card_le z (by rw [l,pl.size _ t])
      have v : X ∈ lineLayer k H := mem_layer.mpr ⟨size _ hx,e ▸ t⟩
      rw [ite_eq_left v]; omega
    by_cases q : #(X ∩ supp H) = 4
    · have v : X ∈ quads k H := mem_layer.mpr ⟨size _ hx,
        pl.quartet.mpr ⟨inter_subset_right,q,m⟩⟩
      rw [ite_eq_left v]; omega
    omega
  rw [ite_eq_left h]; omega

lemma parts (pl : Plane H) (F : Family n) (k : ℕ) :
    #F = #(F ∩ lineLayer k H) + #(F ∩ quads k H) +
      #(F \ (lineLayer k H ∪ quads k H)) := by
  have h := card_inter_add_card_sdiff F (lineLayer k H ∪ quads k H)
  rw [inter_union_distrib_left,card_union_of_disjoint
    ((pl.separate k).mono inter_subset_right inter_subset_right)] at h
  exact h.symm

lemma budget (p : Scale n k C) (pl : Plane H) (size : ∀ X ∈ F, #X = k)
    (att : target n k C ≤ score C F) :
    (7-3*C)*#(lineLayer k H \ F) +
    (5*C-7)*#(F \ (lineLayer k H ∪ quads k H)) +
    (max 0 (28-16*C) * 7 * D n k - (7-4*C)*#(F ∩ quads k H)) +
    C*(7*(delta F : ℝ) - ↑(∑ i ∈ supp H, deg F i)) ≤
    5*C*#(residue F H) := by
  have a := parts pl F k
  have b := card_inter_add_card_sdiff (lineLayer k H) F
  rw [inter_comm,(pl.counts p.rank).1] at b
  have h := core_estimate pl size
  have h' : 5*(#F : ℝ) ≤ ↑(∑ i ∈ supp H, deg F i) +
      2*(#(F ∩ lineLayer k H) : ℝ) + #(F ∩ quads k H) + 5*#(residue F H) := by
    exact_mod_cast h
  have a' := congrArg Nat.cast (α := ℕ) (β := ℝ) a
  have b' := congrArg Nat.cast (α := ℕ) (β := ℝ) b
  push_cast at a' b'
  unfold target score at att
  have c : 0 ≤ C := by linarith [p.lo]
  linear_combination 7*att + C*h' + (7-5*C)*a' + (7-3*C)*b'

lemma eliminate (p : Scale n k C) {m w : ℕ} (small : w ≤ 10^12 * B n k)
    (le : (7-3*C)*m ≤ 5*C*w) (rate : 2*m ≤ A n k → w*n ≤ 256*k*m) :
    m = 0 ∧ w = 0 := by
  have wc : (w : ℝ) ≤ (10:ℝ)^12 * B n k := by exact_mod_cast small
  have l : (7-3*C)*m ≤ 12*w := by nlinarith [p.hi,Nat.cast_nonneg (α := ℝ) w]
  have a : 2*m ≤ A n k := by
    have z : (2:ℝ)*m ≤ A n k := by
      apply le_of_mul_le_mul_left _ (show 0 < 7-3*C by linarith [p.hi])
      nlinarith [p.error,Nat.cast_nonneg (α := ℝ) (B n k)]
    exact_mod_cast z
  have r := rate a
  have rc : (w : ℝ)*n ≤ 256*k*m := by exact_mod_cast r
  have v := mul_le_mul_of_nonneg_right p.threshold (Nat.cast_nonneg (α := ℝ) m)
  have u := mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α := ℝ) n)
  have k0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by have := p.rank; omega)
  have e : m = 0 := by
    by_contra! pos
    have m0 : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero pos
    nlinarith [mul_pos k0 m0]
  rw [e,mul_zero,Nat.le_zero] at r
  exact ⟨e,(mul_eq_zero.mp r).resolve_right (by have := p.room; omega)⟩

theorem recover (p : Scale n k C) (pl : Plane H) (size : ∀ X ∈ F, #X = k)
    (cross : Cross F F) (att : target n k C ≤ score C F)
    (small : #(residue F H) ≤ 10^12 * B n k) : FanoForm C k F := by
  let L := lineLayer k H
  let Q := quads k H
  let G := F ∩ Q
  have h := budget p pl size att
  have lo := p.lo
  have hi := p.hi
  have g := (card_le_card (inter_subset_right : G ⊆ Q)).trans (pl.counts p.rank).2.1.le
  have gr : (#G : ℝ) ≤ 28 * D n k := by exact_mod_cast g
  have q : 0 ≤ max 0 (28-16*C) * 7 * D n k - (7-4*C)*#G := by
    rcases le_total C (7/4) with c|c
    · rw [max_eq_right (by linarith : 0 ≤ 28-16*C)]
      nlinarith
    rw [max_eq_left (by linarith : 28-16*C ≤ 0)]
    nlinarith [Nat.cast_nonneg (α := ℝ) #G]
  have su := degree_sum F (supp H)
  rw [pl.seven] at su
  have sc : (↑(∑ i ∈ supp H, deg F i) : ℝ) ≤ 7 * delta F := by exact_mod_cast su
  have d := mul_nonneg (by linarith : 0 ≤ C) (sub_nonneg.mpr sc)
  have z := mul_nonneg (show 0 ≤ 5*C-7 by linarith) (Nat.cast_nonneg (α := ℝ) #(F \ (L ∪ Q)))
  dsimp [G,Q,L] at q z
  obtain ⟨m,w⟩ := eliminate p small (m := #(lineLayer k H \ F))
    (by linarith) (bad_bound p pl size cross)
  rw [m,w,Nat.cast_zero] at h
  have no : #(F \ (L ∪ Q)) = 0 := by
    by_contra! e
    have u : (0:ℝ) < #(F \ (L ∪ Q)) := by exact_mod_cast Nat.pos_of_ne_zero e
    dsimp [L,Q] at u
    linarith [mul_pos (show 0 < 5*C-7 by linarith) u]
  have sub : L ⊆ F := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp m)
  have all : F ⊆ L ∪ Q := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp no)
  have fe : F = L ∪ G := by
    ext X
    simp only [G,mem_union,mem_inter]
    have := fun t => mem_union.mp (all (x := X) t)
    grind
  have qe : max 0 (28-16*C) * 7 * D n k = (7-4*C)*#G := by
    dsimp [G,Q]; linarith
  refine ⟨H,G,pl,⟨inter_subset_right,?_,?_,?_⟩,fe⟩
  · intro c
    rw [max_eq_right (by linarith : 0 ≤ 28-16*C)] at qe
    apply eq_of_subset_of_card_le inter_subset_right
    rw [(pl.counts p.rank).2.1]
    have u : (28:ℝ)*D n k ≤ #G := by
      apply le_of_mul_le_mul_left _ (by linarith : 0 < 7-4*C)
      linarith
    exact_mod_cast u
  · intro c
    rw [max_eq_left (by linarith : 28-16*C ≤ 0)] at qe
    apply card_eq_zero.mp
    by_contra! e
    have u : (0:ℝ) < #G := by exact_mod_cast Nat.pos_of_ne_zero e
    nlinarith
  intro _
  have eq : ∑ i ∈ supp H, deg F i = 7 * delta F := by
    have e : (↑(∑ i ∈ supp H, deg F i) : ℝ) = 7 * delta F := by
      by_contra ne
      have := mul_pos (by linarith : 0 < C) (sub_pos.mpr (lt_of_le_of_ne sc ne))
      linarith
    exact_mod_cast e
  have reg : ∀ i ∈ supp H, deg F i = delta F := by
    apply (sum_eq_sum_iff_of_le (fun i (_ : i ∈ supp H) => degree_le F i)).mp
    rw [eq,sum_const,smul_eq_mul,pl.seven]
  refine ⟨delta F - 3*A n k,fun i hi => ?_⟩
  have e := reg i hi
  nth_rw 1 [fe] at e
  rw [deg_union ((pl.separate k).mono_right (inter_subset_right : G ⊆ Q)),
    ((pl.counts p.rank).2.2 i hi).1] at e
  rw [← e,Nat.add_sub_cancel_left]
end Weighted
