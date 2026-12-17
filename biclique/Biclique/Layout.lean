module
public import Biclique.Match
@[expose] public section
namespace Biclique
open Finset
open scoped Classical
noncomputable section
variable {B I C Γ : Type} [Fintype B] [Fintype I] [Fintype C] [Fintype Γ]
  {X Y : Family B} {r s n d D k : ℕ}
  {site : I → B} {menu : I → Finset C} {g : C → Γ}

def hot (site : I → B) (A : Finset I) (s k : ℕ) :=
  univ.filter fun v => 500*s*k ≤ 500*s*s*number site A v + k

def cold (site : I → B) (A : Finset I) (r s k : ℕ) :=
  univ.filter fun v => 5*r*s*number site A v < k

def completeRows (site : I → B) (A : Finset I) :=
  univ.filter fun v => ∀ i, site i = v → i ∈ A

structure Layout (X Y : Family B) (D r s k : ℕ) (site : I → B)
    (menu : I → Finset C) (g : C → Γ) where
  colors : Fintype.card C = k
  cell : ∃ i, ∃ c, c ∈ menu i
  matchData : MatchData Y site menu g r s k
  support : ∀ i, ∀ c ∈ menu i, ∃ l, Left X site menu l ∧ l c = i
  width : B → ℕ
  lengths : ∀ i, (menu i).card = width (site i)
  wide : ∀ i, k ≤ r*(menu i).card+r^2
  total : ∀ x, X x → ∑ v ∈ x, width v = k
  enough : ∀ v, 500*s*k ≤ 500*s*s*number site univ v + k
  partition : ∀ A : Finset I, A.card ≤ 2*k → ∀ x, X x →
    (x ∩ hot site A s k).card ≤ 1 → Disjoint x (completeRows site A) →
    D/2 < (x ∩ cold site A r s k).card →
      ∃ l, Left X site menu l ∧ ∀ c, l c ∉ A

omit [Fintype I] in
theorem hot_cap (hs : 1 ≤ s) (hk : 0 < k) (site : I → B) (A : Finset I)
    (le : A.card ≤ 2*k) : (hot site A s k).card ≤ 3*s := by
  let H := hot site A s k
  have h := sum_le_sum (s := H) (f := fun _ => 500*s*k)
    (g := fun v => 500*s*s*number site A v+k) (fun v hv => (mem_filter.mp hv).2)
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at h
  have p : (∑ v ∈ H, number site A v) ≤ 2*k :=
    (sum_le_sum_of_subset (subset_univ H)).trans ((num_sum site A).le.trans le)
  change H.card ≤ _
  by_contra! bad
  have b := Nat.mul_lt_mul_of_pos_right bad (Nat.mul_pos hs hk)
  linarith only [h,b,Nat.mul_le_mul_left (500*s*s) p,
    Nat.mul_le_mul_left (H.card*k) hs,Nat.zero_le (s*s*k)]

theorem left_input (l : Layout X Y D r s k site menu g)
    {S : Finset (I × C)} (bl : Blocks (Left X site menu) S)
    (b : (touches S).card ≤ 2*k)
    (W : Finset B) (_sub : W ⊆ hot site (touches S) s k)
    (one : (hot site (touches S) s k \ W).card ≤ 1)
    (sep : Disjoint (hot site (touches S) s k \ W) (completeRows site (touches S)))
    (x : Finset B) (hx : X x) (dx : Disjoint x W) :
    (x ∩ cold site (touches S) r s k).card ≤ D/2 := by
  have inc : x ∩ hot site (touches S) s k ⊆ hot site (touches S) s k \ W := by
    intro i hi
    exact mem_sdiff.mpr ⟨(mem_inter.mp hi).2,disjoint_left.mp dx (mem_inter.mp hi).1⟩
  by_contra! bad
  obtain ⟨q,hq,free⟩ := l.partition _ b x hx ((card_le_card inc).trans one) (by
    rw [disjoint_left]
    intro v vx vf
    have eq : number site (touches S) v = number site univ v := by
      unfold number
      congr 1
      ext i
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨And.right,fun e => ⟨(mem_filter.mp vf).2 _ e,e⟩⟩
    have fullHot : v ∈ hot site (touches S) s k := mem_filter.mpr ⟨mem_univ _,by rw [eq]; exact l.enough v⟩
    exact disjoint_left.mp sep (inc (mem_inter.mpr ⟨vx,fullHot⟩)) vf) bad
  obtain ⟨c,hc⟩ := bl q hq
  exact free c (mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨c,mem_fiber.mpr hc⟩⟩)

theorem layout_counts (l : Layout X Y D r s k site menu g) (hs : 1 ≤ s)
    (big : 15*r^2 < k) {S : Finset (I × C)} (b : S.card ≤ 2*k)
    (bl : Blocks (Left X site menu) S) (br : Blocks (Right Y site menu) S) :
    Nonempty (Counts X Y D r s k S.card) := by
  let A := touches S
  let J := thick menu S r
  let V := J.image site
  let H := hot site A s k
  let T := univ.filter fun v => v ∉ H ∧ v ∉ V ∧ k ≤ 4*r*s*number site A v
  have a : A.card ≤ 2*k := by
    have p := payment site ∅ S
    rw [num_sum,sdiff_empty] at p
    unfold A; omega
  refine ⟨⟨H,cold site A r s k,completeRows site A,V,T,number site A,number site (A \ J),
    number site J,mass site J S,(∀ i ∈ J, menu i ⊆ fiber S i),payment site J S,
    touch_loss site J A,fun _ hv => (mem_filter.mp hv).2,?_,?_,?_,
    hot_cap hs (by omega) site A a,dense_cap site menu S l.wide b big,
    dense_pay site menu S l.wide,?_,left_input l bl a,?_,?_,?_,?_,?_⟩⟩
  · intro v hv
    exact le_of_not_gt fun t => mem_compl.mp hv
      (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,t⟩))
  · intro v hv
    obtain ⟨_,nv,m⟩ := (mem_filter.mp hv).2
    apply m.trans
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro i hi
    obtain ⟨ia,si⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ia,fun ij => nv (mem_image.mpr ⟨i,ij,si⟩)⟩,si⟩
  · exact disjoint_left.mpr fun _ h t => (mem_filter.mp t).2.1 h
  · rw [num_sum]; exact card_image_le
  · intro y hy dy v vy
    have no (i) (ij : i ∈ J) (iy : site i ∈ y) : False :=
      disjoint_left.mp dy iy (mem_image_of_mem _ ij)
    by_cases vh : v ∈ H
    · exact mem_union_right _ vh
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,vh,disjoint_left.mp dy vy,
      hall_touches l.matchData br b y hy (fun i ij iy => (no i ij iy).elim)
        (fun i ij iy => (no i ij iy).elim) v vy⟩)
  · intro eq bad
    rw [num_sum] at eq
    push Not at bad
    obtain ⟨i,ij,ni⟩ := bad
    refine ⟨site i,mem_image_of_mem _ ij,?_⟩
    intro y hy dy v vy
    have same (j) (jj : j ∈ J) (jy : site j ∈ y) : j = i := by
      apply card_image_iff.mp eq jj ij
      exact by_contra fun ne => disjoint_left.mp dy jy (mem_erase.mpr ⟨ne,mem_image_of_mem _ jj⟩)
    by_cases e : v = site i
    · exact mem_insert.mpr (.inl e)
    by_cases vh : v ∈ H
    · exact mem_insert_of_mem (mem_union_right _ vh)
    exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,vh,
      fun m => disjoint_left.mp dy vy (mem_erase.mpr ⟨e,m⟩),
      hall_touches l.matchData br b y hy
        (fun j jj jy t tj ty => (same j jj jy).trans (same t tj ty).symm)
        (fun j jj jy => by rw [same j jj jy]; exact ni) v vy⟩))
  · intro hy sub
    obtain ⟨_,_,dist,_⟩ := l.matchData H hy
    have e : (A.filter fun i => site i ∈ H) = over site H := by
      ext i
      simp only [over,mem_filter,mem_univ,true_and]
      exact ⟨And.right,fun m => ⟨(mem_filter.mp (sub m)).2 _ rfl,m⟩⟩
    have c := dist.rows
    rw [Fintype.card_coe] at c
    simpa [number,e,c] using sum_fiberwise_eq_sum_filter A H site (fun _ => (1 : ℕ))
  · intro x f eq
    rw [num_sum] at eq
    exact mass_exact site J menu S f eq l.width l.lengths (l.total V x)
  · intro eq v
    rw [num_sum] at eq
    exact (num_one eq v).le
end
end Biclique
