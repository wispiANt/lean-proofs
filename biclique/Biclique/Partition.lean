module
public import Biclique.Forbidden
public import Biclique.Support
public section
namespace Biclique.Menu.Quotas
open Finset Permutation
open scoped Classical
variable {B : Type} [Fintype B] {X Y : Family B} {C r R s k D n d : ℕ}
  (Q : Quotas X C r R k) (b : B → ℕ)
set_option maxHeartbeats 800000 in
theorem partition (h : Loom X Y r s n d) (hs : 1 ≤ s) (hc : 16 ≤ C)
    (scale : 32*(1000*s)*((100*C*(3*s)*(C+1))*C) < r)
    (extra : 100*C*(3*s)*(C+1) ≤ D/2)
    (rows : ∀ v, k/s ≤ b v) (big : 1000*s*s*(Q.W.card+1) ≤ k)
    (many : ∀ v, Q.W.card ≤ b v)
    (A : Finset (Σ v, Fin (b v))) (le : A.card ≤ 2*k)
    (x : Finset B) (hx : X x)
    (one : (x ∩ hot Sigma.fst A s k).card ≤ 1)
    (free : Disjoint x (completeRows Sigma.fst A))
    (coldEnough : D/2 < (x ∩ cold Sigma.fst A r s k).card) :
    ∃ l, Left X Sigma.fst (Q.menu b) l ∧ ∀ c, l c ∉ A := by
  obtain ⟨p,hp,part⟩ := Q.partitionSlots h x hx
  let H := fun v => (Q.slotsAt v).image (p v)
  let F := fun v => Q.bad b A v (H v)
  have wp := card_pos.mpr Q.W_pos
  have kp : 1 ≤ k := (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hs) hs)
    (Nat.succ_pos Q.W.card)).trans_le big
  have weight (v : B) := rounded_weight hs big (rows v) wp (Q.frequency b A v (p v) (hp v))
  have cap (v : B) (vx : v ∈ x) : (F v).card < Q.W.card := by
    apply Q.possible b A v (p v) (hp v)
    by_contra! bad
    apply disjoint_left.mp free vx
    let : DecidableEq (Σ v, Fin (b v)) := Classical.typeDecidableEq _
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rintro ⟨w,j⟩ e
    change w = v at e
    subst w
    exact bad j
  have hi (v) (vx : v ∈ x)
      (e : 1000*s*Q.W.card < 1000*s*(F v).card+Q.W.card) :
      v ∈ x ∩ hot Sigma.fst A s k :=
    mem_inter.mpr ⟨vx,mem_filter.mpr ⟨mem_univ _,weight_hot hs wp (cap v vx).le (weight v) e⟩⟩
  have pool (g : Q.Group) : r*C ≤ 8*(Q.pool (Q.kind g)).card := by
    let t := Q.kind g
    have a := sum_le_sum (s := x) (fun v _ => ((Q.balanced t).bounds v).1)
    rw [sum_const,smul_eq_mul,h.left.size _ hx,← mul_sum,(Q.balanced t).total _ hx] at a
    exact a
  have total : ∑ v ∈ x, number Sigma.fst A v ≤ 2*k :=
    (sum_le_sum_of_subset (subset_univ x)).trans ((num_sum Sigma.fst A).le.trans le)
  have incl : x ∩ cold Sigma.fst A r s k ⊆ x.filter fun v => 4*r*(F v).card < Q.W.card := by
    intro v hv
    obtain ⟨vx,vc⟩ := mem_inter.mp hv
    exact mem_filter.mpr ⟨vx,weight_cold hs wp (weight v) (mem_filter.mp vc).2⟩
  have exist : ∃ q ∈ Q.W, ∀ v ∈ x, q ∉ F v := by
    suffices e : ∃ q : Q.Group ≃ Q.Group, (∀ g, Q.kind (q g) = Q.kind g) ∧
        ∀ v ∈ x, q ∉ F v by
      obtain ⟨q,hq,z⟩ := e
      exact ⟨q,(Q.mem_W _).mpr hq,z⟩
    refine typed_avoidance Q.kind Q.kind (Equiv.refl _) (fun _ => rfl) x H F
      ?_ ?_ (fun v => (Q.mapped_size h.left.support v _ (hp v)).le) ?_ ?_ ?_
      (by omega : 0 < 1000*s) (by omega : 8*(C+1) ≤ 100*C) scale
      (weight_total hs kp x _ _ total (fun v _ => weight v)) cap
      (fun v vx w wx a b => card_le_one.mp one _ (hi v vx a) _ (hi w wx b))
      (extra.trans (coldEnough.le.trans (card_le_card incl)))
    · intro v _ q _ u hu eq bad
      refine mem_filter.mpr ⟨hu,fun j e => (mem_filter.mp bad).2 j ?_⟩
      exact e.trans (image_congr eq).symm
    · intro v vx w wx ne
      exact disjoint_left.mpr fun g a b => ne ((part g).unique ⟨vx,a⟩ ⟨wx,b⟩)
    · intro g; unfold Quotas.pool at pool; convert pool g using 1; congr 3
    · intro g
      have z := pool g
      have e := Nat.le_mul_of_pos_left C (show 0 < r by omega)
      have a : 2 ≤ (Q.pool (Q.kind g)).card := by omega
      unfold Quotas.pool at a; convert a using 1; congr 2
    · intro v _ g
      have a := ((Q.balanced (Q.kind g)).fraction v).1
      rw [← Q.mapped_slots h.left.support v _ (hp v)] at a
      unfold Quotas.pool at a; convert a using 1 <;> congr 3
  obtain ⟨q,hq,z⟩ := exist
  have chooseRow (v : B) : ∃ j : Fin (b v), v ∈ x →
      Q.labels b ⟨v,j⟩ = (H v).image q ∧ (⟨v,j⟩ : Σ v, Fin (b v)) ∉ A := by
    by_cases vx : v ∈ x
    · by_contra! bad
      exact z v vx (mem_filter.mpr ⟨hq,fun j e => (bad j).2 e⟩)
    exact ⟨⟨0,wp.trans_le (many v)⟩,fun e => (vx e).elim⟩
  choose j hj using chooseRow
  have part' (g : Q.Group) : ∃! v, v ∈ x ∧ g ∈ Q.labels b ⟨v,j v⟩ := by
    have e (v : B) : v ∈ x ∧ g ∈ Q.labels b ⟨v,j v⟩ ↔ v ∈ x ∧ q.symm g ∈ H v := by
      by_cases vx : v ∈ x
      · rw [(hj v vx).1]
        refine and_congr_right fun _ => ?_
        constructor
        · intro m; obtain ⟨a,ha,rfl⟩ := mem_image.mp m; simpa
        exact fun m => mem_image.mpr ⟨_,m,q.apply_symm_apply g⟩
      simp [vx]
    simp_rw [e]
    exact part _
  obtain ⟨l,hl,u⟩ := Q.ofRows b x hx j part'
  refine ⟨l,hl,fun c => ?_⟩
  obtain ⟨v,vx,e⟩ := u c
  rw [e]
  exact (hj v vx).2
end Biclique.Menu.Quotas
