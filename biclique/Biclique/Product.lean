module
public import Biclique.Loom
@[expose] public section
namespace Biclique
open Finset
open scoped Classical
variable {A B : Type} [Fintype A] [Fintype B]
noncomputable def fiber (W : Finset (A × B)) (i : A) :=
  univ.filter fun j => (i,j) ∈ W
/-- Independent substitution. A different inner word may be chosen at every outer site. -/
def substFamily (X : Family A) (U : Family B) : Family (A × B) :=
  fun W => ∃ x, X x ∧ (∀ i ∈ x, U (fiber W i)) ∧ ∀ i ∉ x, fiber W i = ∅
/-- Clear denominators in the residual estimate. Here z sites are blocked and w cells spent. -/
theorem amplify {a b c d n m p q u w z t : ℕ}
    (hn : m ≤ n) (ha : 1 ≤ a)
    (hz : n*a*b ≤ m*u + n*a*z)
    (hw : d*z ≤ w)
    (ht : p*c*(d*u + d*z) ≤ q*t + p*c*w) :
    n*p*(a*c)*(b*d) ≤ m*q*t + n*p*(a*c)*w := by
  have h : m ≤ n*a := hn.trans (Nat.le_mul_of_pos_right n ha)
  have g := Nat.mul_le_mul_left (p*c*d) hz
  have f := Nat.mul_le_mul_left m ht
  have e := Nat.sub_add_cancel hw
  have y := Nat.mul_le_mul_right (w-d*z) h
  have j := Nat.mul_le_mul_left (p*c) y
  have eq := congrArg (fun x => (n*a)*(p*c)*x) e
  have eq' := congrArg (fun x => m*(p*c)*x) e
  linarith only [g,f,j,eq,eq']
omit [Fintype A] in
@[simp] theorem mem_fiber {W : Finset (A × B)} {i : A} {j : B} :
    j ∈ fiber W i ↔ (i,j) ∈ W := by simp [fiber]

theorem fiber_card (W : Finset (A × B)) :
    (∑ i, (fiber W i).card) = W.card := by
  simpa only [fiber, card_filter, Fintype.sum_prod_type] using
    (show (∑ p : A × B, if p ∈ W then 1 else 0 : ℕ) = W.card by simp)

variable {X Y : Family A} {U V : Family B} {a b c d n m p q : ℕ}
/-- Any prescribed surviving inner word on the chosen site extends to a product word. -/
theorem extendWord {x : Finset A} (hx : X x) (W : Finset (A × B))
    (ok : ∀ i ∈ x, ∃ u, U u ∧ Disjoint u (fiber W i))
    (i : A) (hi : i ∈ x) {u : Finset B} (hu : U u) (hd : Disjoint u (fiber W i)) :
    ∃ z, substFamily X U z ∧ Disjoint z W ∧ fiber z i = u := by
  have all (k : A) : ∃ t, (k ∈ x → U t) ∧ (k ∉ x → t = ∅) ∧
      Disjoint t (fiber W k) ∧ (k = i → t = u) := by
    by_cases e : k = i
    · subst k; exact ⟨u,fun _ => hu,fun h => (h hi).elim,hd,fun _ => rfl⟩
    by_cases h : k ∈ x
    · obtain ⟨t,ht,dt⟩ := ok k h
      exact ⟨t,fun _ => ht,fun a => (a h).elim,dt,fun a => (e a).elim⟩
    exact ⟨∅,fun a => (h a).elim,fun _ => rfl,by simp,fun a => (e a).elim⟩
  choose f hf using all
  let z := univ.filter fun p : A × B => p.2 ∈ f p.1
  have he (k : A) : fiber z k = f k := by ext; simp [z]
  refine ⟨z,⟨x,hx,fun k h => (he k).symm ▸ (hf k).1 h,
    fun k h => (he k).trans ((hf k).2.1 h)⟩,?_,(he i).trans ((hf i).2.2.2 rfl)⟩
  rw [disjoint_left]
  rintro ⟨k,j⟩ h g
  exact disjoint_left.mp (hf k).2.2.1 (mem_filter.mp h).2 (mem_fiber.mpr g)

theorem sideProduct (h : Side X Y a b n m) (hy : Side Y X b a n m)
    (g : Side U V c d p q) (gv : Side V U d c p q)
    (ha : 1 ≤ a) (hd : 1 ≤ d) (hn : m ≤ n) :
    Side (substFamily X U) (substFamily Y V) (a*c) (b*d) (n*p) (m*q) := by
  have aux (W : Finset (A × B)) :
      ∃ Q : Finset A, (∀ i, i ∈ Q ↔ Hits U (fiber W i)) ∧
      (∀ i ∈ Q, d ≤ (fiber W i).card) ∧
      (∀ i ∉ Q, ∃ u, U u ∧ Disjoint u (fiber W i)) := by
    let Q := univ.filter fun i => Hits U (fiber W i)
    have eq (i) : i ∈ Q ↔ Hits U (fiber W i) := by simp [Q]
    refine ⟨Q,eq,?_,?_⟩
    · intro i hi
      by_contra! lt
      exact lt.ne (gv.size _ (g.minimum _ ((eq i).mp hi) lt.le))
    · intro i hi
      have hh := mt (eq i).mpr hi
      unfold Hits at hh
      push Not at hh
      obtain ⟨u,hu,du⟩ := hh
      exact ⟨u,hu,disjoint_left.mpr du⟩
  constructor
  · rintro W ⟨x,hx,hf,he⟩
    have e (i) : (fiber W i).card = if i ∈ x then c else 0 := by
      split
      · exact g.size _ (hf _ ‹_›)
      · rw [he i ‹_›,card_empty]
    rw [← fiber_card]
    simp_rw [e]
    simp [sum_ite_mem,h.size _ hx]
  · rintro ⟨i,j⟩
    obtain ⟨x,hx,hi⟩ := h.support i
    obtain ⟨u,hu,hj⟩ := g.support j
    obtain ⟨z,hz,_,eq⟩ := extendWord hx (∅ : Finset (A × B))
      (fun _ _ => ⟨u,hu,by simp [fiber]⟩) i hi hu (by simp [fiber])
    exact ⟨z,hz,mem_fiber.mp (eq.symm ▸ hj)⟩
  · intro W hit budget
    obtain ⟨Q,eq,cost,ok⟩ := aux W
    have covers : Hits X Q := by
      intro x hx
      by_contra! bad
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < x.card by rw [h.size x hx]; omega)
      obtain ⟨u,hu,du⟩ := ok i (bad i hi)
      obtain ⟨z,hz,dz,_⟩ := extendWord hx W (fun k hk => ok k (bad k hk)) i hi hu du
      obtain ⟨v,hv,hw⟩ := hit z hz
      exact disjoint_left.mp dz hv hw
    let f := fun i => if i ∈ Q then d else 0
    have le (i : A) (_ : i ∈ univ) : f i ≤ (fiber W i).card := by
      unfold f; split
      · exact cost i ‹_›
      · omega
    have ef : ∑ i, f i = Q.card*d := by simp [f,sum_ite_mem]
    have l := sum_le_sum le
    rw [ef,fiber_card] at l
    have y := h.minimum Q covers (Nat.le_of_mul_le_mul_right (l.trans budget) hd)
    have ce := hy.size Q y
    have exactf := (sum_eq_sum_iff_of_le le).mp (by rw [ce] at l; rw [ef, fiber_card, ce]; omega)
    refine ⟨Q,y,fun i hi => g.minimum _ ((eq i).mp hi) ?_,fun i hi => card_eq_zero.mp ?_⟩
    · rw [← exactf i (mem_univ _),show f i = d by simp [f,hi]]
    · rw [← exactf i (mem_univ _)]; simp [f,hi]
  · intro W
    obtain ⟨Q,_,cost,ok⟩ := aux W
    let Z := live (substFamily X U) W
    have hw : d*Q.card ≤ W.card := by
      rw [← fiber_card, mul_comm, ← smul_eq_mul, ← sum_const]
      exact (sum_le_sum cost).trans (sum_le_sum_of_subset (subset_univ _))
    apply amplify hn ha (h.residual Q) hw
    have le (i : A) (_ : i ∈ univ) :
        p*c*d*(if i ∈ live X Q then 1 else 0) + p*c*d*(if i ∈ Q then 1 else 0) ≤
        q*(fiber Z i).card + p*c*(fiber W i).card := by
      by_cases hi : i ∈ live X Q
      · obtain ⟨x,hx,dx,ix⟩ := (mem_filter.mp hi).2
        have miss := disjoint_left.mp dx
        have sub : live U (fiber W i) ⊆ fiber Z i := by
          intro j hj
          obtain ⟨u,hu,du,ju⟩ := (mem_filter.mp hj).2
          obtain ⟨z,hz,dz,eq⟩ := extendWord hx W (fun k hk => ok k (miss hk)) i ix hu du
          apply mem_fiber.mpr; simp only [Z,live,mem_filter,mem_univ,true_and]; exact ⟨z,hz,dz,mem_fiber.mp (eq.symm ▸ ju)⟩
        simp only [hi,ite_true,ite_eq_right (miss ix),mul_one,mul_zero,add_zero]
        exact (g.residual _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left q (card_le_card sub)) _)
      simp only [ite_eq_right hi,mul_zero,zero_add]
      split
      · rw [mul_one]
        exact (Nat.mul_le_mul_left _ (cost i ‹_›)).trans (Nat.le_add_left _ _)
      · simp
    have total := sum_le_sum le
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum,
      fiber_card,fiber_card] at total
    simp only [sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id] at total
    unfold Z at total
    linarith

theorem product (h : Loom X Y a b n m) (g : Loom U V c d p q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (hn : m ≤ n) :
    Loom (substFamily X U) (substFamily Y V) (a*c) (b*d) (n*p) (m*q) := by
  refine ⟨sideProduct h.left h.right g.left g.right ha hd hn,
    sideProduct h.right h.left g.right g.left hb hc hn,?_⟩
  rintro W Z ⟨x,hx,hf,he⟩ ⟨y,hy,hg,hh⟩
  obtain ⟨i,⟨ix,iy⟩,uniq⟩ := h.cross x y hx hy
  obtain ⟨j,⟨jw,jz⟩,un⟩ := g.cross _ _ (hf i ix) (hg i iy)
  refine ⟨(i,j),⟨mem_fiber.mp jw,mem_fiber.mp jz⟩,?_⟩
  rintro ⟨k,l⟩ ⟨kw,kz⟩
  have lw := mem_fiber.mpr kw
  have lz := mem_fiber.mpr kz
  have eq : k = i := uniq k ⟨by by_contra bad; simp [he k bad] at lw,
    by by_contra bad; simp [hh k bad] at lz⟩
  subst k; rw [un l ⟨lw,lz⟩]

def ExistsLoom (a b n m : ℕ) :=
  ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (X Y : Family B), Loom X Y a b n m

theorem powers (base : ExistsLoom 11 8 91 88) (t : ℕ) :
    ExistsLoom (11^(t+1)) (8^(t+1)) (91^(t+1)) (88^(t+1)) := by
  induction t with
  | zero => simpa
  | succ t ih =>
    obtain ⟨A,ia,na,X,Y,h⟩ := ih
    obtain ⟨B,ib,nb,U,V,g⟩ := base
    rw [pow_succ _ (t+1),pow_succ 8 (t+1),pow_succ 91 (t+1),pow_succ 88 (t+1)]
    exact ⟨A × B,inferInstance,inferInstance,_,_,product h g (Nat.one_le_pow _ _ (by decide))
      (Nat.one_le_pow _ _ (by decide)) (by decide) (by decide) (Nat.pow_le_pow_left (by decide) _)⟩
end Biclique
