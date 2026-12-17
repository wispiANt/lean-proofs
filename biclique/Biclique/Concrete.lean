module
public import Biclique.Match
public import Biclique.Sampling
@[expose] public section
namespace Biclique.Menu.Quotas
open Finset Permutation
open scoped Classical
noncomputable section
variable {B : Type} [Fintype B] {X Y : Family B}
  {C r R s k : ℕ} (Q : Quotas X C r R k)

def kind : Q.Group → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

def quota (v : B) (t : Fin 3) : ℕ :=
  if t = 0 then Q.c₀ v else if t = 1 then Q.c₁ v else Q.c₄ v

def pool (t : Fin 3) := univ.filter fun g => Q.kind g = t

def W := typed Q.kind Q.kind

theorem typed_iff {A K : Type} [Fintype (A ≃ A)] (a : A → K) (p : A ≃ A) :
    p ∈ typed a a ↔ ∀ x, a (p x) = a x := by simp [typed]

omit [Fintype B] in
theorem mem_W (p : Q.Group ≃ Q.Group) : p ∈ Q.W ↔ ∀ x, Q.kind (p x) = Q.kind x :=
  typed_iff _ _

omit [Fintype B] in
theorem W_pos : Q.W.Nonempty :=
  ⟨Equiv.refl _,(Q.mem_W _).mpr fun _ => rfl⟩

def slotsAt (v : B) : Finset Q.Group :=
  if h : ∃ H : Finset Q.Group, ∀ t, (H.filter fun g => Q.kind g = t).card = Q.quota v t then
    h.choose else ∅

def samples (b : B → ℕ) (v : B) : Sampling.Sample (Fin (b v)) Q.W :=
  Classical.choice (Sampling.sample Q.W_pos)

def draw (b : B → ℕ) (i : Σ v, Fin (b v)) := (Q.samples b i.1).draw i.2

def labels (b : B → ℕ) (i : Σ v, Fin (b v)) := (Q.slotsAt i.1).image (Q.draw b i)

def menu (b : B → ℕ) (i : Σ v, Fin (b v)) :=
  univ.filter fun c : Q.Color => c.1 ∈ Q.labels b i

omit [Fintype B] in
theorem valid (b : B → ℕ) (i : Σ v, Fin (b v)) : Q.draw b i ∈ Q.W :=
  (Q.samples b i.1).valid i.2

omit [Fintype B] in
theorem mem_menu (b : B → ℕ) (i : Σ v, Fin (b v)) (c : Q.Color) :
    c ∈ Q.menu b i ↔ c.1 ∈ Q.labels b i := by simp [menu]

omit [Fintype B] in
theorem pool_sizes :
    (Q.pool 0).card = Q.n₀ ∧ (Q.pool 1).card = Q.n₁ ∧ (Q.pool 2).card = Q.n₄ := by
  have zero : Q.pool 0 = (univ : Finset (Fin Q.n₀)).image Sum.inl := by
    ext g
    rw [pool,mem_filter]
    rcases g with i|i|i <;> simp [kind]
  have one : Q.pool 1 = (univ : Finset (Fin Q.n₁)).image (fun i => Sum.inr (Sum.inl i)) := by
    ext g
    rw [pool,mem_filter]
    rcases g with i|i|i <;> simp [kind]
  have four : Q.pool 2 = (univ : Finset (Fin Q.n₄)).image (fun i => Sum.inr (Sum.inr i)) := by
    ext g
    rw [pool,mem_filter]
    rcases g with i|i|i <;> simp [kind]
  rw [zero,one,four,card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ (show Function.Injective (fun i : Fin Q.n₁ => (Sum.inr (Sum.inl i) : Q.Group)) from Sum.inr_injective.comp Sum.inl_injective),
    card_image_of_injective _ (show Function.Injective (fun i : Fin Q.n₄ => (Sum.inr (Sum.inr i) : Q.Group)) from Sum.inr_injective.comp Sum.inr_injective)]
  simp

omit [Fintype B] in
theorem balanced (t : Fin 3) : Balanced X C r (Q.pool t).card (fun v => Q.quota v t) := by
  have ht : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases ht with rfl|rfl|rfl
  · rw [Q.pool_sizes.1]; exact Q.zero
  · rw [Q.pool_sizes.2.1]; exact Q.one
  · rw [Q.pool_sizes.2.2]; exact Q.four

omit [Fintype B] in
theorem slot_count (support : ∀ v, ∃ x, X x ∧ v ∈ x) (v : B) (t : Fin 3) :
    ((Q.slotsAt v).filter fun g => Q.kind g = t).card = Q.quota v t := by
  obtain ⟨x,hx,hv⟩ := support v
  have sub (a : Fin 3) : Q.quota v a ≤ (Q.pool a).card := by
    rw [← (Q.balanced a).total _ hx]
    exact single_le_sum (f := fun w => Q.quota w a) (fun _ _ => Nat.zero_le _) hv
  choose H hH hc using fun a => exists_subset_card_eq (sub a)
  have ok : ∃ T : Finset Q.Group, ∀ a, (T.filter fun g => Q.kind g = a).card = Q.quota v a := by
    refine ⟨univ.biUnion H, fun a => ?_⟩
    rw [← hc a]
    congr 1
    ext g
    constructor
    · intro h
      obtain ⟨hg,eq⟩ := mem_filter.mp h
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hg
      have e := (mem_filter.mp (hH j hj)).2
      rwa [← eq,e]
    · intro hg
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨a,mem_univ _,hg⟩,(mem_filter.mp (hH a hg)).2⟩
  rw [slotsAt,dite_eq_left ok]
  exact ok.choose_spec t

omit [Fintype B] in
theorem label_count (support : ∀ v, ∃ x, X x ∧ v ∈ x)
    (b : B → ℕ) (i : Σ v, Fin (b v)) (t : Fin 3) :
    ((Q.labels b i).filter fun g => Q.kind g = t).card = Q.quota i.1 t := by
  rw [← Q.slot_count support,labels]
  have h := (Q.mem_W _).mp (Q.valid b i)
  rw [filter_image]
  simp_rw [h]
  exact card_image_of_injective _ (Q.draw b i).injective

omit [Fintype B] in
theorem menu_card (support : ∀ v, ∃ x, X x ∧ v ∈ x)
    (b : B → ℕ) (i : Σ v, Fin (b v)) : (Q.menu b i).card = Q.width i.1 := by
  have eq : (Q.menu b i).card = ∑ g ∈ Q.labels b i, Q.length g := by
    rw [menu,← sum_card_fiberwise_eq_card_filter _ _ Sigma.fst]
    exact sum_congr rfl fun g _ => Q.fiber_size g
  have len (g : Q.Group) : Q.length g =
      (if Q.kind g = 0 then Q.L else 0) +
      (if Q.kind g = 1 then Q.L+1 else 0) +
      (if Q.kind g = 2 then Q.L+4 else 0) := by
    rcases g with g|g|g <;> simp [kind,length]
  rw [eq]
  simp only [len,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,Q.label_count support]
  simp [quota,width,mul_add]

omit [Fintype B] in
theorem quota_min (hC : 16 ≤ C) (v : B) (t : Fin 3) : 2 ≤ Q.quota v t := by
  have := ((Q.balanced t).bounds v).1
  omega

omit [Fintype B] in
theorem group_surj (hk : 2*(C*r) ≤ k) :
    Function.Surjective (Sigma.fst : Q.Color → Q.Group) := by
  have hl : 0 < Q.L := by
    by_contra! h
    have e : Q.L = 0 := by omega
    have := Q.base.2
    rw [e] at this
    linarith
  intro g
  have h : 0 < Q.length g := by rcases g with g|g|g <;> simp [length]; omega
  exact ⟨⟨g,⟨0,h⟩⟩,rfl⟩

variable (b : B → ℕ)
omit [Fintype B] in
theorem board_frequency (support : ∀ v, ∃ x, X x ∧ v ∈ x)
    (v : B) (large : 3*k + 4*s*Q.W.card ≤ 4*s*b v) (c : Q.Color) :
    3*k ≤ 8*r*s*(univ.filter fun j : Fin (b v) => c ∈ Q.menu b ⟨v,j⟩).card := by
  have h := Sampling.sampled_frequency Q.kind Q.kind (Q.slotsAt v) (r := r)
    (s := s) (k := k) (fun t => ?_) Q.W_pos (Q.samples b v) c.1 (by rw [Fintype.card_fin]; exact large)
  · refine h.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _,(Q.mem_menu _ _ _).mpr ?_⟩
    have hmem : ∃ x ∈ Q.slotsAt v, (Q.samples b v).draw j x = c.1 := by
      let : DecidableEq Q.Group := Classical.typeDecidableEq _
      exact mem_image.mp (mem_filter.mp hj).2
    exact mem_image.mpr hmem
  · have z := ((Q.balanced t).fraction v).1
    rw [← Q.slot_count support v t] at z
    refine le_trans (card_le_card ?_) (z.trans (Nat.mul_le_mul_left _ (card_le_card ?_)))
    · intro j hj
      refine mem_filter.mpr ?_
      let : DecidableEq (Fin 3) := Classical.typeDecidableEq _
      exact mem_filter.mp hj
    · intro j hj
      have m := mem_filter.mp hj
      let : DecidableEq (Fin 3) := Classical.typeDecidableEq _
      exact mem_filter.mpr m

omit [Fintype B] in
theorem board_avoidance (support : ∀ v, ∃ x, X x ∧ v ∈ x)
    (hC : 16 ≤ C) (hr : 0 < r) (hk : 2*(C*r) ≤ k) (v : B) (J : Finset Q.Group) :
    (univ.filter fun j : Fin (b v) => ¬ ∃ c ∈ Q.menu b ⟨v,j⟩, c.1 ∈ J).card * (C*r)^2 ≤
      b v * (C*r-J.card)^2 + Q.W.card*(C*r)^2 := by
  have hb : 0 < Fintype.card Q.Group := by rw [Q.group_count]; exact Nat.mul_pos (by omega) hr
  have q := Sampling.avoidance Q.kind Q.kind (Q.slotsAt v) (fun t => ?_) hb J (Q.samples b v)
  · have q' := q
    let eqG : DecidableEq Q.Group := Classical.typeDecidableEq _
    rw [Fintype.card_fin,card_compl,Q.group_count] at q'
    clear_value eqG
    clear eqG
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) q'
    intro j hj
    have no := (mem_filter.mp hj).2
    have skip (x : Q.Group) (hx : x ∈ Q.slotsAt v) : (Q.samples b v).draw j x ∉ J := by
      intro e
      obtain ⟨c,hc⟩ := Q.group_surj hk ((Q.samples b v).draw j x)
      exact no ⟨c,(Q.mem_menu _ _ _).mpr (mem_image.mpr ⟨x,hx,hc.symm⟩),hc ▸ e⟩
    let : DecidableEq Q.Group := Classical.typeDecidableEq _
    refine mem_filter.mpr ⟨mem_univ _,disjoint_left.mpr ?_⟩
    intro g hg
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
    exact skip x hx
  · have h := Q.quota_min hC v t
    rw [← Q.slot_count support] at h
    refine h.trans (card_le_card ?_)
    intro j hj
    have m := mem_filter.mp hj
    let : DecidableEq (Fin 3) := Classical.typeDecidableEq _
    exact mem_filter.mpr m

/-- Count a predicate on a second word by summing over its boards. -/
theorem over_count (y : Finset B) (P : (Σ v, Fin (b v)) → Prop) [DecidablePred P] :
    (univ.filter fun j : ↥(over (Sigma.fst : (Σ v, Fin (b v)) → B) y) => P j.val).card =
      ∑ v ∈ y, (univ.filter fun j : Fin (b v) => P ⟨v,j⟩).card := by
  let site : (Σ v, Fin (b v)) → B := Sigma.fst
  let T := univ.filter P
  have h : (univ.filter fun j : ↥(over site y) => P j.val).card =
      (T.filter fun i => site i ∈ y).card := by
    refine card_bij (fun j _ => j.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro j hj
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩,
        (mem_filter.mp j.property).2⟩
    intro i hi
    obtain ⟨hi,hiy⟩ := mem_filter.mp hi
    exact ⟨⟨i,mem_filter.mpr ⟨mem_univ _,hiy⟩⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,rfl⟩
  rw [h,← sum_card_fiberwise_eq_card_filter T y site]
  apply sum_congr rfl
  intro v _
  symm
  refine card_bij (fun j _ => ⟨v,j⟩) ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩,rfl⟩
  · intro j _ l _ h; simpa using h
  · rintro ⟨w,j⟩ h
    obtain ⟨h,hv⟩ := mem_filter.mp h
    change w = v at hv
    subst w
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,rfl⟩

theorem over_card (y : Finset B) :
    Fintype.card ↥(over (Sigma.fst : (Σ v, Fin (b v)) → B) y) = ∑ v ∈ y, b v := by
  simpa using over_count b y (fun _ => True)

theorem over_avoidance (support : ∀ v, ∃ x, X x ∧ v ∈ x)
    (hC : 16 ≤ C) (hr : 0 < r) (hk : 2*(C*r) ≤ k) (y : Finset B)
    (total : ∑ v ∈ y, b v = k) (J : Finset Q.Group) :
    (univ.filter fun j : ↥(over (Sigma.fst : (Σ v, Fin (b v)) → B) y) =>
      ¬ ∃ c ∈ Q.menu b j.val, c.1 ∈ J).card * (C*r)^2 ≤
      k * (C*r-J.card)^2 + Fintype.card B*Q.W.card*(C*r)^2 := by
  rw [over_count b y (fun i => ¬ ∃ c ∈ Q.menu b i, c.1 ∈ J),sum_mul]
  have h := sum_le_sum (s := y) (fun v _ => Q.board_avoidance b support hC hr hk v J)
  rw [sum_add_distrib,← sum_mul _ b,total,sum_const,smul_eq_mul,← mul_assoc] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ y.card_le_univ)) _)

theorem over_frequency (support : ∀ v, ∃ x, X x ∧ v ∈ x)
    (y : Finset B) (v : B) (vy : v ∈ y) (large : 3*k + 4*s*Q.W.card ≤ 4*s*b v)
    (c : Q.Color) :
    3*k ≤ 8*r*s*(univ.filter fun j : ↥(over (Sigma.fst : (Σ v, Fin (b v)) → B) y) =>
      j.val.1 = v ∧ c ∈ Q.menu b j.val).card := by
  refine (Q.board_frequency b support v large c).trans (Nat.mul_le_mul_left _ ?_)
  refine card_le_card_of_injOn (fun j => ⟨⟨v,j⟩,mem_filter.mpr ⟨mem_univ _,vy⟩⟩) ?_ ?_
  · exact fun j hj => mem_filter.mpr ⟨mem_univ _,rfl,(mem_filter.mp hj).2⟩
  · intro j _ j' _ h
    simpa using congrArg Subtype.val h

theorem matchData (support : ∀ v, ∃ x, X x ∧ v ∈ x)
    (sum : ∀ y, Y y → ∑ v ∈ y, b v = k)
    (large : ∀ v, 3*k + 4*s*Q.W.card ≤ 4*s*b v)
    (hC : 16 ≤ C) (hr : 0 < r) (hs : 0 < s)
    (hk : 2*(C*r) ≤ k) (hw : 6*r*R ≤ k)
    (big : 256*r*r*s*(1 + Fintype.card B*Q.W.card + (C*r)*(3+1024*r*r*s)) ≤ k) :
    MatchData Y Sigma.fst (Q.menu b) Sigma.fst r s k := by
  intro y hy
  obtain ⟨E,m,err,small,rounding,cutoff⟩ := Rows.parameters hr hs big
  refine ⟨E,m,?_,?_⟩
  case refine_2 =>
    intro v hv c
    refine (Q.over_frequency b support y v hv (large v) c).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro i hi
    have mh := mem_filter.mp hi
    let : DecidableEq Q.Color := Classical.typeDecidableEq _
    exact mem_filter.mpr mh
  rw [Q.group_count]
  refine ⟨(over_card b y).trans (sum y hy),Q.color_count,Q.group_count,
    Nat.mul_pos (by omega) hr,small,rounding,cutoff,?_,?_,?_,?_⟩
  · intro j
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (Q.fiber_bound j)
    intro i hi
    refine mem_filter.mpr ?_
    let : DecidableEq Q.Group := Classical.typeDecidableEq _
    exact mem_filter.mp hi
  · intro i
    rw [Q.menu_card support]
    exact Q.width_bound _ hw
  · intro i c hc d hd
    rw [Q.mem_menu,hd]
    exact (Q.mem_menu _ _ _).mp hc
  · intro J
    have h := Q.over_avoidance b support hC hr hk y (sum y hy) J
    let : DecidableEq Q.Group := Classical.typeDecidableEq _
    rw [card_compl,Q.group_count]
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (h.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ err) _))
    intro i hi
    have mh := mem_filter.mp hi
    clear this
    exact mem_filter.mpr mh

omit [Fintype B] in
theorem W_bound : Q.W.card ≤ (C*r).factorial := by
  refine Q.W.card_le_univ.trans_eq ?_
  rw [Fintype.card_perm,Q.group_count]

omit [Fintype B] in
theorem wide (support : ∀ v, ∃ x, X x ∧ v ∈ x) (le : R ≤ r)
    (i : Σ v, Fin (b v)) : k ≤ r*(Q.menu b i).card + r^2 := by
  rw [Q.menu_card support,Q.width_eq]
  linarith only [(Q.lengths i.1).1,Nat.mul_le_mul_left r le]

omit [Fintype B] in
theorem cell [Nonempty B] (support : ∀ v, ∃ x, X x ∧ v ∈ x)
    (nonempty : ∀ v, 0 < b v) (hw : 6*r*R ≤ k) (hk : 0 < k) :
    ∃ i, ∃ c, c ∈ Q.menu b i := by
  obtain ⟨v⟩ := ‹Nonempty B›
  let i : Σ v, Fin (b v) := ⟨v,⟨0,nonempty v⟩⟩
  refine ⟨i,card_pos.mp ?_⟩
  rw [Q.menu_card support]
  exact Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by omega) (Q.width_bound _ hw))

end
end Biclique.Menu.Quotas
