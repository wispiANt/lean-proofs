module
-- Adapted from positive-drift-product/Many (Apache 2.0, revision b69371785baa3823f46c8fb8cc584c3c501b9a66).
-- Union, Prefix and Weight restricted to the primitives needed by Shift and Sections.
public import Critical.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Fin.SuccPred
@[expose] public section
open Finset
namespace EF
variable {n r t u l : ℕ}

def UnionBound (u : ℕ) (F : Fin r → Family n) : Prop :=
  ∀ X : Fin r → PointSet n, (∀ i, X i ∈ F i) → (univ.biUnion X).card ≤ u

def dual (F : Family n) : Family n := F.image (fun X => Xᶜ)

@[simp] theorem mem_dual {X : PointSet n} {F : Family n} : X ∈ dual F ↔ Xᶜ ∈ F := by
  simp only [dual, mem_image]
  exact ⟨fun ⟨Y,hy,e⟩ => by rw [← e,compl_compl]; exact hy,
    fun h => ⟨_,h,compl_compl _⟩⟩

@[simp] theorem dual_dual (F : Family n) : dual (dual F) = F := by ext; simp

@[simp] theorem card_dual (F : Family n) : (dual F).card = F.card :=
  card_image_of_injective _ (fun X Y h => by simpa using congrArg (fun Z : PointSet n => Zᶜ) h)

theorem cross_iff (ht : t ≤ n) (F : Fin r → Family n) :
    Cross t F ↔ UnionBound (n-t) (fun i => dual (F i)) := by
  constructor
  · intro h X hx
    have hh := h (fun i => (X i)ᶜ) (fun i => mem_dual.mp (hx i))
    rw [show (univ.filter fun x => ∀ i, x ∈ (X i)ᶜ) = (univ.biUnion X)ᶜ by ext; simp,
      card_compl, Fintype.card_fin] at hh
    have := card_finset_fin_le (univ.biUnion X)
    omega
  · intro h X hx
    have hh := h (fun i => (X i)ᶜ) (fun i => by simpa using hx i)
    rw [show (univ.filter fun x => ∀ i, x ∈ X i) =
      (univ.biUnion fun i => (X i)ᶜ)ᶜ by ext; simp, card_compl, Fintype.card_fin]
    omega

def ball (C : PointSet n) (a : ℕ) : Family n :=
  univ.filter fun X => (X ∩ C).card ≤ a

@[simp] theorem mem_ball {X C : PointSet n} {a : ℕ} :
    X ∈ ball C a ↔ (X ∩ C).card ≤ a := by simp [ball]

@[simp] theorem dual_omissions (C : PointSet n) (a : ℕ) :
    dual (omissions C a) = ball C a := by
  ext X
  simp [omissions, Finset.sdiff_eq_inter_compl, inter_comm]

theorem balls_union (C : PointSet n) (a : Fin r → ℕ)
    (h : n-C.card + ∑ i, a i ≤ u) : UnionBound u (fun i => ball C (a i)) := by
  intro X hx
  have sub : univ.biUnion X ⊆ Cᶜ ∪ univ.biUnion (fun i => X i ∩ C) := by
    intro x he
    obtain ⟨i,hi,hm⟩ := mem_biUnion.mp he
    by_cases hc : x ∈ C
    · exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hm,hc⟩⟩))
    exact mem_union.mpr (.inl (mem_compl.mpr hc))
  refine (card_le_card sub).trans ((card_union_le _ _).trans (le_trans ?_ h))
  rw [card_compl, Fintype.card_fin]
  exact Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum fun i _ => mem_ball.mp (hx i))) _

def down (F : Family n) := F.biUnion fun X => X.powerset

@[simp] theorem mem_down {X : PointSet n} {F : Family n} :
    X ∈ down F ↔ ∃ Y ∈ F, X ⊆ Y := by simp [down]

theorem UnionBound.downward {F : Fin r → Family n} (h : UnionBound u F) :
    UnionBound u (fun i => down (F i)) := by
  intro X hx
  choose Y hy hsub using fun i => mem_down.mp (hx i)
  refine (card_le_card ?_).trans (h Y hy)
  intro x hx'
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx'
  exact mem_biUnion.mpr ⟨i,hi,hsub i hx⟩

end EF
open Finset
namespace EF
variable {r n u : ℕ} {X : Fin r → PointSet n}
def Right (G : Family n) : Prop :=
  ∀ A ∈ G, ∀ i ∈ A, ∀ j : Fin n, i < j → j ∉ A → insert j (A.erase i) ∈ G
variable {R : Type} [CommSemiring R]
def weight (w : R) (F : Family n) := ∑ X ∈ F, w^X.card

@[simp] theorem weight_one (F : Family n) : weight (1 : ℕ) F = F.card := by
  simp [weight]
end EF
open Finset
namespace EF
variable {r n u : ℕ} {x y : Fin n} {A B : PointSet n} {G : Family n}

def Downward (G : Family n) : Prop := ∀ A ∈ G, ∀ B ⊆ A, B ∈ G

def move (x y : Fin n) (A : PointSet n) := insert y (A.erase x)

def Shifts (x y : Fin n) (G : Family n) (A : PointSet n) :=
  x ∈ A ∧ y ∉ A ∧ move x y A ∉ G

instance (x y : Fin n) (G : Family n) (A : PointSet n) : Decidable (Shifts x y G A) := by
  unfold Shifts; infer_instance

def step (x y : Fin n) (G : Family n) (A : PointSet n) :=
  if Shifts x y G A then move x y A else A

def shift (x y : Fin n) (G : Family n) := G.image (step x y G)

theorem move_back (hx : x ∈ A) (hy : y ∉ A) : move y x (move x y A) = A := by
  unfold move
  rw [erase_insert (fun h => hy (mem_erase.mp h).2),insert_erase hx]

theorem step_inj (x y : Fin n) (G : Family n) :
    Set.InjOn (step x y G) (G : Set (PointSet n)) := by
  intro A ha B hb he
  change A ∈ G at ha
  change B ∈ G at hb
  unfold step at he
  split at he <;> split at he
  · rename_i h k
    rw [← move_back h.1 h.2.1,he,move_back k.1 k.2.1]
  · rename_i h _
    exact False.elim (h.2.2 (he.symm ▸ hb))
  · rename_i _ k
    exact False.elim (k.2.2 (he ▸ ha))
  · exact he

theorem card_step (x y : Fin n) (G : Family n) (A : PointSet n) :
    (step x y G A).card = A.card := by
  unfold step
  split
  · rename_i h
    rw [move,card_insert_of_notMem (fun he => h.2.1 (mem_erase.mp he).2),card_erase_add_one h.1]
  rfl

theorem weight_shift {R : Type} [CommSemiring R] (w : R) (x y : Fin n) (G : Family n) :
    weight w (shift x y G) = weight w G := by
  unfold weight shift
  rw [sum_image (step_inj x y G)]
  exact sum_congr rfl fun A _ => by rw [card_step]

theorem UnionBound.shift_all {F : Fin r → Family n} (h : UnionBound u F) (hxy : x < y) :
    UnionBound u (fun i => shift x y (F i)) := by
  intro Y hy
  choose X hx he using fun i => mem_image.mp (hy i)
  let U := univ.biUnion X
  let V := univ.biUnion Y
  have hu : U.card ≤ u := h X hx
  have old (z : Fin n) (hz : z ∈ V) (hne : z ≠ y) : z ∈ U := by
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
    refine mem_biUnion.mpr ⟨i,hi,?_⟩
    rw [← he i,step] at hz
    split at hz
    · exact (mem_erase.mp ((mem_insert.mp hz).resolve_left hne)).2
    exact hz
  by_cases hv : y ∈ V ∧ y ∉ U
  · obtain ⟨j,_,hj⟩ := mem_biUnion.mp hv.1
    have hj' : Shifts x y (F j) (X j) := by
      by_contra hn
      rw [← he j,step,ite_eq_right hn] at hj
      exact hv.2 (mem_biUnion.mpr ⟨j,mem_univ _,hj⟩)
    have hxU : x ∈ U := mem_biUnion.mpr ⟨j,mem_univ _,hj'.1⟩
    by_cases hxV : x ∈ V
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hxV
      have hi' : ¬ Shifts x y (F i) (X i) := by
        intro hs
        rw [← he i,step,ite_eq_left hs] at hi
        simp [move,hxy.ne] at hi
      rw [← he i,step,ite_eq_right hi'] at hi
      have hij : j ≠ i := by rintro rfl; contradiction
      have hm : move x y (X i) ∈ F i := by
        by_contra hn
        exact hi' ⟨hi,fun h => hv.2 (mem_biUnion.mpr ⟨i,mem_univ _,h⟩),hn⟩
      let Z := Function.update X i (move x y (X i))
      have hz (k) : Z k ∈ F k := by
        by_cases hk : k = i
        · subst k; simpa [Z] using hm
        simpa [Z,hk] using hx k
      refine (card_le_card ?_).trans (h Z hz)
      intro z hz'
      by_cases zy : z = y
      · subst z; exact mem_biUnion.mpr ⟨i,mem_univ _,by simp [Z,move]⟩
      by_cases zx : z = x
      · subst z; exact mem_biUnion.mpr ⟨j,mem_univ _,by simpa [Z,hij] using hj'.1⟩
      obtain ⟨k,hk,hzk⟩ := mem_biUnion.mp (old z hz' zy)
      refine mem_biUnion.mpr ⟨k,hk,?_⟩
      by_cases hki : k = i
      · subst k; simp [Z,move,zx,hzk]
      simpa [Z,hki] using hzk
    · have sub : V ⊆ insert y (U.erase x) := by
        intro z hz
        by_cases heq : z = y
        · simp [heq]
        exact mem_insert.mpr (.inr (mem_erase.mpr ⟨fun e => hxV (e ▸ hz),old z hz heq⟩))
      exact (card_le_card sub).trans ((card_insert_le _ _).trans
        ((card_erase_add_one hxU).trans_le hu))
  · refine (card_le_card (show V ⊆ U from ?_)).trans hu
    intro z hz
    by_cases e : z = y
    · subst z; by_contra hn; exact hv ⟨hz,hn⟩
    exact old z hz e

theorem step_stays (ha : A ∈ G) (hs : ¬ Shifts x y G A) : A ∈ shift x y G :=
  mem_image.mpr ⟨A,ha,ite_eq_right hs⟩

theorem moved_mem (ha : A ∈ G) (hx : x ∈ A) (hy : y ∉ A) : move x y A ∈ shift x y G := by
  by_cases hm : move x y A ∈ G
  · exact step_stays hm (fun h => h.2.1 (mem_insert_self _ _))
  exact mem_image.mpr ⟨A,ha,ite_eq_left ⟨hx,hy,hm⟩⟩

theorem Downward.shift (hg : Downward G) (hxy : x < y) : Downward (EF.shift x y G) := by
  intro B hb D hd
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hb
  unfold step at hd
  split at hd
  · rename_i hs
    by_cases hy : y ∈ D
    · have sub : move y x D ⊆ A := by
        intro z hz
        rcases mem_insert.mp hz with e|he
        · exact e.symm ▸ hs.1
        exact (mem_erase.mp ((mem_insert.mp (hd (mem_erase.mp he).2)).resolve_left
          (mem_erase.mp he).1)).2
      have hx : x ∉ D := fun h => by simpa [move,hxy.ne] using hd h
      have he := moved_mem (hg _ ha _ sub) (mem_insert_self _ _)
        (show y ∉ move y x D by simp [move,hxy.ne'])
      rwa [move_back hy hx] at he
    · have sub : D ⊆ A := by
        intro z hz
        exact (mem_erase.mp ((mem_insert.mp (hd hz)).resolve_left
          (fun e => hy (e ▸ hz)))).2
      apply step_stays (hg _ ha _ sub)
      intro h
      simpa [move,hxy.ne] using hd h.1
  · rename_i hs
    apply step_stays (hg _ ha _ hd)
    intro h
    have hm : move x y A ∈ G := by
      by_cases hy : y ∈ A
      · exact hg _ ha _ (insert_subset hy (erase_subset _ _))
      by_contra hn
      exact hs ⟨hd h.1,hy,hn⟩
    exact h.2.2 (hg _ hm _ (insert_subset_insert y (erase_subset_erase x hd)))

def labelSum (A : PointSet n) := ∑ z ∈ A, z.val

theorem step_increase (hxy : x < y) (hs : Shifts x y G A) :
    labelSum A < labelSum (step x y G A) := by
  unfold labelSum step
  rw [ite_eq_left hs,move,sum_insert (fun h => hs.2.1 (mem_erase.mp h).2),
    ← add_sum_erase A _ hs.1]
  exact Nat.add_lt_add_right hxy _

def potential (G : Family n) := ∑ A ∈ G, labelSum A

theorem potential_shift (hxy : x < y) (G : Family n) :
    potential G ≤ potential (shift x y G) ∧
    (potential G = potential (shift x y G) → ∀ A ∈ G, x ∈ A → y ∉ A → move x y A ∈ G) := by
  unfold potential shift
  rw [sum_image (step_inj x y G)]
  have le (A : PointSet n) (_ : A ∈ G) : labelSum A ≤ labelSum (step x y G A) := by
    by_cases hs : Shifts x y G A
    · exact (step_increase hxy hs).le
    rw [step,ite_eq_right hs]
  refine ⟨sum_le_sum le,?_⟩
  intro he A ha hx hy
  by_contra hn
  exact (sum_lt_sum le ⟨A,ha,step_increase hxy ⟨hx,hy,hn⟩⟩).ne he

inductive Reachable (F : Fin r → Family n) : (Fin r → Family n) → Prop where
  | refl : Reachable F F
  | next {G : Fin r → Family n} {x y : Fin n} (h : Reachable F G) (hxy : x < y) :
    Reachable F (fun i => shift x y (G i))

theorem shift_exists (F : Fin r → Family n) :
    ∃ G : Fin r → Family n, Reachable F G ∧ ∀ i, Right (G i) := by
  classical
  let T := univ.filter (Reachable F)
  have hf : F ∈ T := mem_filter.mpr ⟨mem_univ _,Reachable.refl⟩
  obtain ⟨G,hg,hmax⟩ := exists_max_image T (fun G => ∑ i, potential (G i)) ⟨F,hf⟩
  have h := (mem_filter.mp hg).2
  refine ⟨G,h,?_⟩
  intro i A ha x hx y hxy hy
  have hm := hmax (fun j => shift x y (G j)) (mem_filter.mpr ⟨mem_univ _,h.next hxy⟩)
  apply (potential_shift hxy (G i)).2 _ A ha hx hy
  refine le_antisymm (potential_shift hxy _).1 (le_of_not_gt fun hlt => ?_)
  exact (not_lt_of_ge hm) (sum_lt_sum (fun j _ => (potential_shift hxy (G j)).1)
    ⟨i,mem_univ _,hlt⟩)

theorem Reachable.invariants {F G : Fin r → Family n} (h : Reachable F G)
    (hu : UnionBound u F) (hd : ∀ i, Downward (F i)) {R : Type} [CommSemiring R] (w : R) :
    UnionBound u G ∧ (∀ i, Downward (G i)) ∧ ∀ i, weight w (G i) = weight w (F i) := by
  induction h with
  | refl => exact ⟨hu,hd,fun _ => rfl⟩
  | next _ hxy ih =>
    exact ⟨ih.1.shift_all hxy,fun i => (ih.2.1 i).shift hxy,
      fun i => (weight_shift _ _ _ _).trans (ih.2.2 i)⟩
end EF
open Finset
namespace EF
variable {n r t u : ℕ}
def liftSet (A : PointSet n) := A.map Fin.castSuccEmb
def withLast (A : PointSet n) := insert (Fin.last n) (liftSet A)
def absent (F : Family (n+1)) : Family n := univ.filter fun A => liftSet A ∈ F
def present (F : Family (n+1)) : Family n := univ.filter fun A => withLast A ∈ F

variable {A B : PointSet n} {F : Family (n+1)}

@[simp] theorem last_out (A : PointSet n) : Fin.last n ∉ liftSet A := by
  simp [liftSet,Fin.castSucc_ne_last]

@[simp] theorem cast_in {x : Fin n} : x.castSucc ∈ liftSet A ↔ x ∈ A :=
  mem_map' (f := Fin.castSuccEmb)

@[simp] theorem mem_absent : A ∈ absent F ↔ liftSet A ∈ F := by simp [absent]
@[simp] theorem mem_present : A ∈ present F ↔ withLast A ∈ F := by simp [present]

theorem lift_inj : Function.Injective (liftSet (n := n)) := by
  intro A B he
  ext x
  rw [← cast_in,he,cast_in]

theorem withLast_inj : Function.Injective (withLast (n := n)) := by
  intro A B he
  apply lift_inj
  simpa [withLast,erase_insert (last_out _)] using congrArg (fun S => S.erase (Fin.last n)) he

theorem split_set (X : PointSet (n+1)) :
    ∃ A : PointSet n, X = liftSet A ∨ X = withLast A := by
  let A := univ.filter fun x : Fin n => x.castSucc ∈ X
  have he : X.erase (Fin.last n) = liftSet A := by
    ext x
    by_cases hx : x = Fin.last n
    · subst x; simp
    obtain ⟨y,rfl⟩ := Fin.eq_castSucc_of_ne_last hx
    simp [A,hx]
  refine ⟨A,?_⟩
  by_cases hx : Fin.last n ∈ X
  · right; rw [withLast,← he,insert_erase hx]
  left; rwa [erase_eq_of_notMem hx] at he

theorem split_family (F : Family (n+1)) :
    F = (absent F).image liftSet ∪ (present F).image withLast := by
  ext X
  rw [mem_union,mem_image,mem_image]
  constructor
  · intro hx
    obtain ⟨A,rfl|rfl⟩ := split_set X
    · exact Or.inl ⟨A,mem_absent.mpr hx,rfl⟩
    exact Or.inr ⟨A,mem_present.mpr hx,rfl⟩
  · rintro (⟨A,ha,rfl⟩|⟨A,ha,rfl⟩)
    · exact mem_absent.mp ha
    exact mem_present.mp ha

theorem section_weight {R : Type} [CommSemiring R] (w : R) (F : Family (n+1)) :
    weight w F = weight w (absent F) + w * weight w (present F) := by
  have dis : Disjoint ((absent F).image liftSet) ((present F).image withLast) := by
    apply disjoint_left.mpr
    intro X hx hy
    obtain ⟨A,_,rfl⟩ := mem_image.mp hx
    obtain ⟨B,_,he⟩ := mem_image.mp hy
    exact last_out A (he ▸ (show Fin.last n ∈ withLast B from mem_insert_self _ _))
  unfold weight
  conv_lhs => rw [split_family F]
  rw [sum_union dis,sum_image lift_inj.injOn,sum_image withLast_inj.injOn,mul_sum]
  simp [withLast,card_insert_of_notMem (last_out _),pow_succ',show ∀ A : PointSet n,
    (liftSet A).card = A.card from fun A => card_map _]

theorem section_card (F : Family (n+1)) : F.card = (absent F).card + (present F).card := by
  simpa using section_weight (1 : ℕ) F

theorem Downward.nested (hd : Downward F) : present F ⊆ absent F :=
  fun _ ha => mem_absent.mpr (hd _ (mem_present.mp ha) _ (subset_insert _ _))

theorem Downward.absent (hd : Downward F) : Downward (EF.absent F) :=
  fun _ ha _ hb => mem_absent.mpr (hd _ (mem_absent.mp ha) _ (map_subset_map.mpr hb))

theorem Downward.present (hd : Downward F) : Downward (EF.present F) :=
  fun _ ha _ hb => mem_present.mpr (hd _ (mem_present.mp ha) _
    (insert_subset_insert _ (map_subset_map.mpr hb)))

theorem UnionBound.sections {G : Fin r → Family (n+1)} (h : UnionBound (u+1) G)
    (j : Fin r) : UnionBound u (fun i => if i = j then present (G i) else absent (G i)) := by
  intro X hx
  let Y := fun i => if i = j then withLast (X i) else liftSet (X i)
  have hy (i) : Y i ∈ G i := by
    specialize hx i
    by_cases e : i = j <;> simp [Y,e] at hx ⊢ <;> exact hx
  have sub : withLast (univ.biUnion X) ⊆ univ.biUnion Y := by
    intro x he
    rcases mem_insert.mp he with rfl | hx'
    · exact mem_biUnion.mpr ⟨j,mem_univ _,by simp [Y,withLast]⟩
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hx'
    obtain ⟨i,hi,hzi⟩ := mem_biUnion.mp hz
    refine mem_biUnion.mpr ⟨i,hi,?_⟩
    unfold Y
    split
    · exact mem_insert_of_mem (mem_map.mpr ⟨z,hzi,rfl⟩)
    exact mem_map.mpr ⟨z,hzi,rfl⟩
  have hh := (card_le_card sub).trans (h Y hy)
  rw [withLast,card_insert_of_notMem (last_out _),liftSet,card_map] at hh
  omega

theorem lift_cover (C : PointSet n) (a : ℕ) (he : present F = absent F)
    (h : absent F ⊆ ball C a) : F ⊆ ball (liftSet C) a := by
  intro X hx
  obtain ⟨A,rfl|rfl⟩ := split_set X
  · rw [mem_ball,liftSet,liftSet,← map_inter,card_map]
    exact mem_ball.mp (h (mem_absent.mpr hx))
  · have ha := mem_present.mpr hx
    rw [he] at ha
    have eq : withLast A ∩ liftSet C = liftSet A ∩ liftSet C := by
      ext x
      by_cases hx : x = Fin.last n
      · subst x; simp
      simp [withLast]
    rw [mem_ball,eq,liftSet,liftSet,← map_inter,card_map]
    exact mem_ball.mp (h ha)
theorem down_contains (F : Family n) : F ⊆ down F :=
  fun X hx => mem_down.mpr ⟨X,hx,Subset.rfl⟩

theorem down_closed (F : Family n) : Downward (down F) := by
  intro X hx Y hy
  obtain ⟨Z,hz,hs⟩ := mem_down.mp hx
  exact mem_down.mpr ⟨Z,hz,hy.trans hs⟩

def slice (G : Fin r → Family (n+1)) (j i : Fin r) :=
  if i = j then present (G i) else absent (G i)

end EF
