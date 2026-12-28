module

-- Adapted from EF.Shift and EF.Compression (Apache-2.0). Retain only right shifts.
public import FixedProof.Many.Prefix
public import FixedProof.Many.Weight

@[expose] public section

open Finset
namespace MEF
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
      rw [← he j,step,if_neg hn] at hj
      exact hv.2 (mem_biUnion.mpr ⟨j,mem_univ _,hj⟩)
    have hxU : x ∈ U := mem_biUnion.mpr ⟨j,mem_univ _,hj'.1⟩
    by_cases hxV : x ∈ V
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hxV
      have hi' : ¬ Shifts x y (F i) (X i) := by
        intro hs
        rw [← he i,step,if_pos hs] at hi
        simp [move,hxy.ne] at hi
      rw [← he i,step,if_neg hi'] at hi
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
  mem_image.mpr ⟨A,ha,if_neg hs⟩

theorem moved_mem (ha : A ∈ G) (hx : x ∈ A) (hy : y ∉ A) : move x y A ∈ shift x y G := by
  by_cases hm : move x y A ∈ G
  · exact step_stays hm (fun h => h.2.1 (mem_insert_self _ _))
  exact mem_image.mpr ⟨A,ha,if_pos ⟨hx,hy,hm⟩⟩

theorem Downward.shift (hg : Downward G) (hxy : x < y) : Downward (MEF.shift x y G) := by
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
  rw [if_pos hs,move,sum_insert (fun h => hs.2.1 (mem_erase.mp h).2),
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
    rw [step,if_neg hs]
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
end MEF
