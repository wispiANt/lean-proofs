module

public import PachTardos.Lift

@[expose] public section
noncomputable section
namespace PT.W
open Finset
variable {n t m : ℕ} {b : Sizes n} {x y z : Word b} {A B : Row b}
  {i : Fin n} {a : Fin (b i)} {I : Finset (Fin n)}

open Function

def move (z : Word b) (i : Fin n) (a : Fin (b i)) (A : Row b) (x : Word b) :=
  if x i = a ∧ update x i (z i) ∉ A then update x i (z i) else x

def compress (z : Word b) (i : Fin n) (a : Fin (b i)) (A : Row b) :=
  A.image (move z i a A)

lemma inj_move : Set.InjOn (move z i a A) ↑A := by
  intro x hx y hy he
  simp only [mem_coe] at hx hy
  unfold move at he
  split at he <;> rename_i h <;> split at he <;> rename_i k
  · funext j
    by_cases hj : j = i
    · subst j; exact h.1.trans k.1.symm
    · simpa [update_of_ne hj] using congrFun he j
  · exact (h.2 (he.symm ▸ hy)).elim
  · exact (k.2 (he ▸ hx)).elim
  · exact he

@[simp] lemma card_compress : (compress z i a A).card = A.card :=
  card_image_of_injOn inj_move

lemma symm (h : agree t A B) : agree t B A := by
  intro y hy x hx
  simpa only [eq_comm] using h x hx y hy

lemma one_move (h : agree t A B) (hx : x ∈ A) (hy : y ∈ B)
    (hk : ¬ (y i = x i ∧ update y i (z i) ∉ B)) :
    t ≤ (same (update x i (z i)) y).card := by
  by_cases he : y i = x i
  · have hm : update y i (z i) ∈ B := by by_contra hn; exact hk ⟨he,hn⟩
    refine (h x hx _ hm).trans (card_le_card ?_)
    intro j hj
    rw [mem_same]
    change j ∈ same x _ at hj
    rw [mem_same] at hj
    by_cases e : j = i
    · subst j; simp at hj ⊢; exact hj.symm.trans he.symm
    · simpa [update_of_ne e] using hj
  · refine (h x hx y hy).trans (card_le_card ?_)
    intro j hj
    have e := (mem_filter.mp hj).2
    by_cases hj' : j = i
    · subst j; exact (he e.symm).elim
    exact mem_same.mpr (by rw [update_of_ne hj',e])

lemma comp_agree (h : agree t A B) : agree t (compress z i a A) (compress z i a B) := by
  intro x hx0 y hy0
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hx0
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hy0
  change t ≤ (same (move _ _ _ _ _) (move _ _ _ _ _)).card
  unfold move
  split <;> rename_i h1 <;> split <;> rename_i h2
  · refine (h x hx y hy).trans (card_le_card ?_)
    intro j hj
    rw [mem_same]
    by_cases e : j = i
    · subst j; simp
    rw [update_of_ne e,update_of_ne e]
    exact (mem_filter.mp hj).2
  · exact one_move h hx hy (by rwa [h1.1])
  · simpa only [same,eq_comm] using
      (one_move (z := z) (i := i) (symm h) hy hx (by rwa [h2.1]))
  · exact h x hx y hy

def load (z : Word b) (A : Row b) := ∑ x ∈ A, dist univ x z

lemma move_lt (hx : x ∈ A) (hh : x i = a ∧ update x i (z i) ∉ A) :
    dist univ (move z i a A x) z < dist univ x z := by
  rw [move,if_pos hh]
  have he : x i ≠ z i := by
    intro e
    exact hh.2 (by rwa [← e,update_eq_self])
  apply card_lt_card
  constructor
  · intro j hj
    by_cases h : j = i
    · subst j; simp at hj
    simpa [update_of_ne h] using hj
  · intro hs
    have h := hs (show i ∈ univ.filter (fun j => x j ≠ z j) by simp [he])
    simp at h

lemma load_move (x : Word b) (hx : x ∈ A) :
    dist univ (move z i a A x) z ≤ dist univ x z := by
  by_cases h : x i = a ∧ update x i (z i) ∉ A
  · exact (move_lt hx h).le
  simp [move,h]

lemma load_le : load z (compress z i a A) ≤ load z A := by
  rw [load,compress,sum_image inj_move]
  exact sum_le_sum load_move

lemma load_lt (hx : x ∈ A) (hh : update x i (z i) ∉ A) :
    load z (compress z i (x i) A) < load z A := by
  rw [load,compress,sum_image inj_move]
  exact sum_lt_sum load_move ⟨x,hx,move_lt hx ⟨rfl,hh⟩⟩

def Stable (z : Word b) (A : Row b) := ∀ x ∈ A, ∀ i, update x i (z i) ∈ A

theorem induction (z : Word b) (R : Row b → Row b → Prop)
    (base : ∀ X Y, agree t X Y → Stable z X → Stable z Y → R X Y)
    (step : ∀ X Y, agree t X Y → ∀ i a, a ≠ z i →
      R (compress z i a X) (compress z i a Y) → R X Y)
    (h : agree t A B) : R A B := by
  induction d : load z A + load z B using Nat.strong_induction_on generalizing A B with
  | ind d ih =>
    have aux (i) (a : Fin (b i)) (ha : a ≠ z i)
        (hh : load z (compress z i a A) < load z A ∨ load z (compress z i a B) < load z B) :
        R A B := by
      have h1 := load_le (z := z) (i := i) (a := a) (A := A)
      have h2 := load_le (z := z) (i := i) (a := a) (A := B)
      refine step A B h i a ha (ih _ ?_ (comp_agree h) rfl)
      omega
    by_cases hA : Stable z A
    · by_cases hB : Stable z B
      · exact base A B h hA hB
      unfold Stable at hB
      push Not at hB
      obtain ⟨x,hx,i,hi⟩ := hB
      exact aux i (x i) (fun e => hi (by rwa [← e,update_eq_self])) (.inr (load_lt hx hi))
    unfold Stable at hA
    push Not at hA
    obtain ⟨x,hx,i,hi⟩ := hA
    exact aux i (x i) (fun e => hi (by rwa [← e,update_eq_self])) (.inl (load_lt hx hi))

def records (z : Word b) (A : Row b) := A.image fun x => same x z

lemma sub_lift : A ⊆ lift z (records z A) := fun x hx =>
  mem_lift.mpr (mem_image.mpr ⟨x,hx,rfl⟩)

lemma Stable.vary (hs : Stable z A) (hx : x ∈ A) (S : Finset (Fin n)) :
    (fun j => if j ∈ S then z j else x j) ∈ A := by
  induction S using Finset.induction_on with
  | empty => simpa using hx
  | @insert i S _ ih =>
    convert hs _ ih i using 1
    funext j
    by_cases h : j = i
    · subst j; simp
    simp [h]

lemma records_cross (hs : Stable z A) (h : agree t A B) :
    cross t (records z A) (records z B) := by
  intro X hX Y hY
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hX
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hY
  refine (h _ (hs.vary hx (same x y)) y hy).trans (card_le_card ?_)
  intro i hi
  simp only [mem_filter,mem_univ,true_and,mem_same] at hi
  simp only [mem_inter,mem_same]
  split at hi
  · rename_i e; exact ⟨e.trans hi.symm,hi.symm⟩
  · contradiction
end PT.W
