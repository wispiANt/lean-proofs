module

public import PachTardos.Frozen

@[expose] public section
noncomputable section
namespace PT.W
open Finset
variable {n t m : ℕ} {b : Sizes n} {x y z : Word b} {A B : Row b}
  {i : Fin n} {a : Fin (b i)} {I : Finset (Fin n)}
variable {J E F : Finset (Fin n)} {u w : Word b} {r s : ℕ}
open Function
variable {j k : Fin n} {e f : ℕ}

variable {d : Fin (b k)} {v : Word b}

def Far (x y : Word b) := ∀ l ∉ binary b, y l ≠ x l

lemma matching (hx : x i = y i) (hy : x j = y j) : color i j x = color i j y := by
  rw [color,color,hx,hy]

namespace Layout
variable (g : Layout b i j k J t s)
include g

lemma spare : 2*s ≤ J.card := by have := g.size;have := g.many;omega

lemma paint (ha : compress u k d A = parity i j z s e)
    (hE : E ⊆ J) (v x w : Word b) (hc : E.card + fee i j v e = s) :
    ∃ y ∈ A, err J y z = E ∧ y i = v i ∧ y j = v j ∧ Far x y ∧ Far w y := by
  obtain ⟨r,hr⟩ := outside g.valid.2
    (show Pattern (binary b) x w from fun l hl e => (hl (mem_binary.mpr e)).elim)
  let q : Word b := fun l => if l ∈ binary b then v l else r l
  obtain ⟨p,hp,ho⟩ := realize g.valid.2 z q hE
  have hi : i ∉ J := fun h => not_left (b := b) (i := i) (j := j)
    (by rw [g.ord];exact mem_insert_of_mem h)
  have hj : j ∉ J := fun h => not_right (b := b) (i := i) (j := j)
    (by rw [g.ord];exact mem_insert_of_mem h)
  have hpi : p i = v i := by rw [ho i hi]; simp [q,g.bits.left]
  have hpj : p j = v j := by rw [ho j hj]; simp [q,g.bits.right]
  have hm : update p k (z k) ∈ compress u k d A := by
    have he : dist J p z = E.card := congrArg card hp
    rw [ha,mem_parity,g.ord,dist_insert g.out,(change_off _ _).dist_eq g.out,he,
      update_self,if_pos rfl,add_zero,(change_off _ _).fee_eq g.ik g.jk,
      fee,matching hpi hpj]
    exact hc.le
  obtain ⟨y,hy,hyy⟩ := preimage_off hm
  have he : Off k y p := fun l hl => (hyy l hl).trans (update_of_ne hl _ _)
  have hv (l) (hl : l ∉ binary b) : y l = r l := by
    have hn : l ∉ insert k J := by rw [← g.ord];exact fun e => hl (ordinary_sub e)
    simp only [mem_insert,not_or] at hn
    rw [he l hn.1,ho l hn.2];exact if_neg hl
  exact ⟨y,hy,(he.err_eq g.out).trans hp,(he i g.ik).trans hpi,(he j g.jk).trans hpj,
    fun l hl => by rw [hv l hl];exact (hr l hl).1,
    fun l hl => by rw [hv l hl];exact (hr l hl).2⟩

lemma others (hf : Far x y) (l) (hl : l ∉ insert k J) (he : x l = y l) : l = i ∨ l = j := by
  by_contra hn
  have h : l ∈ binary b := by by_contra e;exact hf l e he.symm
  rw [← g.ord] at hl
  exact hl (mem_erase.mpr ⟨fun e => hn (.inr e),mem_erase.mpr ⟨fun e => hn (.inl e),h⟩⟩)

lemma force_both (h : agree t A B) (hx : x ∈ A) (hy : y ∈ B) (hf : Far x y)
    (hd : Disjoint (err J x z) (err J y z))
    (hm : dist J x z + dist J y z + 1 = 2*s)
    (hi : y i ≠ x i) (hj : y j ≠ x j) : x k = y k := by
  refine force h hx hy ?_ hd ?_
  · change (err J x z).card + (err J y z).card + 1 = 2*s at hm
    have := g.size
    omega
  intro l hl e
  rcases g.others hf l hl e with rfl | rfl
  · exact hi e.symm
  exact hj e.symm

lemma force_one (h : agree t A B) (hx : x ∈ A) (hy : y ∈ B) (hf : Far x y)
    (hd : Disjoint (err J x z) (err J y z)) (hm : dist J x z + dist J y z = 2*s)
    (he : color i j x ≠ color i j y) : x k = y k := by
  by_contra hn
  obtain ⟨l,hl⟩ : ∃ l, ∀ m ∉ insert k J, x m = y m → m = l := by
    rcases g.bits.one_same he with ⟨_,hj⟩ | ⟨hi,_⟩
    · exact ⟨i,fun m e f => (g.others hf m e f).resolve_right fun eq => hj (eq ▸ f)⟩
    exact ⟨j,fun m e f => (g.others hf m e f).resolve_left fun eq => hi (eq ▸ f)⟩
  have hs : same x y ⊆ insert l (J \ (err J x z ∪ err J y z)) := by
    intro m h'
    have e := mem_same.mp h'
    by_cases hm' : m ∈ J
    · apply mem_insert_of_mem
      have hv : y m = z m := by
        by_contra hh
        exact disjoint_left.mp hd (mem_err.mpr ⟨hm',e ▸ hh⟩) (mem_err.mpr ⟨hm',hh⟩)
      simp [hm',e,hv]
    have hk : m ≠ k := by rintro rfl;contradiction
    exact mem_insert.mpr (.inl (hl m (by simp [hk,hm']) e))
  have hl' := ((h x hx y hy).trans (card_le_card hs)).trans (card_insert_le _ _)
  rw [card_sdiff_of_subset (union_subset err_sub err_sub),card_union_of_disjoint hd] at hl'
  change (err J x z).card + (err J y z).card = 2*s at hm
  have := g.size
  have := g.many
  omega
end Layout
end PT.W
