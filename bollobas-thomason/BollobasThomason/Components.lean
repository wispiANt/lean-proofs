module

public import BollobasThomason.Saturation

@[expose] public section
noncomputable section
open Finset
namespace BollobasThomason
variable {V : Type*} [DecidableEq V] [Fintype V]
open scoped Classical
variable {I : Type*} [Fintype I] {E : I → Finset V} {w : I → ℝ} {k : ℕ}
variable {G : Finset V → Prop} {e B : Finset V}

lemma mem_active {x : V} : x ∈ active E w ↔ ∃ i, 0 < w i ∧ x ∈ E i := by
  simp [active]

lemma degree_active (hw : ∀ i, 0 ≤ w i) (B : Finset V) :
    degree E w B = degree E w (active E w ∩ B) := by
  apply sum_congr rfl
  intro i _
  rcases (hw i).eq_or_lt with z|p
  · simp [← z]
  have eq : Disjoint (E i) (active E w ∩ B) ↔ Disjoint (E i) B := by
    rw [disjoint_left,disjoint_left]
    exact ⟨fun h x hx hb => h hx (mem_inter.mpr ⟨mem_active.mpr ⟨i,p,hx⟩,hb⟩),
      fun h _ hx hb => h hx (mem_inter.mp hb).2⟩
  simp only [eq]

namespace Tight
variable (t : Tight G E w k)
include t

lemma has_edge : ∃ i, 0 < w i := by
  by_contra! h
  exact t.pw.not_ge (sum_nonpos fun i _ => h i)

lemma half : (∑ i, w i) ≤ 2 * target k E w := by
  unfold target
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have a : (2 : ℝ) ≤ k := by exact_mod_cast t.hk
  have b : (k : ℝ) ≤ (E i).card := by exact_mod_cast t.he i
  have s : 1 ≤ 2 * share k (E i).card := by
    unfold share
    rw [← mul_div_assoc,le_div_iff₀ (by linarith)]
    linarith
  linarith [mul_le_mul_of_nonneg_left s (t.hw i)]

lemma below : target k E w < ∑ i, w i := by
  have a (i : I) : share k (E i).card < 1 := by
    have h : (2 : ℝ) ≤ k := by exact_mod_cast t.hk
    have b : (k : ℝ) ≤ (E i).card := by exact_mod_cast t.he i
    unfold share
    rw [div_lt_iff₀ (by linarith)]
    linarith
  obtain ⟨i,hi⟩ := t.has_edge
  exact sum_lt_sum (fun j _ => mul_le_of_le_one_right (t.hw j) (a j).le)
    ⟨i,mem_univ _,mul_lt_of_lt_one_right hi (a i)⟩

lemma Y_ne {i : I} (hi : 0 < w i) : (Y G (E i)).Nonempty := by
  have := t.Y_size hi
  have := t.hk
  exact card_pos.mp (by omega)

lemma neighbor {x y : V} (h : G {x,y}) : x ∈ active E w := by
  by_contra hx
  apply t.single y
  apply t.mono (a := active E w ∩ {x,y})
  · intro v hv
    obtain ⟨ha,hb⟩ := mem_inter.mp hv
    rcases mem_insert.mp hb with rfl|u
    · contradiction
    · exact u
  rw [t.test, ← degree_active t.hw]
  exact (t.test _).mp h

lemma block_sub {i : I} (hi : 0 < w i) : E i ∪ Y G (E i) ⊆ active E w := by
  intro x hx
  rcases mem_union.mp hx with h|h
  · exact mem_active.mpr ⟨i,hi,h⟩
  obtain ⟨y,hy⟩ := card_pos.mp (t.size i)
  exact t.neighbor (by rw [pair_comm]; exact cross hy h)

lemma linked {i : I} (hi : 0 < w i) {x y : V} (h : G {x,y}) :
    x ∈ E i ∪ Y G (E i) ↔ y ∈ E i ∪ Y G (E i) := by
  constructor
  · exact fun hx => by_contra fun hy => t.closed hi hy hx h
  · exact fun hy => by_contra fun hx => t.closed hi hx hy (by rwa [pair_comm])

lemma same_side {i j : I} (hi : 0 < w i) (hj : 0 < w j) {x y : V}
    (hx : x ∈ E j) (hy : y ∈ E j) :
    x ∈ E i ∪ Y G (E i) ↔ y ∈ E i ∪ Y G (E i) := by
  obtain ⟨z,hz⟩ := t.Y_ne hj
  exact (t.linked hi (cross hx hz)).trans (t.linked hi (cross hy hz)).symm

lemma block {i : I} (hi : 0 < w i) : E i ∪ Y G (E i) = active E w := by
  apply Subset.antisymm (t.block_sub hi)
  intro x hx
  by_contra nx
  obtain ⟨j,hj,xj⟩ := mem_active.mp hx
  obtain ⟨y,hy⟩ := t.Y_ne hj
  obtain ⟨a,ha⟩ := card_pos.mp (t.size i)
  obtain ⟨b,hb⟩ := t.Y_ne hi
  have ny := mt (t.linked hi (cross xj hy)).mpr nx
  have ab : {a,b} ⊆ E i ∪ Y G (E i) := by
    exact insert_subset (mem_union_left _ ha) (singleton_subset_iff.mpr (mem_union_right _ hb))
  have le : degree E w {a,b} + degree E w {x,y} ≤ ∑ l, w l := by
    unfold degree
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro l _
    rcases (t.hw l).eq_or_lt with z|p
    · simp [← z]
    by_cases d : Disjoint (E l) {a,b}
    · simp only [d,ite_true,zero_add]; split <;> first | exact p.le | exact le_rfl
    obtain ⟨u,hu,uu⟩ := not_disjoint_iff.mp d
    have f : Disjoint (E l) {x,y} := by
      rw [disjoint_left]
      intro v hv h
      have g := (t.same_side hi p hu hv).mp (ab uu)
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl <;> contradiction
    simp [f,d]
  linarith [t.half,(t.test _).mp (cross ha hb),(t.test _).mp (cross xj hy)]

lemma active_size {i : I} (hi : 0 < w i) :
    (active E w).card + 1 = (E i).card + k := by
  have d : Disjoint (E i) (Y G (E i)) :=
    disjoint_left.mpr fun _ hx hy => (memY.mp hy).1 hx
  rw [← t.block hi, card_union_of_disjoint d, add_assoc, t.Y_size hi]

lemma matching {i : I} (hi : 0 < w i) {x z : V} (hx : x ∈ E i) (hz : z ∈ E i)
    (good : G {x,z}) : (E i).card ≤ k := by
  by_contra! large
  let S := Y G (E i)
  have ns (v : V) (h : v ∈ S) : v ∉ E i := (memY.mp h).1
  have nx : x ∉ S := fun h => ns _ h hx
  have sz : S.card + 1 = k := t.Y_size hi
  have le : S.card ≤ (E i \ {x,z}).card := by
    rw [card_sdiff_of_subset (show ({x,z} : Finset V) ⊆ E i from insert_subset hx (singleton_subset_iff.mpr hz))]
    have b : ({x,z} : Finset V).card ≤ 2 := by
      by_cases eq : x = z <;> simp [eq]
    omega
  obtain ⟨T,sub,eq⟩ := exists_subset_card_eq le
  let f := equivOfCardEq eq.symm
  let A (y : V) : Finset V := if h : y ∈ S then {((f ⟨y,h⟩).val),y} else {x,z}
  have r (y : V) (hy : y ∈ S) : (f ⟨y,hy⟩).val ∈ E i ∧ (f ⟨y,hy⟩).val ∉ ({x,z} : Finset V) :=
    mem_sdiff.mp (sub (f ⟨y,hy⟩).property)
  have dis (y : V) (hy : y ∈ S) : Disjoint (A y) (A x) := by
    have a := (r y hy).2
    have b : y ≠ x := fun eq => ns _ hy (eq.symm ▸ hx)
    have c : y ≠ z := fun eq => ns _ hy (eq.symm ▸ hz)
    simp only [A,dite_eq_left hy,dite_eq_right nx,disjoint_insert_left,disjoint_singleton_left]
    exact ⟨a,by simp [b,c]⟩
  apply t.np
  apply pack_of_disjoint t.mono t.pos (insert x S) (by rw [card_insert_of_notMem nx,sz]) A
  · intro y _
    unfold A
    split
    · rename_i hy
      exact cross (r y hy).1 hy
    · exact good
  intro y hy v hv ne
  rcases mem_insert.mp hy with rfl|ys
  · exact (dis _ ((mem_insert.mp hv).resolve_left ne.symm)).symm
  rcases mem_insert.mp hv with rfl|vs
  · exact dis y ys
  have a : (f ⟨y,ys⟩).val ≠ (f ⟨v,vs⟩).val :=
    fun eq => ne (congrArg Subtype.val (f.injective (Subtype.ext eq)))
  have b : (f ⟨y,ys⟩).val ≠ v := fun eq => ns _ vs (eq ▸ (r y ys).1)
  have c : y ≠ (f ⟨v,vs⟩).val := fun eq => ns _ ys (eq.symm ▸ (r v vs).1)
  simp only [A,dite_eq_left ys,dite_eq_left vs,disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton]
  exact ⟨fun h => h.elim a b,fun h => h.elim c ne⟩

lemma uniform (i : I) (hi : 0 < w i) : (E i).card = k := by
  obtain ⟨x,hx⟩ := card_pos.mp (t.size i)
  obtain ⟨j,hj,nx⟩ : ∃ j, 0 < w j ∧ x ∉ E j := by
    by_contra! all
    have eq : degree E w {x} = ∑ j, w j := by
      apply sum_congr rfl
      intro j _
      rcases (t.hw j).eq_or_lt with z|p
      · simp [← z]
      · simp [all j p]
    exact t.single x ((t.test _).mpr (eq.symm ▸ t.below))
  have sub : E j ⊆ E i ∪ Y G (E i) := by
    rw [t.block hi]
    exact fun y hy => mem_active.mpr ⟨j,hj,hy⟩
  obtain ⟨z,hz,ny⟩ := exists_mem_notMem_of_card_lt_card
    (show (Y G (E i)).card < (E j).card by have := t.Y_size hi; have := t.he j; omega)
  have yx : x ∈ Y G (E j) := by
    have a := (@mem_active V _ _ I _ E w x).mpr ⟨i,hi,hx⟩
    rw [← t.block hj] at a
    exact (mem_union.mp a).resolve_left nx
  exact le_antisymm (t.matching hi hx ((mem_union.mp (sub hz)).resolve_right ny)
    (by rw [pair_comm]; exact cross hz yx)) (t.he i)

lemma card : (active E w).card = 2*k-1 := by
  obtain ⟨i,hi⟩ := t.has_edge
  have := t.active_size hi
  rw [t.uniform i hi] at this
  omega

end Tight
end BollobasThomason
