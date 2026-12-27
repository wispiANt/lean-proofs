module

public import PachTardos.WordStars

@[expose] public section
noncomputable section
namespace PT.W
open Finset
variable {n t m : ℕ} {b : Sizes n} {x y z : Word b} {A B : Row b}
  {i : Fin n} {a : Fin (b i)} {I : Finset (Fin n)}

def opp (x : Word b) := Fintype.piFinset fun j => univ.erase (x j)
def deg (b : Sizes n) := ∏ j, (b j - 1)

@[simp] lemma mem_opp : y ∈ opp x ↔ ∀ j, y j ≠ x j := by
  simp [opp,Fintype.mem_piFinset]

lemma opp_symm (h : y ∈ opp x) : x ∈ opp y :=
  mem_opp.mpr fun j => (mem_opp.mp h j).symm

lemma opp_card (x : Word b) : (opp x).card = deg b := by
  simp [opp,Fintype.card_piFinset,card_erase_of_mem,deg]

lemma opp_sub (h : agree 1 A B) (hx : x ∈ A) : opp x ⊆ Bᶜ := by
  intro y hy
  apply mem_compl.mpr
  intro e
  obtain ⟨j,hj⟩ := card_pos.mp (h x hx y e)
  exact mem_opp.mp hy j (mem_filter.mp hj).2.symm

lemma opp_sum (h : agree 1 A B) :
    ∑ y ∈ Bᶜ, (opp y ∩ A).card = A.card * deg b := by
  have hf (y : Word b) : opp y ∩ A = A.filter (fun x => y ∈ opp x) := by
    ext x
    simp only [mem_inter,mem_filter]
    exact ⟨fun e => ⟨e.2,opp_symm e.1⟩,fun e => ⟨opp_symm e.2,e.1⟩⟩
  simp_rw [hf,card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _x ∈ A, deg b := by
      refine sum_congr rfl fun x hx => ?_
      rw [← card_filter,show Bᶜ.filter (fun y => y ∈ opp x) = opp x by
        ext y; simp only [mem_filter]; exact and_iff_right_of_imp fun h' => opp_sub h hx h',opp_card]
    _ = _ := by simp

lemma density (hb : ∀ j, 2 ≤ b j) (h : agree 1 A B) :
    A.card ≤ Bᶜ.card ∧
    (A.card = Bᶜ.card → ∀ x y, y ∈ opp x → (x ∈ A ↔ y ∉ B)) := by
  have hd : 0 < deg b := prod_pos fun j _ => Nat.sub_pos_of_lt (hb j)
  have hl (y) (_ : y ∈ Bᶜ) : (opp y ∩ A).card ≤ deg b :=
    (card_le_card inter_subset_left).trans (opp_card y).le
  have hc : ∑ _y ∈ Bᶜ, deg b = Bᶜ.card * deg b := by simp
  refine ⟨le_of_mul_le_mul_right (by rw [← opp_sum h,← hc]; exact sum_le_sum hl) hd,?_⟩
  intro he x y hy
  refine ⟨fun hx => mem_compl.mp (opp_sub h hx hy),fun hn => ?_⟩
  have hh := (sum_eq_sum_iff_of_le hl).mp (by rw [opp_sum h,hc,he]) y (mem_compl.mpr hn)
  have hs : opp y ∩ A = opp y :=
    eq_of_subset_of_card_le inter_subset_left ((opp_card y).trans hh.symm).le
  exact (mem_inter.mp (hs.symm ▸ opp_symm hy : x ∈ opp y ∩ A)).2

lemma total_words (b : Sizes n) : (Fintype.card (Word b) : ℝ) = Q b := by
  simp [Word,Fintype.card_pi,Q]

theorem half (hb : ∀ j, 2 ≤ b j) (h : agree 1 A B) :
    value A B ≤ Q b ^ 2 / 4 ∧ (value A B = Q b ^ 2 / 4 →
      2*A.card = Fintype.card (Word b) ∧
      ∀ x y, y ∈ opp x → (x ∈ A ↔ y ∉ B)) := by
  obtain ⟨hl,he⟩ := density hb h
  have hh := card_compl_add_card B
  have hs : (A.card : ℝ) + B.card ≤ Q b := by
    rw [← total_words]
    exact_mod_cast (show A.card + B.card ≤ Fintype.card (Word b) by omega)
  have hn : 0 ≤ (A.card : ℝ) + B.card := by positivity
  have hh' := mul_nonneg (sub_nonneg.mpr hs) (add_nonneg (hn.trans hs) hn)
  unfold value
  refine ⟨by nlinarith [sq_nonneg ((A.card : ℝ)-B.card)],fun eq => ?_⟩
  have heq : (A.card : ℝ) = B.card := by nlinarith [sq_nonneg ((A.card : ℝ)-B.card)]
  have ht : 2*(A.card : ℝ) = Q b := by
    have := q_pos hb
    nlinarith
  rw [← total_words] at ht
  have ht' : 2*A.card = Fintype.card (Word b) := by exact_mod_cast ht
  have hh'' : A.card = B.card := by exact_mod_cast heq
  exact ⟨ht',he (by omega)⟩
end PT.W
