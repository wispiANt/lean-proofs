module

public import PachTardos.Bits

@[expose] public section
noncomputable section
namespace PT.W
open Finset
variable {n t m : ℕ} {b : Sizes n} {x y z : Word b} {A B : Row b}
  {i : Fin n} {a : Fin (b i)} {I : Finset (Fin n)}

def Saturated (A B : Row b) := ∀ x y, y ∈ opp x → (x ∈ A ↔ y ∉ B)

lemma saturated_half (hb : ∀ j, 2 ≤ b j) (h : Saturated A B)
    (ha : 2*A.card = Fintype.card (Word b)) :
    agree 1 A B ∧ value A B = Q b ^ 2 / 4 := by
  have hc : agree 1 A B := by
    intro x hx y hy
    apply card_pos.mpr
    by_contra hn
    exact (h x y (mem_opp.mpr fun j e => hn ⟨j,mem_same.mpr e.symm⟩)).mp hx hy
  have he : A.card = Bᶜ.card := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < deg b from prod_pos fun j _ => Nat.sub_pos_of_lt (hb j))
    rw [← opp_sum hc]
    have hh (y) (hy : y ∈ Bᶜ) : (opp y ∩ A).card = deg b := by
      rw [inter_eq_left.mpr (show opp y ⊆ A from fun x hx =>
        (h x y (opp_symm hx)).mpr (mem_compl.mp hy)),opp_card]
    rw [sum_congr rfl hh];simp
  have hh := card_compl_add_card B
  have eq : B.card = A.card := by omega
  have hv : (2:ℝ)*A.card = Q b := by rw [← total_words]; exact_mod_cast ha
  rw [value,eq,← hv]
  exact ⟨hc,by ring⟩

lemma saturated_pattern (hb : ∀ j, 2 ≤ b j) (h : Saturated A B) (he : bits x = bits y) :
    x ∈ A ↔ y ∈ A := by
  choose d hd using fun j => third (hb j) (x j) (y j) (same_bits he j)
  exact (h x d (mem_opp.mpr fun j => (hd j).1)).trans
    (h y d (mem_opp.mpr fun j => (hd j).2)).symm

lemma binary_eq (hb : ∀ j, 2 ≤ b j) (hf : binary b ≠ ∅) :
    agree 1 A B ∧ value A B = Q b ^ 2 / 4 ↔ wordOne A B := by
  rw [wordOne,if_neg hf]
  constructor
  · rintro ⟨hc,hv⟩
    obtain ⟨ha,he⟩ := (half hb hc).2 hv
    let D := A.image bits
    have hd : D ⊆ (binary b).powerset := by
      intro E e
      obtain ⟨x,_,rfl⟩ := mem_image.mp e
      exact mem_powerset.mpr (bits_sub x)
    have hx (x : Word b) : x ∈ A ↔ bits x ∈ D := by
      refine ⟨fun e => mem_image_of_mem _ e,fun e => ?_⟩
      obtain ⟨y,hy,hh⟩ := mem_image.mp e
      exact (saturated_pattern hb he hh).mp hy
    have hA : A = patterns b D := by ext x; simp [patterns,← hx]
    refine ⟨D,hd,(pattern_half hb hd).mp (by rwa [← hA]),hA,?_⟩
    ext y
    choose x hd' using fun j => different (hb j) (y j)
    have hop : x ∈ opp y := mem_opp.mpr hd'
    simp only [mem_filter,mem_univ,true_and]
    rw [← bits_opp (opp_symm hop),← hx,he x y (opp_symm hop),not_not]
  rintro ⟨D,hd,hh,rfl,rfl⟩
  refine saturated_half hb ?_ ((pattern_half hb hd).mpr hh)
  intro x y h
  simp only [mem_filter,mem_univ,true_and,bits_opp h,not_not]

theorem word_one (hb : valid b) (hi : top (prob b) i) :
    optimalWords b 1 (Q b ^ 2 / (b i : ℝ)^2) wordOne := by
  by_cases hf : binary b = ∅
  · exact no_binary_one hb hf hi
  have he : Q b ^ 2 / (b i : ℝ)^2 = Q b ^ 2 / 4 := by
    rw [show Q b ^ 2 / (b i : ℝ)^2 = Q b ^ 2 * prob b i ^ 2 by
      rw [prob,div_pow,one_pow,mul_one_div],top_binary hb hf hi]
    ring
  rw [he]
  refine ⟨⟨?_,?_⟩,fun _ _ => binary_eq hb.2 hf⟩
  · obtain ⟨hc,hv⟩ := star_attain hb i (center hb.2)
    rw [top_binary hb hf hi] at hv
    exact ⟨_,_,hc,hv.trans (by ring)⟩
  rintro v ⟨X,Y,h,rfl⟩
  exact (half hb.2 h).1
end PT.W
