module

public import DebSokal.Roots.MonicSum

/-!
# Signs of the derivative at the roots

Differentiate a product of linear factors recursively. At the ordered roots the negative
derivative alternates in sign, providing the test values needed to factor the next row.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Translate.Root
open Triangles

def der : List ℝ → ℝ → ℝ
  | [],_ => 0
  | a::l,x => prod l x+(x+a)*der l x

lemma product_d (l : List ℝ) (x : ℝ) : D (prod l) x (der l x) := by
  induction l with
  | nil => exact D.const _ _
  | cons a l ih =>
    simpa only [add_zero,one_mul] using! ((D.id x).add (D.const x a)).mul ih

lemma product_positive {l : List ℝ} {x : ℝ} (h : ∀ a ∈ l, 0 < x+a) : 0 < prod l x := by
  induction l with
  | nil => exact zero_lt_one
  | cons a l ih =>
    exact mul_pos (h a List.mem_cons_self) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

lemma product_zero {l : List ℝ} {a : ℝ} (h : a ∈ l) : prod l (-a) = 0 := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl|t
    · simp [prod]
    simp [prod,ih t]

lemma derivative_alternates {l : List ℝ} {t : ℝ} (o : ordered t l) :
    alternating l (fun x => -der l x) := by
  induction l generalizing t with
  | nil => trivial
  | cons a l ih =>
    rw [ordered] at o
    rw [alternating]
    refine ⟨?_,transfer (ih o.2) ?_⟩
    · simp only [der,neg_add_cancel,zero_mul,add_zero,neg_neg_iff_pos]
      exact product_positive fun b hb => by
        rw [add_comm]; exact sub_pos.mpr (o.2.all _ hb)
    intro b hb
    refine ⟨b-a,sub_pos.mpr (o.2.all _ hb),?_⟩
    rw [der,product_zero hb]; ring

end DebSokal.Translate.Root
