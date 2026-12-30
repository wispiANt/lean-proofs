module
public import HY.Flow
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace HenningYeo.Prices
open Finset Classical
variable {α : Type*} [DecidableEq α] {V T A : Finset α} {E : Finset (Finset α)}
  {x : α}

def flow (V : Finset α) (E : Finset (Finset α)) (T : Finset α) (x : α) : ℤ :=
  (∑ y ∈ V, if arc E T y x then arrive E T x else 0) -
  ∑ y ∈ V, if arc E T x y then depart E T x y else 0

theorem flow_zero (h : Five V E) (l : Linear E) (x : α) :
    ∑ T ∈ minima V E, flow V E T x = 0 := by
  unfold flow
  rw [sum_sub_distrib,sum_comm,sum_comm (s := minima V E)]
  exact sub_eq_zero.mpr (sum_congr rfl fun y _ => (arc_sum h l x y).symm)

theorem flow_out (S : State V E T) (xt : x ∉ T) :
    flow V E T x = (incoming E T x).card * arrive E T x := by
  have no : ∀ y, ¬ arc E T x y := fun y hy => by
    obtain ⟨A,a,_⟩ := mem_incoming.mp hy.2
    exact xt a.1
  have eq : V.filter (fun y => arc E T y x) = incoming E T x := by
    ext y
    simp only [mem_filter,arc,xt,not_false_eq_true,true_and,and_iff_right_iff_imp]
    exact fun hy => S.opt.1 (mem_filter.mp hy).1
  simp only [flow,no,↓reduceIte,sum_const_zero,sub_zero,← sum_filter,eq,sum_const,nsmul_eq_mul]

theorem lamp_depart (S : State V E T) (a : Light E T x A) :
    flow V E T x = -(4 * swapPrice (profile E T x) +
      (feeders E T A).card * reversalPrice (profile E T x)) := by
  have eq : V.filter (fun y => arc E T x y) = A \ T := by
    ext y
    rw [mem_filter,arc,mem_sdiff]
    constructor
    · rintro ⟨_,yt,hy⟩
      obtain ⟨B,b,yb⟩ := mem_incoming.mp hy
      exact ⟨b.unique a ▸ yb,yt⟩
    exact fun ⟨ya,yt⟩ => ⟨(S.five A a.2.1).1 ya,yt,mem_incoming.mpr ⟨A,a,ya⟩⟩
  have no : ∀ y, ¬ arc E T y x := fun _ hy => hy.1 a.1
  have size : (A \ T).card = 4 := by
    have := card_sdiff_add_card_inter A T
    have := (private_iff a.1 a.2.2.1).mpr a.2.2.2.1
    have := (S.five A a.2.1).2
    unfold mult at *
    omega
  have wt : (∑ y ∈ A \ T, ((incoming E T y).card - 1 : ℤ)) = (feeders E T A).card := by
    rw [feeders_card S.lin a.2.1, Nat.cast_sum]
    refine sum_congr rfl fun y hy => ?_
    have p := card_pos.mpr (show (incoming E T y).Nonempty from
      ⟨x,mem_incoming.mpr ⟨A,a,(mem_sdiff.mp hy).1⟩⟩)
    rw [lightBit,ite_eq_left (show ∃ x, Light E T x A from ⟨x,a⟩),Nat.cast_sub p,Nat.cast_one]
  simp only [flow,no,↓reduceIte,sum_const_zero,zero_sub,← sum_filter,eq,depart,
    sum_add_distrib,sum_const,nsmul_eq_mul,size,← sum_mul,wt]
  norm_num

theorem profile_sum (S : State V E T) (hx : x ∈ V) (w : ℕ → ℤ) :
    (∑ e ∈ star E x, w (mult T e)) =
      (labels.map fun j => (freq (profile E T x) j : ℤ) * w j).sum := by
  have step : ∀ j ∈ labels, (freq (profile E T x) j : ℤ) * w j =
      ∑ e ∈ star E x, if mult T e = j then w j else 0 := by
    intro j hj
    rw [(S.spec hx).2.2 j hj,← sum_filter,sum_const,nsmul_eq_mul]
  simp only [labels,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [step 1 (by decide),step 2 (by decide),step 3 (by decide),step 4 (by decide),
    step 5 (by decide),← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  have m := mult_label S.five S.opt (mem_filter.mp he).1
  simp [labels] at m
  rcases m with h|h|h|h|h <;> simp [h]

end HenningYeo.Prices
