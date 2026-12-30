module
public import HY.Vertex

@[expose] public section
noncomputable section
namespace HenningYeo.Prices
open Finset Classical
variable {α : Type*} [DecidableEq α] {V T A : Finset α} {E : Finset (Finset α)}
  {x : α}

def adjust (E : Finset (Finset α)) (T : Finset α) (x : α) (e : Finset α) : ℤ :=
  let b := profile E T x
  (if Marked E T e then markedPrice b else 0) -
  (if light b = 1 ∧ mult T e = 1 then
    (feeders E T e).card * (markedPrice b + reversalPrice b) else 0)

theorem adjust_sum (S : State V E T) (xt : x ∈ T) :
    flow V E T x = -4 * light (profile E T x) * swapPrice (profile E T x) +
      ∑ e ∈ star E x, adjust E T x e := by
  by_cases lamp : x ∈ lamps E T
  · have one := (S.lit xt).mpr lamp
    obtain ⟨A,a⟩ := mem_lamps.mp lamp
    have mp : (star E x).filter (fun e => Marked E T e) = markedAt E T x := by
      ext e
      simp [star,markedAt,and_assoc]
    have ap : (star E x).filter (fun e => mult T e = 1) = {A} := (light_iff S.opt xt).mp a
    rw [lamp_depart S a]
    simp only [adjust,one,true_and,sum_sub_distrib,← sum_filter,mp,ap,sum_const,nsmul_eq_mul,
      sum_singleton,marked_card S.five S.lin S.opt a,Nat.cast_one,mul_one,mul_add]
    omega
  · have zero : light (profile E T x) = 0 := by
      have ne := mt (S.lit xt).mp lamp
      unfold light at *
      split <;> simp_all
    have no1 : ∀ y, ¬ arc E T y x := fun _ hy => hy.1 xt
    have no2 : ∀ y, ¬ arc E T x y := by
      intro y h
      obtain ⟨A,a,_⟩ := mem_incoming.mp h.2
      exact lamp (mem_lamps.mpr ⟨A,a⟩)
    have no3 : ∀ e ∈ star E x, ¬ Marked E T e := by
      rintro e he ⟨u,v,A,B,z,d,a,b,_,_⟩
      rcases d.2.2.2.2.2 x xt (mem_filter.mp he).2 with rfl|rfl
      · exact lamp (mem_lamps.mpr ⟨A,a⟩)
      exact lamp (mem_lamps.mpr ⟨B,b⟩)
    have emp : ∑ e ∈ star E x, adjust E T x e = 0 := by
      exact sum_eq_zero fun e he => by simp [adjust,no3 e he,zero]
    simp [flow,no1,no2,zero,emp]

def rebate (E : Finset (Finset α)) (T : Finset α) (x : α) (e : Finset α) : ℤ :=
  let b := profile E T x
  if freq b 1 = 2 then
    (if mult T e = 1 then privatePrice b (feeders E T e).card else 0) +
    (if mult T e = 2 ∧ red E T e = 1 then neighborPrice b else 0)
  else 0

def net (E : Finset (Finset α)) (T : Finset α) (x : α) (e : Finset α) : ℤ :=
  color E T x e - fee E T x e + exchangeTerm E T x e

theorem selected_local (xt : x ∈ T) (e : Finset α) :
    localCost E T x e = net E T x e + insidePrice (profile E T x) (mult T e)
      - rebate E T x e + adjust E T x e := by
  simp only [localCost,net,insideCost,color,fee,exchangeTerm,adjust,rebate,markCost,xt,↓reduceIte]
  by_cases p : freq (profile E T x) 1 = 2 <;> by_cases m : Marked E T e <;>
    simp only [p,m,↓reduceIte,true_and,false_and] <;> omega

theorem selected_vertex (S : State V E T) (xt : x ∈ T) :
    selectedCost (profile E T x) + (∑ e ∈ star E x, localCost E T x e) =
    (42-2*lone (profile E T x))*criticalPrice + flow V E T x - pairTerm E T x +
    ∑ e ∈ star E x, net E T x e := by
  have pair : pairTerm E T x =
      (if freq (profile E T x) 1 = 2 then twoPrice (profile E T x) else 0) +
        ∑ e ∈ star E x, rebate E T x e := by
    by_cases p : freq (profile E T x) 1 = 2 <;> simp [pairTerm,rebate,xt,p]
  rw [adjust_sum S xt,pair,selectedCost,← profile_sum S (S.opt.1 xt)]
  simp only [selected_local xt,sum_add_distrib,sum_sub_distrib,neg_mul]
  omega

end HenningYeo.Prices
