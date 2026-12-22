module

public import EH26.LaterMass

/-! Binary compiler recurrences. Multiplying by the population
size removes the denominator of the next single-path transition. -/

@[expose] public section
noncomputable section
namespace EH26.Later
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process Laws
open scoped Classical
variable {X : Type}


abbrev L (t : Test X) (xs : List X) := xs.filter t.take
abbrev R (t : Test X) (xs : List X) := xs.filter fun x => !t.take x

variable {t : Test X} {xs zs : List X} {x : X} (s : X → Bool)
    (ts : List (Test X)) (hx : 0 < xs.length)

theorem lengths (t : Test X) (xs : List X) :
    ((L t xs).length:Rat) + (R t xs).length = xs.length := by
  simpa only [total_const,Rat.mul_one] using split_total xs t.take (fun _ => 1)

theorem split (br : t.branch = true) (l : 0 < (L t xs).length) (r : 0 < (R t xs).length) :
    avg (t::ts) xs hx s zs =
      (fee s (L t zs) ((L t xs).length / (xs.length:Rat)) * avg ts (L t xs) l s (L t zs)) *
      (fee s (R t zs) ((R t xs).length / (xs.length:Rat)) * avg ts (R t xs) r s (R t zs)) := by
  let c := coin _ _ l r
  have a : c.p = (L t xs).length / (xs.length:Rat) := by simp only [c,coin,lengths]
  have b : c.q = (R t xs).length / (xs.length:Rat) := by simp only [c,coin,lengths]
  rw [avg,compile,dif_pos l,dif_pos r,node,if_pos br,trees,independent_mean,← a,← b]
  let A := (compile ts (L t xs) l).trees
  let B := (compile ts (R t xs) r).trees
  have e : A.mean (fun M => B.mean (fun N => marks s zs (c.mix M N))) =
      A.mean (fun M => B.mean (fun N =>
        fee s (L t zs) c.p * marks s (L t zs) M *
        (fee s (R t zs) c.q * marks s (R t zs) N))) := by
    apply congr_mean
    intro M hm
    apply congr_mean
    intro N hn
    exact mix_marks s zs M N c t.take (fun _ m => (List.mem_filter.mp (support hm m)).2)
      (fun _ m => by simpa using (List.mem_filter.mp (support hn m)).2)
  apply Eq.trans e
  simp only [Law.scale]
  rw [show ∀ f : Law X → Rat, ∀ a, A.mean (fun x => f x * a) = A.mean f * a from by
    intro f d; simp only [Rat.mul_comm _ d,Law.scale]]
  rw [Law.scale]
  rfl

theorem draw (br : t.branch = false) (l : 0 < (L t xs).length) (r : 0 < (R t xs).length) :
    weight (t::ts) xs hx s zs =
      weight ts (L t xs) l s zs + weight ts (R t xs) r s zs := by
  rw [weight,avg,compile,dif_pos l,dif_pos r,node,if_neg (by simp [br]),trees,Coin.mix_mean]
  have u := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr hx))
  simp only [weight,avg,coin,← lengths t xs] at *
  simp only [Rat.div_def]
  grind

theorem zero {y : X} (hy : y ∈ zs) (m : y ∉ xs) : weight ts xs hx s zs = 0 := by
  have h : avg ts xs hx s zs = 0 := by
    unfold avg
    conv => rhs; rw [← (compile ts xs hx).trees.constant 0]
    exact congr_mean _ fun T ht => missing s T y zs hy (fun a => m (support ht a))
  rw [weight,h,Rat.mul_zero]

theorem apart {y : X} (a : x ∈ zs) (b : y ∈ zs) (br : t.branch = false)
    (e : t.take x = true) (f : t.take y = false) :
    weight (t::ts) xs hx s zs = 0 := by
  have m : y ∉ L t xs := by simp [L,f]
  have n : x ∉ R t xs := by simp [R,e]
  by_cases l : 0 < (L t xs).length
  · by_cases r : 0 < (R t xs).length
    · rw [draw s ts hx br l r,zero _ _ _ b m,zero _ _ _ a n,Rat.zero_add]
    · unfold weight avg
      rw [compile,dif_pos l,dif_neg r]
      have h := zero s ts l b m
      rw [weight,Rat.mul_eq_zero] at h
      change _ * avg ts (L t xs) l s zs = _
      rw [h.resolve_left (Rat.ne_of_gt (Rat.natCast_pos.mpr l)),Rat.mul_zero]
  · unfold weight avg
    rw [compile,dif_neg l]
    exact zero s ts hx a fun h => l (List.length_pos_of_mem (List.mem_filter.mpr ⟨h,e⟩))

theorem empty (xs : List X) (h : 0 < xs.length) : avg ts xs h s [] = 1 := by
  exact (compile ts xs h).trees.constant 1

end EH26.Later
