module

public import EH26.LayoutStock

/-! Insert the thinned empirical list in Band.Posterior.displacement. Control the initial thinning and subsequent transport losses together. -/

@[expose] public section
noncomputable section
namespace EH26.Slack.Construction
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open R (rat)
open scoped Classical

open Lean.Grind.OrderedRing
open Analytic (nnProd leSum subSum constSum mapSum label avg cell unit castLe invEq reduce)
open EH25.Opt (cap)
variable {k d t i T r : Nat} {F : Frame k d} {P : Posterior F}

theorem fits_sum {X : Type} {l m : List X} (h : Fits l m) (f : X → R)
    (nn : ∀ x ∈ m, 0 ≤ f x) : sumR l f ≤ sumR m f := by
  have perm {xs ys : List X} (e : xs.Perm ys) : sumR xs f = sumR ys f := by
    induction e with
    | nil => rfl
    | cons x _ ih => rw [scons,scons,ih]
    | swap => simp only [scons]; grind
    | trans _ _ ih ig => exact ih.trans ig
  have sub {xs ys : List X} (e : xs.Sublist ys) (n : ∀ x ∈ ys, 0 ≤ f x) :
      sumR xs f ≤ sumR ys f := by
    induction e with
    | slnil => grind
    | cons x _ ih =>
      have := n x List.mem_cons_self
      specialize ih (fun _ m => n _ (List.mem_cons_of_mem _ m))
      rw [scons]; grind
    | cons_cons x _ ih =>
      specialize ih (fun _ m => n _ (List.mem_cons_of_mem _ m))
      rw [scons,scons]; grind
  obtain ⟨v,s,p⟩ := h
  rw [← perm p]
  exact sub s (fun x hx => nn x (p.subset hx))

theorem cast_back {x y : Rat} (h : rat x ≤ rat y) : x ≤ y :=
  Rat.not_lt.mp (fun e => h ((R.lt_rat ..).mpr e))

private theorem loss_bound {n a b c : Rat} (p : 0 < c)
    (l : n*(1-1/c) ≤ a) (m : Nat)
    (h : c*(a-b) ≤ (m:Rat)*(11*n)) : n-b ≤ n*(((m*11+1:Nat):Rat)/c) := by
  apply Rat.le_of_mul_le_mul_right _ p
  have z := Rat.mul_le_mul_of_nonneg_right l (Rat.le_of_lt p)
  rw [Rat.mul_assoc,show (1 - 1/c)*c = c - (1/c)*c by grind,Rat.div_mul_cancel (Rat.ne_of_gt p)] at z
  rw [Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt p),Rat.natCast_add,Rat.natCast_mul]
  simp only [Rat.natCast_ofNat]
  grind

structure Packet (B : Assignment P (P.Separated t i)) (T : Nat) (δ : R) where
  n : R
  pos : 0 < n
  zs : List Transfer
  start : ∀ z ∈ zs, z.1 ∈ B.pool
  finish : ∀ z ∈ zs, z.2 ∈ P.xs
  order : P.Preserves t T i zs
  input : ∀ f : Entry → R, (∀ e ∈ B.pool, 0 ≤ f e) →
    sumR zs (fun z => f z.1) ≤ n * sumR B.pool (fun e => B.mass e * f e)
  output : ∀ f : Point → R, (∀ x ∈ P.xs, 0 ≤ f x) →
    sumR zs (fun z => f z.2) ≤ n * avg P f
  lost : n - rat (zs.length:Rat) ≤ n * δ

theorem packet (B : Assignment P (P.Separated t i)) (light : ∀ z ∈ P.xs, 2*(T:Rat)*P.μ z ≤ 1)
    (ht : 0 < t) (pr : 4 ≤ r) (fine : T = t * r^(cap k+1)) (hi : i < F.q) :
    Nonempty (Packet B T (rat ((((cap k+1)^2*11+1:Nat):Rat)/(r:Rat)))) := by
  have p : 0 < (r:Rat) := Rat.natCast_pos.mpr (by omega)
  have a : 0 < 1/(r:Rat) := (Rat.lt_div_iff p).mpr (by grind)
  have u : 1/(r:Rat) ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ p
    rw [Rat.div_mul_cancel (Rat.ne_of_gt p),Rat.one_mul]
    exact Rat.natCast_le_natCast.mpr (show 1 ≤ r by omega)
  obtain ⟨U,pu,es,sub,count,upper⟩ := thin B.pool B.mass (fun _ m => B.positive m)
    B.sum_mass T (rat (1/(r:Rat))) ((R.lt_rat 0 _).mpr a) (castLe u)
  have pt : 0 < T := by rw [fine]; exact Nat.mul_pos ht (Nat.pow_pos (by omega))
  have pn := Rat.natCast_pos.mpr (Nat.mul_pos pt pu)
  have dom (f : Point → R) (nn : ∀ x ∈ P.xs, 0 ≤ f x) :
      sumR (es.map Prod.fst) f ≤ rat ((T*U:Nat):Rat) * avg P f := by
    rw [mapSum,← B.projected f]
    exact upper (fun e => f e.1) (fun e he => nn _ (B.known he))
  have d' : P.Dominated (es.map Prod.fst) (T*U) := by
    intro f nn
    have h := dom (fun x => rat (f x)) (fun x hx => castLe (nn x hx))
    rw [srat,← Analytic.avgCast,R.mul_rat] at h
    exact cast_back h
  obtain ⟨zs,l,v,_,ord,c⟩ := P.displacement (fun _ m => B.origin (sub m)) d' light pu ht pr fine hi
  have known : es.map Prod.fst ⊆ P.xs := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact B.known (sub he)
  refine ⟨⟨_,(R.lt_rat 0 _).mpr pn,zs,fun z hz => sub (l.subset (List.mem_map_of_mem hz)),
    fun z hz => known (v.subset (List.mem_map_of_mem hz)),ord,?_,?_,?_⟩⟩
  · intro f nn
    have z := fits_sum l f (fun e m => nn _ (sub m))
    rw [mapSum] at z
    have := upper f nn
    grind
  · intro f nn
    have z := fits_sum v f (fun x hx => nn x (known hx))
    rw [mapSum] at z
    have := dom f nn
    grind
  · rw [show (1:R) = rat 1 from rfl,R.sub_rat,R.mul_rat] at count
    rw [R.sub_rat,R.mul_rat]
    exact castLe (loss_bound p (cast_back count) _ c)

end EH26.Slack.Construction
