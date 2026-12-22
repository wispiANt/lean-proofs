module

public import EH26.BandTransfer

/-! Keep the minimizing configuration to certify the linear number
of bands, a strict support size bound, and the unrestricted chain costs. -/

@[expose] public section
namespace EH26.Band
open Erdos838.Geometry EH25.Geo.Cutting Geo Splice Alt
open EH25.Opt (mBase)

structure Source (k d : Nat) where
  F : Frame k d
  base : List Point
  valid : Valid base
  size : base.length = 2^d
  cost_eq : cost base = g (2^d)
  big : threshold (mBase k) ≤ d
  sub : F.pts.Sublist base
  original : F.gap = gap base
  width : F.width = d/(2*mBase k)
  exact_q : F.q = ((g (2^d)).log2 + 1) / (2*(mBase k)^3*F.width) + 1

namespace Source
variable {k d : Nat} (S : Source k d)

theorem exists_source (k d : Nat) (hd : threshold (mBase k) ≤ d) : Nonempty (Source k d) := by
  obtain ⟨xs,h,len,eq⟩ := (g_spec (2^d)).1
  obtain ⟨F,s,a,b,c⟩ := from_minimizer k hd h len eq
  exact ⟨⟨F,xs,h,len,eq,hd,s,a,b,c⟩⟩

theorem linear : d ≤ 16*S.F.q*mBase k*mBase k := by
  have hd := (ready (m:=mBase k) (Nat.le_max_left ..) S.big).1
  have h := f_log_lower (n:=2^d) (Nat.pow_pos (by decide))
  rw [Nat.log2_two_pow] at h
  have e := log_mono (f_le_g (2^d))
  let W := 2*(mBase k)^3*S.F.width
  have p : 0 < W := Nat.mul_pos (Nat.mul_pos (by decide)
    (Nat.pow_pos (show 0 < mBase k by unfold mBase; omega))) S.F.wide
  have b : (g (2^d)).log2+1 < S.F.q*W := by
    rw [← Nat.div_lt_iff_lt_mul p,S.exact_q]
    exact Nat.lt_succ_self _
  have l := (width_bounds (m:=mBase k) (Nat.le_max_left ..) S.big).2.1
  rw [← S.width] at l
  have y := Nat.mul_le_mul_left (mBase k*mBase k) l
  have t : W ≤ mBase k*mBase k*d := by unfold W; grind
  have a := Nat.mul_le_mul_left S.F.q t
  have z := Nat.mul_le_mul_right d hd
  apply Nat.le_of_mul_le_mul_right _ (show 0 < d by omega)
  grind

private theorem first {a b : Point} {xs : List Point} (h : Valid (a::b::xs)) :
    gap (a::b::xs) a b ≤ 1 := by
  let ys := ends (a::b::xs) .cup b (val .cup a b)
  have sub : ys ⊆ [[b],[b,a]] := by
    intro l hl
    obtain ⟨s,_,_,z,rfl,_⟩ := (end_mem h).mp hl
    have de : Decreasing (b::z) := Decreasing.sub (List.pairwise_reverse.mpr h.order) s
    have only (u) (hu : u ∈ z) : u = a := by
      have m : u ∈ a::b::xs := List.mem_reverse.mp (s.subset (List.mem_cons_of_mem _ hu))
      have t := de.before u hu
      rcases List.mem_cons.mp m with rfl|w
      · rfl
      rcases List.mem_cons.mp w with rfl|e
      · grind
      have := (List.pairwise_cons.mp (List.pairwise_cons.mp h.order).2).1 u e
      grind
    match z with
    | [] => simp
    | [u] => simp [only u (by simp)]
    | u::v::zs =>
      have e := only u (by simp)
      have f := only v (by simp)
      have := de.tail.before v List.mem_cons_self
      grind
  have c : ys.length ≤ 2 := cover (end_nd h _ _ _) sub
  have l : height (a::b::xs) .cup b a ≤ 1 := log_mono c
  unfold gap gain
  omega

theorem labels : S.F.pts.length + 1 ≤ 2^d := by
  have hd := (ready (m:=mBase k) (Nat.le_max_left ..) S.big).2.1
  have wide : 2 ≤ S.F.width := by
    rw [S.width]
    apply (Nat.le_div_iff_mul_le (by unfold mBase; omega)).mpr
    omega
  by_cases lt : S.F.pts.length < 2^d
  · exact lt
  have eq := S.sub.eq_of_length_le (by rw [S.size]; omega)
  have len := S.size
  have b : 2 ≤ 2^d := Nat.pow_le_pow_right (n:=2) (by decide)
    (show 1 ≤ d by have := (ready (m:=mBase k) (Nat.le_max_left ..) S.big).1; omega)
  have v := S.valid
  have a := S.F.apart
  rw [eq,S.original] at a
  generalize S.base = xs at a v len
  match xs with
  | [] | [_] => simp at len; omega
  | u::w::ys =>
    have t := a u (by simp) w (by simp) ((List.pairwise_cons.mp v.order).1 w (by simp))
    have := first v
    omega

theorem chain {a b : Point} {ys : List Point} (s : Dir) (sub : (a::b::ys) ⊆ S.F.pts)
    (ord : Ordered (a::b::ys)) (hom : Homogeneous (a::b::ys) s) :
    heights S.base s a (val s a b) + sumGap S.F.gap (a::b::ys) ≤ (cost S.base).log2 := by
  have lim := heights_le S.valid (show 0 < S.base.length by
    rw [S.size]; exact Nat.pow_pos (by decide)) s
  induction ys generalizing a b with
  | _ =>
    obtain ⟨l,tail⟩ := List.pairwise_cons.mp ord
    have ab := l b (by simp)
    have r := rise S.valid (S.sub.subset (sub (by simp))) (S.sub.subset (sub (by simp))) ab s
    have e : heights S.base s a (val s a b) + S.F.gap a b ≤ heights S.base s b (val s a b) := by
      rw [S.original]
      unfold gap gain height
      cases s <;> omega
    rw [sumGap]
    first
    | have t := lim b (val s a b)
      solve | simp only [sumGap]; omega
    | rename_i c ys ih
      have t : (b::c::ys) ⊆ a::b::c::ys := fun _ h => List.mem_cons_of_mem _ h
      have h := ih (fun _ h => sub (t h)) tail (hom_sub hom t)
      have bc := (List.pairwise_cons.mp tail).1 c (by simp)
      have m := heights_mono S.valid s b _ _
        (Rat.le_of_lt ((turn s a b c).mp (hom a (by simp) b (by simp) c (by simp) ab bc)))
      omega

def H (k d : Nat) := 4*mBase k*d

theorem budget (s : Dir) : Budget S.F.pts s (H k d) := by
  intro ys sub hom
  have hd := (ready (m:=mBase k) (Nat.le_max_left ..) S.big).1
  match ys with
  | [] => simp
  | [_] =>
    change 0 < 4*mBase k*d
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by unfold mBase; omega)) (by omega)
  | a::b::zs =>
    have o := (S.F.valid.sub sub).order
    have r := S.chain s sub.subset o hom
    rw [S.cost_eq] at r
    have low := S.F.lower sub.subset o
    have high := log_power d
    have wide := (width_bounds (m:=mBase k) (Nat.le_max_left ..) S.big).2.2
    rw [← S.width] at wide
    have t := Nat.mul_le_mul_right d wide
    have z := Nat.mul_le_mul_right d hd
    apply Nat.le_of_not_gt
    intro gt
    have b := Nat.mul_le_mul_right S.F.width (show H k d ≤ (a::b::zs).length-1 by omega)
    unfold H at b
    grind

end Source
end EH26.Band
