module

public import EH26.EnumGauss

/-! A minimal integral relation divides every integral annihilator exactly,
after removing the content. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field.Uni.R.Enum
open Std Lean.Grind

def Relation (x : R) (q : Z) : Prop := polynomial q ≠ 0 ∧ val q x = 0

def Minimal (x : R) (q : Z) := Relation x q ∧ ∀ p, Relation x p → q.length ≤ p.length

def Primitive (q : Z) := ∀ d, Prime d → ¬ Div d q

theorem minimum {x : R} (h : Algebraic x) : ∃ q, Minimal x q ∧ Primitive q := by
  obtain ⟨q,m⟩ := least List.length (Relation x) h
  obtain ⟨p,hp,t⟩ := least (fun q : Z => q.foldr (fun a n => a.natAbs+n) 0) (Minimal x) ⟨q,m⟩
  refine ⟨p,hp,fun d hd hdv => ?_⟩
  let r := p.map (· / d)
  have e : zscale d r = p := by
    simp only [zscale,Poly.scale,r,List.map_map]
    conv => rhs; rw [← List.map_id p]
    exact List.map_congr_left (fun a ha => Int.mul_ediv_cancel' (hdv a ha))
  have hd0 := hd.big
  have hm : Minimal x r := by
    have hz := hp.1.2
    rw [← e,scale_val] at hz
    have nz := cast_nz (a:=d) (by omega)
    refine ⟨⟨fun k => hp.1.1 ?_,(Lean.Grind.Field.of_mul_eq_zero hz).resolve_left nz⟩,?_⟩
    · rw [← e]
      apply P.ext; intro y
      change val (zscale d r) y = 0
      rw [scale_val,show val r y = 0 by rw [val,k]; rfl,Semiring.mul_zero]
    · intro s hs
      have l : r.length = p.length := List.length_map _
      rw [l]; exact hp.2 s hs
  let wt (q : Z) := q.foldr (fun a n => a.natAbs+n) 0
  have sm : wt p ≤ wt r := t r hm
  rw [← e] at sm
  have sz (s : Z) : wt (zscale d s) = d.natAbs * wt s := by
    induction s with
    | nil => simp [wt,zscale,Poly.scale]
    | cons a l ih =>
      change (d*a).natAbs + wt (zscale d l) = d.natAbs * (a.natAbs + wt l)
      rw [ih,Int.natAbs_mul,Nat.mul_add]
  have wz (s : Z) : wt s = 0 → polynomial s = 0 := by
    rw [zero_iff]
    induction s with
    | nil => simp
    | cons a l ih =>
      change a.natAbs + wt l = 0 → _
      intro h
      exact List.forall_mem_cons.mpr ⟨by omega,ih (by omega)⟩
  have pos : 0 < wt r := Nat.pos_of_ne_zero (mt (wz r) hm.1.1)
  rw [sz] at sm
  have := Nat.mul_lt_mul_of_pos_right hd0 pos
  omega

theorem last (p : Z) (a : Int) (x : R) :
    val (p ++ [a]) x = val p x + x ^ p.length * cast a := by
  induction p with
  | nil => simp only [List.nil_append,cons,nil,List.length_nil,Semiring.pow_zero]; grind
  | cons b p ih =>
    rw [List.cons_append,cons,ih,cons,List.length_cons,Semiring.pow_succ]; grind

theorem split_last {p : Z} (h : 0 < p.length) : ∃ r a, p = r ++ [a] := by
  cases e : p.reverse with
  | nil => have g : p.length = 0 := by simpa only [List.length_reverse,List.length_nil] using congrArg List.length e
           omega
  | cons a r =>
    exact ⟨r.reverse,a,by simpa using congrArg List.reverse e⟩

theorem nonempty {x : R} {q : Z} (h : Relation x q) : 0 < q.length := by
  cases q with
  | nil => exact (h.1 (P.ext nil)).elim
  | cons => simp

theorem leading {x : R} {r : Z} {a : Int} (h : Minimal x (r ++ [a])) : a ≠ 0 := by
  rintro rfl
  have e : polynomial (r ++ [0]) = polynomial r :=
    P.ext fun y => by change val _ _ = val _ _; rw [last,cast_zero]; grind
  have t := h.2 r ⟨by rw [← e]; exact h.1.1, by rw [val,← e]; exact h.1.2⟩
  simp at t; omega

def shift (q : Z) : Nat → Z
  | 0 => q
  | n+1 => 0 :: shift q n

theorem shift_last (q : Z) (a : Int) (n : Nat) :
    shift (q ++ [a]) n = shift q n ++ [a] := by
  induction n <;> simp_all [shift]

theorem shift_len (q : Z) (n : Nat) : (shift q n).length = q.length + n := by
  induction n <;> simp_all [shift,Nat.add_assoc]

theorem shift_val (q : Z) (n : Nat) (x : R) :
    val (shift q n) x = x ^ n * val q x := by
  induction n with
  | zero => simp [shift,Semiring.pow_zero,Semiring.one_mul]
  | succ n ih =>
    rw [shift,cons,cast_zero,ih,Semiring.pow_succ]; grind

theorem pseudo {q : Z} {x : R} (h : Minimal x q) (p : Z) (hx : val p x = 0) :
    ∃ k : Int, k ≠ 0 ∧ ∃ s, ∀ y, cast k * val p y = val q y * val s y := by
  induction e : p.length using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases l : p.length < q.length
    · have e : polynomial p = 0 := Classical.byContradiction (fun z =>
        Nat.not_le.mpr l (h.2 p ⟨z,hx⟩))
      refine ⟨1,by decide,[],fun y => ?_⟩
      rw [nil,val,e,P.val_zero]; grind
    have := nonempty h.1
    obtain ⟨u,a,rfl⟩ := split_last (p:=p) (by omega)
    obtain ⟨v,b,rfl⟩ := split_last (p:=q) this
    simp only [List.length_append,List.length_cons,List.length_nil] at l e
    let t := u.length - v.length
    let r := zadd (zscale b u) (zscale (-a) (shift v t))
    have len : (shift v t).length = u.length := by rw [shift_len]; unfold t; omega
    have z (y : R) : val r y = cast b * val (u ++ [a]) y -
        cast a * y ^ t * val (v ++ [b]) y := by
      have z := shift_val (v ++ [b]) t y
      rw [shift_last,last,len] at z
      unfold r
      rw [add_val,scale_val,scale_val,cast_neg,last]
      grind
    have lr : r.length < n := by
      unfold r; rw [add_length,scale_length,scale_length,len]; omega
    obtain ⟨k,nz,s,eq⟩ := ih _ lr r (by rw [z,hx,h.1.2]; grind) rfl
    refine ⟨k*b,Int.mul_ne_zero nz (leading h),zadd s (shift [k*a] t),fun y => ?_⟩
    have H := eq y
    rw [z] at H
    rw [cast_mul,add_val,shift_val,cons,nil,cast_mul]
    grind

theorem divides {q : Z} {x : R} (h : Minimal x q) (hq : Primitive q)
    (p : Z) (hx : val p x = 0) (c : Int) : eval q c ∣ eval p c := by
  obtain ⟨k,⟨nz,s,t⟩,min⟩ := least Int.natAbs _ (pseudo h p hx)
  by_cases z : 1 < k.natAbs
  · obtain ⟨d,hd,b,rfl⟩ := prime_factor z
    have m : Div d (zmul q s) := (div_iff _ _).mpr ⟨zscale b p,fun y => by
      rw [mul_val,← t,cast_mul,scale_val]; grind⟩
    obtain ⟨w,v⟩ := (div_iff d s).mp ((gauss hd q s m).resolve_left (hq d hd))
    have dn : d ≠ 0 := by intro a; simp [a] at nz
    have bn : b ≠ 0 := by intro a; simp [a] at nz
    have le := min b ⟨bn,w,fun y => by
      have u := t y
      rw [cast_mul,v] at u
      have := cast_nz dn
      grind⟩
    rw [Int.natAbs_mul] at le
    have := Nat.mul_lt_mul_of_pos_right hd.big (Int.natAbs_pos.mpr bn)
    omega
  · have a := t (cast c)
    rw [at_int,at_int,at_int,← cast_mul,← cast_mul] at a
    have b := cast_inj a
    refine ⟨k * eval s c,?_⟩
    have kk : k = 1 ∨ k = -1 := by omega
    rcases kk with rfl|rfl <;> grind

end EH26.Sweep.Scalar.Field.Uni.R.Enum
