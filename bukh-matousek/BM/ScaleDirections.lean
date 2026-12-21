module

public import BM.ScaleRealize
public import BM.Anchored
public import BM.CompileRows

@[expose] public section

/-! Finite directions from a single sample, using the sign modulo
all elements infinitesimal relative to the chosen positive scale. -/
noncomputable section
namespace BM.Scale
open Std Lean.Grind EH26.Frame EH26.Frame.Linear EH26.Trajectory EH26.Sweep.Scalar.Field
open scoped Classical
variable {G : Type} [IntModule G] [LT G] [LE G] [LawfulOrderLT G]
  [IsLinearOrder G] [OrderedAdd G] {s : Sample G} {d k : Nat} {ts : List Test}
  {g : G}

def snap (g x : G) : Sign := if Tiny (magnitude x) g then .zero else sgn x

theorem bound_pos {a : G} (hg : 0 < g) (h : Bounded g a) : 0 < a := by
  obtain ⟨n,hn⟩ := h
  by_cases le : a ≤ 0
  · have h' := OrderedAdd.nsmul_le_nsmul (k:=n) le
    rw [NatModule.nsmul_zero] at h'
    grind
  grind

def coarse (hg : 0 < g) : Comparison G where
  lt x y := Bounded g (y-x)
  irrefl x := by
    intro h
    have := bound_pos hg h
    grind
  trans := by
    intro x y z a b
    have := bound_pos hg b
    exact a.trans (bounded_of_le (by grind))
  split := by
    intro x y a z
    rcases LinearOrder.trichotomy (z-x) (y-z) with h|h|h
    · right; exact a.trans ⟨1+1,by rw [NatModule.add_nsmul,NatModule.one_nsmul]; grind⟩
    · right; exact a.trans ⟨1+1,by rw [NatModule.add_nsmul,NatModule.one_nsmul]; grind⟩
    · left; exact a.trans ⟨1+1,by rw [NatModule.add_nsmul,NatModule.one_nsmul]; grind⟩
  add := by
    intro x y z
    rw [show y + z - (x+z) = y-x by grind]
  scale := by
    intro n x y
    have eq : (n+1) • y - (n+1) • x = (n+1) • (y-x) := by
      rw [← IntModule.zsmul_natCast_eq_nsmul,← IntModule.zsmul_natCast_eq_nsmul,
        ← IntModule.zsmul_natCast_eq_nsmul,IntModule.zsmul_sub]
    rw [eq]
    constructor
    · exact fun h => h.trans ⟨n+1,le_refl _⟩
    intro h
    have le := OrderedAdd.nsmul_le_nsmul (k:=n) (Preorder.le_of_lt (bound_pos hg h))
    rw [NatModule.nsmul_zero] at le
    exact h.trans (bounded_of_le (by rw [NatModule.add_one_nsmul]; grind))

theorem coarse_sign (hg : 0 < g) (x : G) : (coarse hg).sign x = snap g x := by
  simp only [Comparison.sign,coarse,snap,magnitude,sgn,tiny_iff]
  have l := bound_pos (a := -x) hg
  have r := bound_pos (a := x) hg
  simp only [show 0-x = -x by grind,show x-0=x by grind]
  grind

theorem snap_add (hg : 0 < g) {x y : G} (tiny : Tiny (magnitude y) g) :
    snap g (x+y) = snap g x := by
  have z : snap g y = .zero := by simp [snap,tiny]
  rw [← coarse_sign hg,Comparison.sign] at z
  let R := coarse hg
  have a : ¬R.lt y 0 := by intro hy; rw [ite_eq_left hy] at z; contradiction
  have b : ¬R.lt 0 y := by intro hy; rw [ite_eq_right a,ite_eq_left hy] at z; contradiction
  have ab : ¬R.lt (x+y) x := by
    simpa [AddCommMonoid.add_comm,AddCommMonoid.zero_add,AddCommMonoid.add_zero] using mt (R.add y 0 x).mp a
  have ba : ¬R.lt x (x+y) := by
    simpa [AddCommMonoid.add_comm,AddCommMonoid.zero_add,AddCommMonoid.add_zero] using mt (R.add 0 y x).mp b
  have one : R.lt (x+y) 0 ↔ R.lt x 0 :=
    ⟨fun h => (R.split h x).resolve_left ab,fun h => (R.split h (x+y)).resolve_left ba⟩
  have two : R.lt 0 (x+y) ↔ R.lt 0 x :=
    ⟨fun h => (R.split h x).resolve_right ba,fun h => (R.split h (x+y)).resolve_right ab⟩
  rw [← coarse_sign hg,← coarse_sign hg]
  change R.sign (x+y) = R.sign x
  simp only [Comparison.sign,one,two]

variable {M : Type} [IntModule M] [LT M] [LE M] [LawfulOrderLT M]
  [IsLinearOrder M] [OrderedAdd M]
  (div : Divisible M) (nz : Nonzero M) (e : Divisible G) (h : Homogeneous s d k ts)

theorem common_error (l r p : Index) (hg : 0 < g) (t : Test)
    (a : ∀ b ∈ t.each, Tiny (magnitude (residual s l r b p)) g) :
    snap g (t.val s.y (List.replicate t.each.length (s.x p))) = snap g (fixed s l r t) := by
  have aux (rs : List Row) (h : ∀ b ∈ rs, Tiny (magnitude (residual s l r b p)) g) :
      Tiny (magnitude ((rs.zipWith dot (List.replicate rs.length (s.x p))).sum -
        (rs.map (base s l r)).sum)) g := by
    induction rs with
    | nil =>
      simp only [List.zipWith_nil_left,List.map_nil,List.sum_nil,show (0:G)-0 = 0 by grind]
      exact zero_tiny hg
    | cons b rs ih =>
      have u := tiny_sum (h b (by simp)) (ih (fun i hi => h _ (List.mem_cons_of_mem _ hi)))
      unfold residual at u
      rw [List.length_cons,List.replicate_succ,List.zipWith_cons_cons,List.map_cons,List.sum_cons,List.sum_cons]
      rw [show ∀ w x y z : G, w+x-(y+z) = w-y+(x-z) by intros; grind]
      exact u
  have key := snap_add (x:=fixed s l r t) hg (aux t.each a)
  rw [← key]
  apply congrArg
  unfold fixed Test.val
  grind

open BM.Compile
include div nz e h
theorem common_direction (l r p : Index) (hg : 0 < g) :
    ∃ y b : List M, y.length = d ∧ b.length = k ∧ ∀ t ∈ ts,
      (∀ a ∈ t.each, Tiny (magnitude (residual s l r a p)) g) →
      sgn (t.val y (List.replicate t.each.length b)) = snap g (fixed s l r t) := by
  let D : Dir G 1 0 := ⟨fun _ => s.y,fun _ => s.x p,Fin.elim0⟩
  let a : Name 1 0 := .inl 0
  obtain ⟨xs,_,hx⟩ := pack D (d:=d) (k:=k) ⟨fun _ => h.width,fun _ => h.repeated p,fun i => Fin.elim0 i⟩
  obtain ⟨ys,_,key⟩ := (coarse hg).signs div nz e xs (ts.map fun t => coeffRow d k t a)
  have sz := sized 1 0 d k ys
  refine ⟨_,_,sz.1 0,sz.2.1 0,fun t ht htiny => ?_⟩
  have line := key _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
  rw [dot_coeff,dot_coeff,hx,coarse_sign] at line
  exact line.trans (common_error l r p hg t htiny)

theorem repeated_direction (l r p j : Index) (hg : 0 < g) :
    ∃ w : List M, w.length = k ∧ ∀ t ∈ ts, ∀ a ∈ t.each,
      Tiny (magnitude (residual s l r a j)) g →
      sgn (dot a w) = snap g (residual s l r a p) := by
  have diff (a : Row) (xs ys : List G) (len : xs.length = ys.length) :
      dot a (xs.zipWith (· - ·) ys) = dot a xs - dot a ys := by
    induction a generalizing xs ys with
    | nil => simp [dot]; grind
    | cons i a ih =>
      cases xs <;> cases ys <;> simp [dot] at len ⊢
      · grind
      rw [ih _ _ len,IntModule.zsmul_sub]; grind
  obtain ⟨w,lw,hw⟩ := (coarse hg).signs div nz e
    ((s.x p).zipWith (· - ·) (s.x j)) (ts.flatMap Test.each)
  refine ⟨w,by simpa [h.repeated] using lw,fun t ht a ha tiny => ?_⟩
  rw [hw a (List.mem_flatMap.mpr ⟨t,ht,ha⟩),coarse_sign,diff _ _ _ (by rw [h.repeated,h.repeated])]
  have neg : Tiny (magnitude (-(residual s l r a j))) g := by
    rw [show ∀ u : G, magnitude (-u) = magnitude u by
      intro u; unfold magnitude; split <;> split <;> grind]
    exact tiny
  rw [← snap_add (x:=residual s l r a p) hg neg]
  apply congrArg
  unfold residual
  grind

omit div nz e h

theorem res_right {a : Row} {l r p : Index} (q : ¬Distance.Rising (delta s a)) :
    magnitude (residual s l r a p) = delta s a p r := by
  rw [residual,base,ite_eq_right q,delta]
  unfold magnitude
  split <;> split <;> grind

omit [LE G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem res_left {a : Row} {l r p : Index} (q : Distance.Rising (delta s a)) :
    magnitude (residual s l r a p) = delta s a l p := by
  rw [residual,base,ite_eq_left q,delta]

variable {B : Type} {ps : B → Row} (H : Anchors (fun b => delta s (ps b)))

theorem residual_rep (b : B) (p : Index) :
    magnitude (residual s H.l H.r (ps b) p) = H.rep b p := by
  by_cases q : Distance.Rising (delta s (ps b))
  · rw [res_left q,H.left q]
  rw [res_right q,H.right q]

include h in
theorem Homogeneous.residual_comparable {l r p : Index} (lp : l < p) (pr : p < r)
    {a b : Row} (tie : Comparable (delta s a l r) (delta s b l r)) :
    Comparable (magnitude (residual s l r a p)) (magnitude (residual s l r b p)) := by
  have e : ∀ i j, i < j → Comparable (delta s a i j) (delta s b i j) :=
    fun _ _ ij => (h.parallel (Preorder.lt_trans lp pr) ij a b).same tie
  by_cases q : Distance.Rising (delta s a)
  · rw [res_left q,res_left ((same_direction e).mp q)]
    exact e _ _ lp
  rw [res_right q,res_right (mt (same_direction e).mpr q)]
  exact e _ _ pr

include h in
theorem Homogeneous.res_bound {p j : Index} (hp : H.Inside p) (hj : H.Inside j)
    (a : Row) (b : B)
    (bound : Bounded (magnitude (residual s H.l H.r a p)) (H.rep b p)) :
    Bounded (magnitude (residual s H.l H.r a j)) (H.rep b j) := by
  have x : Increasing [H.l,p,H.r] := by simp [Increasing,H.room,hp.1,hp.2]
  have y : Increasing [H.l,j,H.r] := by simp [Increasing,H.room,hj.1,hj.2]
  have g : Linked (context s [H.l,p,H.r]) (context s [H.l,j,H.r])
      (magnitude (residual s H.l H.r a p)) (magnitude (residual s H.l H.r a j)) := by
    by_cases q : Distance.Rising (delta s a)
    · rw [res_left q,res_left q]
      exact h.gap x y rfl (by simp) (by simp) a
    rw [res_right q,res_right q]
    exact h.gap x y rfl (by simp) (by simp) a
  obtain ⟨n,hn⟩ := bound
  exact ⟨n,((g.alike (h.link_rep H x y rfl (by simp) (by simp) b
    (i:=p) (j:=j) (by simp)) (h.uniform _ _ x y rfl) n).1).mp hn⟩

include h div nz e in
theorem anchored_direction (b : B) {p : Index} (hp : H.Inside p) :
    ∃ w : List M, w.length = k ∧ ∀ t ∈ ts, ∀ a ∈ t.each,
      Bounded (magnitude (residual s H.l H.r a p)) (H.rep b p) →
      sgn (dot a w) = snap (H.rep b p) (residual s H.l H.r a p) := by
  have pick : ∃ j, H.Inside j ∧ Tiny (H.rep b j) (H.rep b p) := by
    by_cases q : Distance.Rising (delta s (ps b))
    · obtain ⟨j,lj,jp⟩ := H.dense _ _ hp.1
      have hj : H.Inside j := ⟨lj,Preorder.lt_trans jp hp.2⟩
      exact ⟨j,hj,H.rising q hj jp⟩
    obtain ⟨j,pj,jr⟩ := H.dense _ _ hp.2
    have hj : H.Inside j := ⟨Preorder.lt_trans hp.1 pj,jr⟩
    exact ⟨j,hj,H.falling q hj pj⟩
  obtain ⟨j,hj,tiny⟩ := pick
  have pos : 0 < H.rep b p := by simpa only [NatModule.zero_nsmul] using tiny 0
  obtain ⟨w,lw,hw⟩ := repeated_direction div nz e h H.l H.r p j pos
  exact ⟨w,lw,fun t ht a ha bound => hw t ht a ha (tiny.left (h.res_bound H hp hj a b bound))⟩

end BM.Scale
