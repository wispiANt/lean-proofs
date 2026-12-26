module
public import KSUrectTransfer
@[expose] public section
namespace URect
open Finset KS KSWarning KSLocal U ULocal
noncomputable section
variable {V : Type} [Fintype V] [LinearOrder V]
variable {E : V → V → Prop} {P W : Finset V} {K u t : ℕ}

def radius (t : ℕ) := 2*t+3

open scoped Classical in
def transition (u t K : ℕ) (F : V → V → Prop) :=
  univ.filter fun y => ¬ clean K (radius t) F y ∨
    (root (2*u+1+1) F y ∧ ¬ root (2*t+1+1) F y)

def errors (E : V → V → Prop) (W : Finset V) (K u t : ℕ) :=
  crude W (transition u t K (ext E W))
    (proximity W W (ext E W) K (radius t)) (firstSample E W W)

structure Single (E : V → V → Prop) (P W : Finset V) (K u t : ℕ)
    (y x : V) : Prop where
  yw : y ∉ W
  xw : x ∈ W
  yp : y ∉ P
  xp : x ∉ P
  edge : E y x
  cl : clean K (radius t) (ext E W) y
  quiet : root (2*u+1+1) (ext E W) y → root (2*t+1+1) (ext E W) y
  others : ∀ i, near (ext E W) (radius t) y i → ∀ j ∈ W, E i j → i=y ∧ j=x
  far : ∀ i, near (ext E W) (radius t) y i → i ∉ P

variable {y x : V}
theorem single_from_slot (z : Slots W W) (h : z ∈ firstSample E W W)
    (ok : z ∉ errors E W K u t) (xp : z.2.val ∉ P)
    (away : z.1.val ∉ spoiled (ext E W) K (radius t) P) :
    Single E P W K u t z.1.val z.2.val := by
  classical
  have no := mt (fun h' => mem_filter.mpr ⟨h,h'⟩ : _ → z ∈ errors E W K u t) ok
  obtain ⟨good,none⟩ := not_or.mp no
  have g := not_or.mp (mt (fun a => mem_filter.mpr ⟨mem_univ _,a⟩ :
    _ → z.1.val ∈ transition u t K (ext E W)) good)
  have c := not_not.mp g.1
  have pp := avoid_spoiled away
  refine ⟨z.1.property,z.2.property,pp _ (near_refl _ _ _),xp,(mem_filter.mp h).2,c,
    fun ry => not_not.mp (fun ny => g.2 ⟨ry,ny⟩),?_,
    fun i n => pp i (near_cap (clean_bounded c) n)⟩
  intro i n j hj e
  have iw : i ∉ W := by
    by_cases eq : i = z.1.val
    · exact eq.symm ▸ z.1.property
    obtain ⟨w,edge,_⟩ := near_drop (near_symm n) (Ne.symm eq)
    exact edge.elim (fun e => e.2.1) (fun e => e.2.2)
  let q : Slots W W := (⟨i,iw⟩,⟨j,hj⟩)
  have eq : q = z := by
    by_contra ne
    exact none ⟨q,mem_filter.mpr ⟨mem_univ _,e⟩,ne,mem_prox.mpr (near_cap (clean_bounded c) n)⟩
  exact ⟨congrArg (fun p : Slots W W => p.1.val) eq,congrArg (fun p : Slots W W => p.2.val) eq⟩

theorem Single.neighbor (a : Single E P W K u t y x) (sym : rev E = E)
    {j : V} {r : ℕ} (h : r+2 ≤ radius t) (e : ext E W y j) :
    signal r (ext E W) j y ↔ signal r (outside E P P) j y := by
  have sf : rev (ext E W) = ext E W := sym_cut sym W
  obtain ⟨ne,bl⟩ := clean_safe a.cl _ (.inl e)
  refine sig_transfer (D := r+1) sf (sym_cut sym P) ?_
    (fun i n => ⟨j,.inr (.inl e),n⟩) ne (below_less bl (by unfold radius at h; omega))
  intro i n iy k
  have g := farther n (by omega : r+1 ≤ radius t)
  have iw : i ∉ W := by
    obtain ⟨w,edge,_⟩ := near_drop (near_symm n) (Ne.symm iy)
    exact edge.elim (fun e => e.2.1) (fun e => e.2.2)
  exact ⟨fun e => ⟨e.1,a.far _ g,a.far _ (farther (near_append n (.inr (.inl e))) h)⟩,
    fun e => ⟨e.1,iw,fun kw => iy (a.others i g k kw e.1).1⟩⟩

theorem Single.target (z : Single E P W K u t y x) (sym : rev E = E)
    (ut : u ≤ t) (a : Clock E P) (late : u+1 < a.rank x) :
    ¬ root (2*u+1) (ext E W) y := by
  intro g
  have s : rev (ext E W) = ext E W := sym_cut sym W
  rw [root,s] at g
  have fr : signal (2*u+1) (outside E P P) y x := by
    rw [signal,sym_cut sym]
    intro j jx e sig
    have f : ext E W y j := ⟨e.1,z.yw,fun jw => jx (z.others _ (near_refl _ _ _) _ jw e.1).2⟩
    exact g j f ((z.neighbor sym (by unfold radius; omega) f).mpr sig)
  exact late.not_ge ((a.iff_msg x (u+1)).mpr
    ⟨y,⟨z.edge,z.yp,z.xp⟩,(msg_signal _ _ _ _).mpr fr⟩).2

theorem Single.row (z : Single E P W K u t y x) (sym : rev E = E)
    (ut : u ≤ t) (a : Clock E P) (hy : 0 < a.rank y)
    (hyt : a.rank y ≤ t+1) (ne : a.activator y ≠ x) :
    ¬ root (2*u+1+1) (ext E W) y ∧ a.rank y ≤ u+1 := by
  have s : rev (ext E W) = ext E W := sym_cut sym W
  have sy : rev (outside E P P) = outside E P P := sym_cut sym P
  have act : ∀ j, outside E P P j y → msg (outside E P P) (a.rank y) j y →
      ∃ k, k ≠ x ∧ outside E P P k y ∧ msg (outside E P P) (a.rank y) k y := by
    intro j _e _m
    let i := a.activator y
    obtain ⟨g,yp,ip,step⟩ := a.step y hy
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
    refine ⟨i,ne,⟨g,ip,yp⟩,?_⟩
    rw [hr,msg]
    intro w wy ew
    obtain ⟨lo,hi⟩ := step w wy ew.2.2 ew.1
    obtain ⟨k,ek,mk⟩ := (a.iff_msg w r).mp ⟨lo,by omega⟩
    refine ⟨k,?_,ek,mk⟩
    rintro rfl
    cases r with
    | zero => exact mk
    | succ r =>
      obtain ⟨k,_,e',m'⟩ := mk y wy.symm ⟨g,ip,yp⟩
      have := ((a.iff_msg y r).mpr ⟨k,e',m'⟩).2
      omega
  obtain ⟨j,e,m⟩ := (a.iff_msg y (a.rank y)).mp ⟨hy,le_rfl⟩
  obtain ⟨k,kx,f,mk⟩ := act j e m
  have yk : E y k := by rw [← sym]; exact f.1
  have b : ext E W y k := ⟨yk,z.yw,fun kw => kx (z.others _ (near_refl _ _ _) _ kw yk).2⟩
  have no : ¬ root (2*u+1+1) (ext E W) y := by
    intro g
    have q := z.quiet g
    rw [root,s] at q
    have more (r : ℕ) (le : a.rank y ≤ r) : msg (outside E P P) r k y := by
      induction le with
      | refl => exact mk
      | step _ ih => exact mono _ _ _ _ ih
    exact q k b ((z.neighbor sym (by unfold radius; omega) b).mpr
      ((msg_signal _ t _ _).mp (more _ hyt)))
  refine ⟨no,?_⟩
  by_contra! late
  apply no
  rw [root,s]
  intro i e m
  have si := (z.neighbor sym (by unfold radius; omega) e).mp m
  have g : outside E P P i y := by
    rw [← sy]
    exact ⟨e.1,z.yp,z.far _ ⟨i,.inr (.inl e),near_refl _ _ _⟩⟩
  exact late.not_ge ((a.iff_msg y (u+1)).mpr ⟨i,g,(msg_signal _ _ _ _).mpr si⟩).2
end
end URect
