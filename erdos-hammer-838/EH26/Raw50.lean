module

public import EH26.Span50

/-! A fixed list of earlier positions suffices for all copied tables.
Its length is the ambient width, independent of the extension and cell. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Span50
open Std Trajectory Gap45 Min47 Cell48 Place49 Seed48 Det48
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {C K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K] {n m : Nat}

theorem coherent (N : Model C) (f : Map N.F K) (iv : P.IVT K) :
    Coherent (data (transport f N.r [])) := by
  let g : Env Term := fun l i j => .var (l+1) i j
  have read (xs : List Index) : Subst.Realizes g (env N.r N.vs xs) (raw (data N.r) xs) := by
    intro l i j
    match l with
    | 0 | 1 | 2 => rfl
    | 3 | 4 | 5 | _+6 => simp [g,Term.eval,env,raw,Data.ctx,Data.rows]
  have eq (xs : List Index) :
      raw (data (transport f N.r [])) xs = f.env (raw (data N.r) xs) := by
    funext l i j
    match l with
    | 0 => exact (rows_map f N.r.X xs i j).symm
    | 1 => exact (rows_map f N.r.Z xs i j).symm
    | 2 => rfl
    | 3 | 4 | 5 | _+6 =>
      have z : f.map 0 = 0 := by simpa only [Subst.zero] using f.int 0
      simp [Field.Embedding.env,raw,Data.ctx,Data.rows,z]
  intro xs ys x y e p
  have h : Same (env N.r N.vs xs) (env N.r N.vs ys) := N.good.same xs ys x y e
  rw [eq,eq,f.holds_iff _ (P.library N.iv).laws (P.library iv).laws p,
    f.holds_iff _ (P.library N.iv).laws (P.library iv).laws p]
  exact h.substitute g (read xs) (read ys) p

theorem raw_image (d : Data C K) (coh : Coherent d) (paint : Index.painted d.color)
    (L : Layout C n m) (one : ∃ j, L.terms j = .int 1)
    (J R : Window) (left : J.a < R.a) (right : R.b < J.b)
    (ref : C → Index) (D : ∀ b, Rect K (L.dim b) n) (B : ∀ b, Rect K n (L.dim b))
    (norm : Normalized d L J ref D B)
    (b : C) (xs : List (Seed48.Color d b)) (len : xs.length = n)
    (inc : xs.Pairwise (· < ·)) (mem : ∀ x ∈ xs, R.In x.val) (v : Col K n) :
    Span (xs.map (columns d L.terms b)) v ↔ ∃ w, applyMat (B b) w = v := by
  let V := columns d L.terms b
  have recov (i : Index) (hi : J.In i) (e : d.color i = b) :
      applyMat (B b) (applyMat (D b) (L.vector d i)) = L.vector d i ∧
        ∀ j, 0 < applyMat (D b) (L.vector d i) j := by
    subst b
    exact norm.column i hi
  constructor
  · intro hv
    refine ⟨_,span_induction _ (B b) (D b) ?_ v hv⟩
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact (recov x.val ⟨Lean.Grind.Preorder.lt_trans left (mem x hx).1,Lean.Grind.Preorder.lt_trans (mem x hx).2 right⟩ x.property).1
  rintro ⟨w,rfl⟩
  let W : Window := ⟨R.b,J.b,right⟩
  obtain ⟨x,lx,rx,cx⟩ := paint.1 _ _ right b
  obtain ⟨y,xy,ry,cy⟩ := paint.1 _ _ rx b
  have point : ∃ x i, V x i ≠ 0 := by
    obtain ⟨j,hj⟩ := one
    refine ⟨⟨x,cx⟩,j,?_⟩
    simp only [V,columns,col,hj,Term.eval,ops,Lean.Grind.Ring.intCast_one]
    exact Lean.Grind.Field.zero_ne_one.symm
  obtain ⟨rows,sgn,r⟩ := rank V point (signs d L.terms coh b)
  let ys := xs.take rows.length
  have size : ys.length = rows.length := by simp [ys,len,Nat.min_eq_left r.high]
  have nz : det rows (ys.map V) ≠ 0 := by
    have h := r.positive ys size inc.take
    intro z
    rw [z,Lean.Grind.Semiring.mul_zero] at h
    exact Lean.Grind.Preorder.lt_irrefl _ h
  let u := fun i : Seed48.Slice d W b => applyMat (D b) (L.vector d i.val)
  have inside (i : Seed48.Slice d W b) : J.In i.val :=
    ⟨Lean.Grind.Preorder.lt_trans left (Lean.Grind.Preorder.lt_trans R.lt i.property.1.1),i.property.1.2⟩
  have pos (i : Seed48.Slice d W b) (j : Fin (L.dim b)) : 0 < u i j :=
    (recov _ (inside i) i.property.2).2 j
  have denseI := Seed48.dense d W paint b
  have g : Growth (fun i => values (Natural.value K) (u i)) := by
    apply Natural.frame_growth u pos
    intro p q pq j k jk
    apply amplify denseI (fun z => u z j) (fun z => u z k)
      (fun z => pos z j) (fun z => pos z k) _ p q pq
    intro a t at'
    have h := norm.pair _ _ (inside a) (inside t) at' (a.property.2.trans t.property.2.symm)
    rw [a.property.2] at h
    exact h j k (by omega)
  have hs (i : Seed48.Slice d W b) : Span (ys.map V) (applyMat (B b) (u i)) := by
    unfold u
    rw [(recov _ (inside i) i.property.2).1]
    exact r.span ys size inc.take ⟨i.val,i.property.2⟩
      (fun z hz => show z.val < i.val from Lean.Grind.Preorder.lt_trans (mem z (List.mem_of_mem_take hz)).2 i.property.1.1)
  have full : ∀ z, Span (ys.map V) z → Span (xs.map V) z := by
    intro z hz
    induction hz with
    | zero => exact .zero
    | sample h =>
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      exact .sample (List.mem_map.mpr ⟨i,List.mem_of_mem_take hi,rfl⟩)
    | mix _ _ t a c => exact .mix a c t
  exact full _ (image denseI ⟨x,⟨lx,rx⟩,cx⟩ ⟨y,⟨Lean.Grind.Preorder.lt_trans lx xy,ry⟩,cy⟩ xy u pos g
    (B b) rows _ nz hs w)

open Sweep49 Review49 Cells
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}

structure Samples (D : Ready P) where
  xs : ∀ b, List (Seed48.Color (data P.N.r) b)
  len : ∀ b, (xs b).length = width (.play s l) deg
  inc : ∀ b, (xs b).Pairwise (· < ·)
  mem : ∀ b x, x ∈ xs b → D.blocks.plan.refs.In x.val

theorem samples (D : Ready P) : Nonempty (Samples D) := by
  obtain ⟨xs,h⟩ := Classical.axiomOfChoice (fun b =>
    choose_one P.N.r.color P.N.good.paint D.blocks.plan.refs b (width (.play s l) deg))
  exact ⟨xs,fun b => (h b).1,fun b => (h b).2.1,fun b => (h b).2.2⟩

variable {D : Ready P} (S : Samples D)

def Samples.positions : List Index := l.new.flatMap (fun b => (S.xs b).map Subtype.val)

theorem Samples.inside : ∀ i ∈ S.positions, D.blocks.plan.refs.In i := by
  intro i hi
  obtain ⟨b,_,e⟩ := List.mem_flatMap.mp hi
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp e
  exact S.mem b x hx

theorem Samples.decoded (f : Map P.N.F K) (ivK : EH26.Sweep.Scalar.Field.Uni.P.IVT K)
    (k : Option Index) (ys : List K) (dec : D.Decoded f k ys) :
    let d := data (transport f P.N.r [])
    ∃ a : Fin P.m → K,
      (∀ i, Fiber.Unique (D.θ i) (env (transport f P.N.r []) ys []) (a i)) ∧
      ∀ b v, Span ((S.xs b).map (fun x => P.layout.vector d x.val)) v ↔
        ∃ w, applyMat (scaleCols (divisors d P.layout a D.blocks.plan.ref b)
          (P.layout.readB b a)) w = v := by
  obtain ⟨a,u,_,norm⟩ := Review49.Ready.normal_decoded D f k ys dec
  refine ⟨a,u,fun b v => ?_⟩
  have one : ∃ j, P.layout.terms j = .int 1 := by rw [P.code]; exact Place49.unit s l deg
  exact raw_image _ (coherent P.N f ivK) P.N.good.paint P.layout one (front D)
    D.blocks.plan.refs D.blocks.plan.rIn.1 D.blocks.plan.rb _ _ _ norm b
    (S.xs b) (S.len b) (S.inc b) (S.mem b) v

end EH26.Frame.Span50
