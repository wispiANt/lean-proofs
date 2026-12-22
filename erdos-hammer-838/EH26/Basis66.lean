module

public import EH26.Basis64

/-! Adapted row generators for a finite column. Work directly in an
ordered additive group, clearing denominators before every exchange.
No assumption about rationality of the leading ratios is needed. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Basis66
open Std Lean.Grind Linear Group54 Joint55
variable {G : Type} [IntModule G] {X Y L : List G} {x y : G}

def Comb (X : List G) (x : G) := ∃ m : Int, m ≠ 0 ∧ ∃ p : Row, m • x = dot p X

theorem Comb.of_row (p : Row) (X : List G) : Comb X (dot p X) :=
  ⟨1,by decide,p,IntModule.one_zsmul _⟩

theorem Comb.gen (h : x ∈ X) : Comb X x := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem h
  refine ⟨1,by decide,List.replicate a.length 0 ++ [1],?_⟩
  rw [tail_dot,dot,dot,AddCommMonoid.add_zero]

theorem Comb.add (h : Comb X x) (k : Comb X y) : Comb X (x+y) := by
  obtain ⟨m,hm,p,hp⟩ := h
  obtain ⟨n,hn,q,hq⟩ := k
  refine ⟨m*n,Int.mul_ne_zero hm hn,sum (times n p) (times m q),?_⟩
  rw [dot_sum,dot_times,dot_times,← hp,← hq,IntModule.zsmul_add,
    ← IntModule.mul_zsmul,← IntModule.mul_zsmul,Int.mul_comm n m]

theorem Comb.scale (h : Comb X x) (n : Int) : Comb X (n • x) := by
  obtain ⟨m,hm,p,hp⟩ := h
  refine ⟨m,hm,times n p,?_⟩
  rw [dot_times,← hp,← IntModule.mul_zsmul,← IntModule.mul_zsmul,Int.mul_comm n m]

theorem Comb.cancel {n : Int} (nz : n ≠ 0) (h : Comb X (n • x)) : Comb X x := by
  obtain ⟨m,hm,p,hp⟩ := h
  exact ⟨m*n,Int.mul_ne_zero hm nz,p,by rw [IntModule.mul_zsmul,hp]⟩

theorem Comb.row (h : ∀ y ∈ Y, Comb X y) (p : Row) : Comb X (dot p Y) := by
  induction p generalizing Y with
  | nil => exact of_row [] X
  | cons m p ih =>
    cases Y with
    | nil => exact of_row [] X
    | cons a Y =>
      exact ((h a List.mem_cons_self).scale m).add
        (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem Comb.replace (h : Comb Y x) (k : ∀ y ∈ Y, Comb X y) : Comb X x := by
  obtain ⟨m,hm,p,hp⟩ := h
  exact cancel hm (hp.symm ▸ row k p)

theorem exchange (h : Comb (Y ++ L) x) (out : ¬Comb L x) :
    ∃ T : List G, T.length + 1 = Y.length ∧ ∀ y ∈ Y, Comb (T ++ x::L) y := by
  induction Y with
  | nil => exact False.elim (out h)
  | cons y Y ih =>
    obtain ⟨m,hm,p,hp⟩ := h
    have elim (k : Comb (Y ++ L) x) :
        ∃ T : List G, T.length + 1 = (y::Y).length ∧ ∀ z ∈ y::Y, Comb (T ++ x::L) z := by
      obtain ⟨T,t,e⟩ := ih k
      refine ⟨y::T,by simp [t],?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact .gen List.mem_cons_self
      exact (e _ hz).replace (fun _ hu => .gen (List.mem_cons_of_mem _ hu))
    cases p with
    | nil => exact elim ⟨m,hm,[],hp⟩
    | cons a p =>
      rw [List.cons_append,dot] at hp
      by_cases z : a = 0
      · rw [z,IntModule.zero_zsmul,AddCommMonoid.zero_add] at hp
        exact elim ⟨m,hm,p,hp⟩
      refine ⟨Y,rfl,?_⟩
      have u : Comb (Y ++ x::L) x := .gen (by simp)
      have v : Comb (Y ++ x::L) (dot p (Y ++ L)) :=
        .row (fun _ h => .gen (List.mem_append.mpr
          ((List.mem_append.mp h).imp_right (List.mem_cons_of_mem _)))) _
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · apply Comb.cancel z
        have e := (u.scale m).add (v.scale (-1))
        rw [hp,IntModule.neg_zsmul,IntModule.one_zsmul,
          AddCommMonoid.add_assoc,AddCommGroup.add_neg_cancel,AddCommMonoid.add_zero] at e
        exact e
      exact .gen (List.mem_append_left _ hb)

variable [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] {g : G}

def values (X : List G) (rs : List Row) := rs.map fun p => dot p X

/-- Coefficients beyond the length of the list are ignored by dot. -/
def Vanish (p : Row) (n : Nat) := ∀ m ∈ p.take n, m = 0

def Free (g : G) (Y : List G) :=
  ∀ p, Tiny (magnitude (dot p Y)) g → Vanish p Y.length

def Covered (g : G) (Y : List G) (x : G) :=
  ∃ n : Int, n ≠ 0 ∧ ∃ p, Tiny (magnitude (n • x + dot p Y)) g

omit [LE G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem free_cons (h : Free g Y) (out : ¬Covered g Y x) : Free g (x :: Y) := by
  intro p hp
  cases p with
  | nil => simp [Vanish]
  | cons n p =>
    rw [dot] at hp
    have z : n = 0 := Classical.byContradiction fun nz => out ⟨n,nz,p,hp⟩
    rw [z,IntModule.zero_zsmul,AddCommMonoid.zero_add] at hp
    simp only [Vanish,List.length_cons,List.take_succ_cons,List.forall_mem_cons]
    exact ⟨z,h p hp⟩

omit [IsLinearOrder G] [OrderedAdd G] in
theorem Covered.of_comb (hg : 0 < g) (h : Comb Y x) : Covered g Y x := by
  obtain ⟨n,nz,p,hp⟩ := h
  exact ⟨n,nz,times (-1) p,by rw [dot_neg,hp,AddCommGroup.add_neg_cancel]; exact zero_tiny hg⟩

theorem Covered.positive (h : Covered g Y x) :
    ∃ n : Nat, 0 < n ∧ ∃ p, Tiny (magnitude (n • x + -dot p Y)) g := by
  obtain ⟨m,nz,p,hp⟩ := h
  match m with
  | (n : Nat) =>
    refine ⟨n,by omega,times (-1) p,?_⟩
    rw [dot_neg,AddCommGroup.neg_neg,← IntModule.zsmul_natCast_eq_nsmul]
    exact hp
  | -(n+1 : Nat) =>
    refine ⟨n+1,by omega,p,?_⟩
    rw [IntModule.neg_zsmul,IntModule.zsmul_natCast_eq_nsmul] at hp
    rw [← mag_neg,show -((n+1) • x + -dot p Y) = -((n+1) • x) + dot p Y by grind]
    exact hp

structure Step (X : List G) (g : G) (rs : List Row) : Prop where
  sizes : ∀ r ∈ rs, Comparable (magnitude (dot r X)) g
  independent : Free g (values X rs)
  covers : ∀ p, Comparable (magnitude (dot p X)) g → Covered g (values X rs) (dot p X)

omit [IsLinearOrder G] [OrderedAdd G] in
/-- Build a rational basis of the quotient at one size. Every extension
consumes one generator of the original column by exact exchange. -/
theorem step (X : List G) (hg : 0 < g) :
    ∃ rs : List Row, rs.length ≤ X.length ∧ Step X g rs := by
  suffices ∀ k (T : List G) (rs : List Row), T.length = k → k + rs.length = X.length →
      (∀ x ∈ X, Comb (T ++ values X rs) x) →
      (∀ r ∈ rs, Comparable (magnitude (dot r X)) g) → Free g (values X rs) →
      ∃ us : List Row, us.length ≤ X.length ∧ Step X g us from
    this X.length X [] rfl rfl (fun _ h => .gen (List.mem_append_left _ h))
      (by simp) (by simp [Free,Vanish,values])
  intro k
  induction k with
  | zero =>
    intro T rs len count spans sizes free
    have : T = [] := List.eq_nil_of_length_eq_zero len
    subst T
    exact ⟨rs,by omega,sizes,free,fun p _ => Covered.of_comb hg (Comb.row spans p)⟩
  | succ n ih =>
    intro T rs len count spans sizes free
    by_cases ok : ∀ p, Comparable (magnitude (dot p X)) g → Covered g (values X rs) (dot p X)
    · exact ⟨rs,by omega,sizes,free,ok⟩
    simp only [Classical.not_forall] at ok
    obtain ⟨p,hp,out⟩ := ok
    obtain ⟨U,ul,ex⟩ := exchange (Comb.row spans p) (fun h => out (.of_comb hg h))
    apply ih U (p::rs) (by omega) (by simp; omega)
    · intro x hx
      apply (spans x hx).replace
      intro y hy
      rcases List.mem_append.mp hy with h|h
      · exact ex y h
      exact .gen (List.mem_append_right _ (List.mem_cons_of_mem _ h))
    · exact List.forall_mem_cons.mpr ⟨hp,sizes⟩
    exact free_cons free out

omit [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem vanish_dot {p : Row} (h : Vanish p X.length) : dot p X = 0 := by
  induction p generalizing X with
  | nil => rfl
  | cons a p ih =>
    cases X with
    | nil => rfl
    | cons x X =>
      simp only [Vanish,List.length_cons,List.take_succ_cons,List.forall_mem_cons] at h
      rw [dot,h.1,IntModule.zero_zsmul,AddCommMonoid.zero_add,ih h.2]

theorem bounded_add (a : Bounded (magnitude x) g) (b : Bounded (magnitude y) g) :
    Bounded (magnitude (x+y)) g := by
  obtain ⟨m,u⟩ := a
  obtain ⟨n,v⟩ := b
  refine ⟨m+n,?_⟩
  rw [NatModule.add_nsmul]
  unfold magnitude at *
  split at u <;> split at v <;> split <;> grind

theorem Step.bounds {rs : List Row} (s : Step X g rs) (hg : 0 < g) (p : Row) :
    Bounded (magnitude (dot p (values X rs))) g ∧
    (dot p (values X rs) ≠ 0 → Bounded g (magnitude (dot p (values X rs)))) := by
  constructor
  · have upper (Y : List G) (h : ∀ y ∈ Y, Bounded (magnitude y) g) (q : Row) :
        Bounded (magnitude (dot q Y)) g := by
      induction q generalizing Y with
      | nil => exact (zero_tiny hg).bounded
      | cons m q ih =>
        cases Y with
        | nil => exact (zero_tiny hg).bounded
        | cons a Y =>
          exact bounded_add ((scale_bound m a).trans (h a List.mem_cons_self))
            (ih Y (fun y hy => h y (List.mem_cons_of_mem _ hy)))
    apply upper
    intro y hy
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
    exact (s.sizes r hr).1
  · intro nz
    apply Classical.byContradiction
    intro h
    exact nz (vanish_dot (s.independent p ((tiny_iff _ _).mpr h)))

def size (X : List G) (p : Row) := magnitude (dot p X)

structure Flag (X : List G) (ps : List Row) (blocks : Row → List Row) : Prop where
  sizes : Sizes (size X) ps
  steps : ∀ p ∈ ps, Step X (size X p) (blocks p)
  bound : ∀ p ∈ ps, (blocks p).length ≤ X.length

omit [IsLinearOrder G] [OrderedAdd G] in
theorem flag (X : List G) {ps : List Row} (s : Sizes (size X) ps) :
    ∃ blocks, Flag X ps blocks := by
  classical
  have h (p) : ∃ rs : List Row, p ∈ ps → rs.length ≤ X.length ∧ Step X (size X p) rs := by
    by_cases hp : p ∈ ps
    · obtain ⟨rs,a,b⟩ := step X (s.pos p hp)
      exact ⟨rs,fun _ => ⟨a,b⟩⟩
    exact ⟨[],fun h => False.elim (hp h)⟩
  obtain ⟨blocks,hb⟩ := Classical.axiomOfChoice h
  exact ⟨blocks,s,fun p hp => (hb p hp).2,fun p hp => (hb p hp).1⟩

variable {ps : List Row} {blocks : Row → List Row}

/-- At the largest surviving size, clear a positive denominator and
subtract a combination of that block. -/
theorem Flag.reduce (F : Flag X ps blocks) (r : Row) (hr : 0 < size X r) :
    ∃ p ∈ ps, ∃ n : Nat, 0 < n ∧ ∃ q : Row,
      Tiny (size X (sum (times n r) (times (-1) (combine q (blocks p))))) (size X r) := by
  obtain ⟨p,hp,e⟩ := F.sizes.covers r hr
  obtain ⟨n,hn,q,t⟩ := ((F.steps p hp).covers r e).positive
  refine ⟨p,hp,n,hn,q,?_⟩
  unfold values at t
  rw [combination] at t
  rw [size,dot_sum,dot_neg,dot_times,IntModule.zsmul_natCast_eq_nsmul]
  exact t.right e.2

theorem Flag.induction (F : Flag X ps blocks) (P : Row → Prop)
    (kernel : ∀ p, dot p X = 0 → P p)
    (lower : ∀ p ∈ ps, ∀ r (n : Nat) q, 0 < n →
      P (sum (times n r) (times (-1) (combine q (blocks p)))) → P r)
    (p : Row) : P p := by
  suffices ∀ k (xs : List G), X.length < k + xs.length →
      (∀ x ∈ xs, 0 < x) → xs.Pairwise (fun x y => ¬Comparable x y) →
      (∀ x ∈ xs, RealizesSize X x) → ∀ r, (∀ x ∈ xs, Tiny (size X r) x) → P r from
    this (X.length+1) [] (by simp) (by simp) (by simp) (by simp) p (by simp)
  intro k
  induction k with
  | zero =>
    intro xs len pos diff ex
    have := size_bound X xs pos diff ex
    omega
  | succ k ih =>
    intro xs len pos diff ex r lt
    by_cases h : 0 < size X r
    · obtain ⟨u,hu,n,hn,q,t⟩ := F.reduce r h
      apply lower u hu r n q hn
      have real : RealizesSize X (size X r) := ⟨r,bounded_of_le (le_refl _),bounded_of_le (le_refl _)⟩
      refine ih (size X r :: xs) (by simp; omega) (by simp [h]; exact pos)
        (List.pairwise_cons.mpr ⟨fun x hx => (lt x hx).not_tied,diff⟩)
        (by simp [real]; exact ex) _ ?_
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact t
      exact t.trans (lt x hx)
    apply kernel
    unfold size magnitude at h
    split at h <;> grind

open Trajectory Describe60

def increments (w : Index → List G) (i j : Index) :=
  List.zipWith (fun x y => y + -x) (w i) (w j)

/-- Construct both adapted families simultaneously for the homogeneous
array. Each is indexed by precisely the representatives used in the
common and anchored symbol order, including in the presence of ties
within a size. -/
theorem simultaneous {C : List G} {w : Index → List G} (hom : Group54.Homogeneous C w)
    {l r : Index} (dense : Dense Index) (lr : l < r) :
    ∃ ps qs : List Row, ps.length ≤ (w l).length ∧
      qs.length ≤ (C ++ (w l ++ w r)).length ∧
      ∃ H : Anchors (fun b => inc w (ps.get b)),
        H.l = l ∧ H.r = r ∧ Nonempty (Table H (common C w l r qs.get)) ∧
        ∃ P Q, Flag (increments w l r) ps P ∧ Flag (C ++ (w l ++ w r)) qs Q := by
  obtain ⟨ps,qs,a,b,P,Q,H,hl,hr,s⟩ := finite_symbols hom dense lr
  have eq : size (increments w l r) = (fun u => inc w u l r) := by
    funext u
    rw [size,increments,diff_dot u (hom.width l r)]
    rfl
  obtain ⟨p,hp⟩ := flag (increments w l r) (ps := ps) (by rw [eq]; exact P _ _ lr)
  obtain ⟨q,hq⟩ := flag _ (ps := qs) Q
  exact ⟨ps,qs,a,b,H,hl,hr,exists_table s,p,q,hp,hq⟩

end EH26.Frame.Basis66
