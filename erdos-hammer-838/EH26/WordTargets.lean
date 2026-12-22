module

public import EH26.Word46

/-! One later tuple
is shared by all subwords of the given selection. -/

@[expose] public section
namespace EH26.Frame.Word46
open EH26.Trajectory EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni Gap45
variable {C F : Type} [Lean.Grind.Field F] [LT F]

def words (cs : List C) : Nat → List (List C)
  | 0 => [[]]
  | n+1 => [] :: cs.flatMap fun c => (words cs n).map (List.cons c)

theorem covered {cs : List C} (full : ∀ c, c ∈ cs) {n : Nat} {l : List C}
    (h : l.length ≤ n) : l ∈ words cs n := by
  induction n generalizing l with
  | zero =>
    simp at h
    simp [h,words]
  | succ n ih =>
    cases l with
    | nil => exact List.mem_cons_self
    | cons a l =>
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨a,full a,List.mem_map.mpr ⟨l,ih (by simpa using h),rfl⟩⟩)

def unpack (m : Nat) : Env Term
  | 0,i,j => if i = 0 ∧ j < m then .var j 0 0 else .int 0
  | l+1,i,j => .var (m+l) i j

theorem tail (vs : List F) (e : Env F) (l i j : Nat) :
    stack vs e (vs.length+l) i j = e l i j := by
  induction vs with
  | nil => simp [stack]
  | cons a vs ih =>
    rw [List.length_cons,Nat.succ_add]
    exact ih

theorem entry (vs : List F) (e : Env F) (i : Nat) (h : i < vs.length) :
    stack vs e i 0 0 = vs[i] := by
  induction vs generalizing i with
  | nil => simp at h
  | cons x vs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using h)

def vector {m : Nat} (vs : List F) (h : vs.length = m) : Matrix F 1 m :=
  fun _ j => vs[j.val]'(h ▸ j.isLt)

theorem unpack_ok {m : Nat} (vs : List F) (h : vs.length = m) (e : Env F) :
    Subst.Realizes (unpack m) (stack vs e) (extend (ops F) (vector vs h) e) := by
  subst m
  intro l i j
  cases l with
  | succ l => exact tail vs e l i j
  | zero =>
    simp only [extend,unpack,Nat.lt_one_iff]
    by_cases hi : i = 0
    · by_cases hj : j < vs.length
      · simp only [hi,hj,and_self,if_true,dif_pos,Term.eval,vector,entry]
      · simp [hj,Term.eval]
    · simp [hi,Term.eval]

def Bounded (d : Data C F) (k : Nat) :=
  ∀ cs, k < List.length cs → d.targets cs = []

def templates (d : Data C F) (k : Nat) :=
  ((words d.colors k).flatMap d.targets).map (Subst.apply (unpack d.m))

def Common (d : Data C F) (xs : List Index) (x : F) :=
  ∃ w, ∀ zs : List Index, zs.Sublist xs → d.Target zs x w

variable {d : Data C F} {k : Nat} {xs : List Index} {x y : F}

variable [LE F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [Lean.Grind.OrderedRing F]

theorem common (iv : P.IVT F) (full : ∀ c, c ∈ d.colors) (b : Bounded d k)
    (h : Agree d xs (width d.m k) (lower d.m k (templates d k)) [x] [y]) :
    Common d xs x → Common d xs y := by
  rintro ⟨w,hw⟩
  let vs := List.ofFn (w 0)
  have len : vs.length = d.m := List.length_ofFn
  have eq : vector vs len = w := by
    funext i j
    rw [show i = 0 by omega]
    simp [vector,vs]
  obtain ⟨us,lu,agree⟩ := iterate iv h vs len
  refine ⟨vector us lu,?_⟩
  intro zs sub p hp
  have bound : zs.length ≤ k := by
    apply Classical.byContradiction
    intro exceed
    rw [b _ (by simp; omega)] at hp
    contradiction
  have code := covered full (l:=zs.map d.color) (n:=k) (by simpa using bound)
  have mem : Subst.apply (unpack d.m) p ∈ templates d k :=
    List.mem_map.mpr ⟨p,List.mem_flatMap.mpr ⟨_,code,hp⟩,rfl⟩
  have ident (ts : List F) (z : F) :
      around d (ts ++ [z]) zs = stack ts (Data.withOne z (d.ctx ⟨[],[]⟩ zs)) := by
    unfold around
    induction ts with
    | nil => rfl
    | cons a ts ih => simp only [List.cons_append,stack,ih]
  have good := agree zs (mem_rows.mpr ⟨sub,bound⟩) _ mem
  rw [ident,ident,Subst.holds (unpack_ok vs len _),Subst.holds (unpack_ok us lu _),eq] at good
  exact good.mp (hw zs sub p hp)

end EH26.Frame.Word46
