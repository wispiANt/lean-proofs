module

public import EH26.EnumDerivative

/-! Primitive elements of finite tuples, via projection and differentiation. -/

@[expose] public section
noncomputable section
namespace EH26.Sweep.Scalar.Field.Uni.R.Enum
open Std Lean.Grind

theorem line_alg {a b : R} (ha : Algebraic a) (hb : Algebraic b) (c : Int) :
    Algebraic (line a b (cast c)) := by
  obtain ⟨i,g⟩ := isolate ha
  obtain ⟨j,h⟩ := isolate hb
  let s := Sentence.both (i.pin (.var 0 0 0)) (.both (j.pin (.var 0 0 1))
    (.equal (.var 0 0 2) (.add (.var 0 0 0) (.mul (.int c) (.var 0 0 1)))))
  have e (M : Matrix R 1 3) : s.holds (ops R) (extend (ops R) M zeroEnv) ↔
      M 0 0 = a ∧ M 0 1 = b ∧ M 0 2 = line (M 0 0) (M 0 1) (cast c) := by
    simp [s,Sentence.holds,Isolator.pin_iff,Term.eval,extend,g,h]
    intros; rfl
  have v : (Sentence.ex 1 3 s).holds (ops R) zeroEnv :=
    ⟨fun _ k => if k = 0 then a else if k = 1 then b else line a b (cast c),
      (e _).mpr ⟨rfl,rfl,rfl⟩⟩
  obtain ⟨M,t,k⟩ := (algebraic_matrix s).mp v
  obtain ⟨u,w,f⟩ := (e M).mp t
  rw [u,w] at f
  rw [← f]; exact k _ _

theorem integer_point {p : P R} (nz : p ≠ 0) : ∃ c : Int, p (cast c) ≠ 0 := by
  obtain ⟨a,m⟩ := P.above p.roots
  obtain ⟨_,q,_,u⟩ := bounds a
  obtain ⟨n,v⟩ := arch q
  have w : a < cast n := lt_trans u ((lt_rat q (n:Rat)).mpr v)
  exact ⟨n,fun h => lt_irrefl _ (lt_trans w (m _ ((P.mem _ _).mpr ⟨nz,h⟩)))⟩

theorem line_in (a b : R) (c : Int) (l : Bi) :
    In (line a b (cast c)) (restrictLine a b l (cast c)) := by
  induction l with
  | nil => rw [restrictLine,P.val_zero]; exact In.zero _
  | cons p l ih =>
    change In _ (val p (cast c) + line a b (cast c) * restrictLine a b l (cast c))
    rw [at_int]
    exact (In.ofInt _ _).add ((In.self _).mul ih)

theorem primitive_pair {a b : R} (ha : Algebraic a) (hb : Algebraic b) :
    ∃ x, Algebraic x ∧ In x a ∧ In x b := by
  obtain ⟨l,h,k⟩ := regular ha hb
  obtain ⟨c,nz⟩ := integer_point k
  let x := line a b (cast c)
  have hx : Algebraic x := line_alg ha hb c
  have e := slope_line a b l c
  have z : P.slope (cast c) (0 : P R) = 0 :=
    P.slope_eq (by intro y; simp only [P.val_zero]; grind)
  rw [h.2,z,P.val_zero] at e
  have ib : In x b := In.solve hx (line_in a b c _) nz (line_in a b c _) e.symm
  have r : a = x - cast c * b := by unfold x; rw [line_eq]; grind
  exact ⟨x,hx,by rw [r]; exact (In.self _).sub ((In.ofInt _ _).mul ib),ib⟩

theorem primitive_list (l : List R) (h : ∀ a ∈ l, Algebraic a) :
    ∃ x, Algebraic x ∧ ∀ a ∈ l, In x a := by
  induction l with
  | nil => exact ⟨rat 0,rat_algebraic _,by simp⟩
  | cons a l ih =>
    obtain ⟨b,hb,m⟩ := ih (fun y hy => h _ (List.mem_cons_of_mem _ hy))
    obtain ⟨x,hx,u,v⟩ := primitive_pair (h _ List.mem_cons_self) hb
    exact ⟨x,hx,List.forall_mem_cons.mpr ⟨u,fun y hy => v.trans (m _ hy)⟩⟩

theorem primitive {I : Type} (indices : Sweep.Enum I) (f : I → R) (a : ∀ i, Algebraic (f i)) :
    ∃ g : Generator, g.check = true ∧ ∃ x, g.Denotes x ∧
      ∃ v : I → Vec g.dim, ∀ i, read x g.dim (v i) = f i := by
  obtain ⟨x,hx,m⟩ := primitive_list (indices.list.map f) (by simp [a])
  obtain ⟨g,t,r⟩ := generate hx
  have rep (i : I) := coordinates r.2 (m _ (List.mem_map_of_mem (indices.all i)))
  exact ⟨g,t,x,r,fun i => (rep i).choose,fun i => (rep i).choose_spec⟩

end EH26.Sweep.Scalar.Field.Uni.R.Enum
