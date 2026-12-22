module

public import EH26.UniIsolate

/-! Algebraic witnesses for parameter-free scalar formulas. Project
onto one coordinate, isolate a witness by integer tests, then repeat.
This does not impose countably many independence conditions. -/

@[expose] public section
noncomputable section
namespace EH26.Sweep.Scalar.Field.Uni
open EH26.Geo.RealPlane
open scoped Classical

namespace R
open Tree

abbrev zeroEnv := empty (ops R)
abbrev accepts (e : Env R) (t : Tree Bool) := run library.laws.toGround e t = true

def coeff (u : Cell) (t : Term) : List Int :=
  (Poly.collect u t).map (Term.eval intOps (empty intOps))

theorem eval_coeff (u : Cell) (t : Term) (x : R) :
    polynomial (coeff u t) x = t.eval (ops R) (put zeroEnv u x) := by
  rw [← Poly.collect_eval zeroEnv library.toRing x u t]
  have e : (coeff u t).map (ops R).int = Poly.spec (ops R) zeroEnv (Poly.collect u t) := by
    simp only [coeff,List.map_map,Poly.spec]
    exact List.map_congr_left (fun z _ => (empty_eval library.toGround z).symm)
  rw [polynomial,e,P.val_H]

def boundaries (u : Cell) : Tree Bool → List (List Int)
  | .leaf _ => []
  | .ask a f => coeff u a :: (boundaries u (f .neg) ++ boundaries u (f .zero) ++ boundaries u (f .pos))

def Boundary (u : Cell) (t : Tree Bool) (x : R) :=
  ∃ l ∈ boundaries u t, polynomial l ≠ 0 ∧ polynomial l x = 0

theorem locally_fixed (u : Cell) {x : R} (t : Tree Bool) (h : ¬Boundary u t x) :
    P.Near false x (fun y =>
      run library.laws.toGround (put zeroEnv u y) t = run library.laws.toGround (put zeroEnv u x) t) := by
  induction t with
  | leaf v =>
    obtain ⟨y,m⟩ := P.next false x
    exact ⟨y,m,fun _ _ _ => rfl⟩
  | ask a f ih =>
    let p := polynomial (coeff u a)
    have sign_fixed : P.Near false x (fun y => sg (p y) = sg (p x)) := by
      by_cases k : p = 0
      · obtain ⟨y,m⟩ := P.next false x
        exact ⟨y,m,fun _ _ _ => by rw [k]; rfl⟩
      · exact P.near_unit ivt false (fun t => h ⟨_,List.mem_cons_self,k,t⟩)
    have sub (s : Sign) : ¬Boundary u (f s) x := by
      rintro ⟨l,m,e,w⟩
      apply h; refine ⟨l,?_,e,w⟩
      cases s <;> simp [boundaries,m]
    apply (sign_fixed.and (ih (sign (p x)) (sub _))).mono
    intro y hy
    rw [run_ask,run_ask,← eval_coeff,← eval_coeff]
    change run library.laws.toGround _ (f (sign (p y))) = run library.laws.toGround _ (f (sign (p x)))
    rw [P.sign_eq hy.1]
    exact hy.2

theorem boundary_or_rat (u : Cell) (t : Tree Bool) {x : R}
    (h : accepts (put zeroEnv u x) t) :
    ∃ y, (Boundary u t y ∨ ∃ q, y = rat q) ∧ accepts (put zeroEnv u y) t := by
  by_cases k : Boundary u t x
  · exact ⟨x,.inl k,h⟩
  obtain ⟨z,xz,v⟩ := locally_fixed u t k
  obtain ⟨q,a,b⟩ := dense (show x < z from xz)
  exact ⟨rat q,.inr ⟨q,rfl⟩,(v _ a b).trans h⟩

theorem one_witness (u : Cell) (t : Tree Bool) {x : R}
    (h : accepts (put zeroEnv u x) t) :
    ∃ y, Algebraic y ∧ accepts (put zeroEnv u y) t := by
  obtain ⟨y,b,k⟩ := boundary_or_rat u t h
  refine ⟨y,?_,k⟩
  rcases b with ⟨l,_,e,w⟩|⟨q,rfl⟩
  · exact ⟨l,e,w⟩
  · exact rat_algebraic q

def rest (l : List Cell) (u : Cell) := l.filter (· != u)

theorem projected (l : List Cell) (u : Cell) (hu : u ∈ l) (t : Tree Bool) (x : R) :
    accepts (put zeroEnv u x) (projectList (rest l u) t) ↔
    ∃ a, Agrees l zeroEnv a ∧ a 0 u.1 u.2 = x ∧ accepts a t := by
  unfold accepts
  rw [list_iff library.laws]
  constructor
  · rintro ⟨a,h,k⟩
    refine ⟨a,?_,?_,k⟩
    · intro n i j hn
      rw [h _ _ _ (by simp [rest]; grind),put,if_neg (by grind)]
    · rw [h _ _ _ (by simp [rest]),put,if_pos (by simp)]
  · rintro ⟨a,h,k,w⟩
    refine ⟨a,?_,w⟩
    intro n i j hn
    unfold put; split
    · rename_i m; rcases m with ⟨rfl,rfl⟩; exact k
    · apply h
      simp only [rest,List.mem_filter,bne_iff_ne] at hn
      grind

theorem algebraic_list (l s : List Cell) (hs : ∀ u ∈ s, u ∈ l) (t : Tree Bool)
    (h : ∃ a, Agrees l zeroEnv a ∧ accepts a t) :
    ∃ a, Agrees l zeroEnv a ∧ accepts a t ∧ ∀ u ∈ s, Algebraic (a 0 u.1 u.2) := by
  induction s generalizing t with
  | nil => obtain ⟨a,u,v⟩ := h; exact ⟨a,u,v,by simp⟩
  | cons u s ih =>
    obtain ⟨a,g,k⟩ := h
    have m := hs u List.mem_cons_self
    obtain ⟨x,hx,w⟩ := one_witness u _ ((projected l u m t _).mpr ⟨a,g,rfl,k⟩)
    obtain ⟨b,v,e,j⟩ := (projected l u m t _).mp w
    obtain ⟨i,p⟩ := isolate hx
    let pin := i.pin (.var 0 u.1 u.2)
    let both := (compile pin).bind fun z => if z then t else .leaf false
    have spec (c : Env R) : accepts c both ↔ c 0 u.1 u.2 = x ∧ accepts c t := by
      unfold accepts both
      rw [run_bind]
      have eq := (compile_iff library.laws c pin).trans
        ((i.pin_iff c _).trans (p _))
      split
      · rename_i f; exact (and_iff_right (eq.mp f)).symm
      · rename_i f; simp [show c 0 u.1 u.2 ≠ x from mt eq.mpr f]
    obtain ⟨c,n,r,d⟩ := ih (fun y hy => hs _ (List.mem_cons_of_mem _ hy)) both
      ⟨b,v,(spec b).mpr ⟨e,j⟩⟩
    obtain ⟨cx,run⟩ := (spec c).mp r
    refine ⟨c,n,run,fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl|o
    · rw [cx]; exact hx
    · exact d _ o

theorem algebraic_matrix {k d : Nat} (p : Sentence) :
    (Sentence.ex k d p).holds (ops R) zeroEnv ↔
      ∃ M : Matrix R k d, p.holds (ops R) (extend (ops R) M zeroEnv) ∧
        ∀ i j, Algebraic (M i j) := by
  have hz : pad (ops R) zeroEnv = zeroEnv := by funext n i j; cases n <;> rfl
  constructor
  · rintro ⟨M,h⟩
    have a := agrees_extend (o:=ops R) zeroEnv M
    rw [hz] at a
    obtain ⟨b,v,t,g⟩ := algebraic_list (cells k d) (cells k d) (fun _ h => h) (compile p)
      ⟨_,a,(compile_iff library.laws _ _).mpr h⟩
    refine ⟨fun i j => b 0 i j,?_,fun i j => g (i,j) ((cells_iff ..).mpr ⟨i.isLt,j.isLt⟩)⟩
    rw [← hz] at v
    rw [← agrees_read zeroEnv v]
    exact (compile_iff library.laws _ _).mp t
  · rintro ⟨M,h,_⟩; exact ⟨M,h⟩

end R
end EH26.Sweep.Scalar.Field.Uni
