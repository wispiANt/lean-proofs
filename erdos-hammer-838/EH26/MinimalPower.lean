module

public import EH26.MinimalSubst

/-! Restrict to a convex copy, enlarge the exterior with the actual
supports and interpret the smaller program in the real closed power. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Min47
open Std Trajectory Gap45 EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {C F : Type} [Lean.Grind.Field F] [LT F]

def diag (U : Ultra Trials) (x : F) := U.pack (fun _ => x)

def liftWorld (U : Ultra Trials) (r : World C F) : World C (U.Power F) :=
  ⟨r.color,r.colors,fun i j => diag U (r.X i j),fun i j => diag U (r.Z i j),
    fun i j => diag U (r.base i j),r.goals⟩

def free {m : Nat} (U : Ultra Trials) (w : Trials → Matrix F 1 m) (xs : List F) :=
  List.ofFn (U.matrix w 0) ++ xs.map (diag U)

variable (U : Ultra Trials) (r : World C F) {m : Nat} (w : Trials → Matrix F 1 m) (xs : List F)

omit [LT F] in
theorem env_lift (is : List Index) :
    env (liftWorld U r) (free U w xs) is =
      U.assign (fun i => env r (List.ofFn (w i 0) ++ xs) is) := by
  funext l i j
  match l with
  | 0 =>
    by_cases h : j < m
    · simp [free,env,Ultra.assign,List.getElem?_append_left,h,Ultra.matrix]
    simp only [free,env,Ultra.assign]
    have e (a : Fin m → F) := List.getElem?_append_right
      (l₁:=List.ofFn a) (l₂:=xs) (i:=j) (by simp; omega)
    simp only [List.getElem?_append_right (l₁:=List.ofFn (U.matrix w 0)) (i:=j)
      (by simp; omega),e,List.length_ofFn,List.getElem?_map]
    cases xs[j-m]? <;> rfl
  | 1 | 2 =>
    simp only [env,Data.rows,liftWorld,Ultra.assign]
    cases is[i]? <;> rfl
  | 3 | _+4 => rfl

variable (v : List F) (y : F) (p q : Index → Prop) (s : Support) (t : List Bool)
  (g : Sentence) (a : Trials → Matrix F 1 v.length) (x : F)

theorem pull (is : List Index) (u : Sentence) :
    u.holds (ops (U.Power F)) (env (liftWorld U (reduce r s t v.length g)) (free U a xs) is) ↔
    (focus r v y xs p q).AtLimit s x U (U.matrix a) (is.map (copy t))
      (Subst.apply (forward v.length) u) := by
  erw [env_lift,U.los,Data.limit_iff]
  exact U.congr (U.all fun i =>
    (Subst.holds (forward_ok r v y xs p q s t g (a i) is x) u).symm)

theorem smaller (h : Good r (v ++ y::xs)) {J : Window}
    (inside : ∀ is, Increasing is → J.On (is.map (copy t)))
    (defn : Cells.Fiber.Unique g ((focus r v y xs p q).ctx s []) x)
    (ok : (focus r v y xs p q).Replacement J s x U (U.matrix a)) :
    Good (liftWorld U (reduce r s t v.length g)) (free U a xs) := by
  refine ⟨restriction h.paint t,h.full,?_,?_,?_,?_⟩
  · obtain ⟨k,hk⟩ := bounded r v y xs p q h
    refine ⟨k,fun cs lt => ?_⟩
    change (goalsAt r v.length cs).map _ = []
    exact congrArg (List.map _) (hk cs lt)
  · intro z hz
    rcases List.mem_append.mp hz with m|m
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
      have test := ok.1 [] ⟨by simp [Increasing],by simp⟩ (bound i.val)
        (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩)))
      erw [Data.limit_iff] at test
      have e := U.mono test (q:=fun t => -1 < a t 0 i ∧ a t 0 i < 1) (by
        intro t b
        have z := (box_iff _ _).mp b
        simpa [Data.point,extend,focus,i.isLt] using z)
      exact (U.and_iff _ _).mp e
    · obtain ⟨b,mb,rfl⟩ := List.mem_map.mp m
      have u := h.box b (by simp [mb])
      exact ⟨(U.const _).mpr u.1,(U.const _).mpr u.2⟩
  · intro is hi u hu
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp hu
    have m : b ∈ (focus r v y xs p q).targets ((is.map (copy t)).map r.color) := by
      rw [List.map_map]; exact mb
    have test := ok.1 _ (inside is hi) _ m
    rw [env_lift,U.los]
    exact U.mono ((Data.limit_iff (focus r v y xs p q) _ _ U a _ _).mp test) fun i k =>
      (insert_iff r v y xs p q s t g (a i) is b).mpr ⟨x,defn,k⟩
  · intro is js hi hj eq u
    rw [pull U r xs v y p q s t g a x,pull U r xs v y p q s t g a x]
    exact ok.2 _ _ (inside is hi) (inside js hj) (by rw [List.map_map,List.map_map]; exact eq) _

end EH26.Frame.Min47
