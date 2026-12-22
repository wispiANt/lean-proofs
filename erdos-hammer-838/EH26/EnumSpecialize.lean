module

public import EH26.EnumFormula

/-! Simultaneous preservation of all rational linear forms on a finite
list of designated sublists, when specializing one free parameter. -/

@[expose] public section
noncomputable section
namespace EH26.Sweep.Scalar.Field.Uni.R.Enum
open Std Lean.Grind

variable {C : List R} {k d : Nat}
    {H : R → Matrix R k d → Prop} {x : R} {m : Matrix R k d}

def Only (H : R → Matrix R k d → Prop) (x : R) (m : Matrix R k d) :=
  ∀ v, H x v ↔ v = m

def Feasible (H : R → Matrix R k d → Prop) (p : Sentence) (x : R) :=
  ∃ m, p.holds (ops R) (extend (ops R) m zeroEnv) ∧ Only H x m

theorem Mat.eq {A : Type} {e : A → Env R} {u v : A → Matrix R k d} (h : Mat e u) (g : Mat e v) :
    Rel e (fun a => u a = v a) := by
  apply (Rel.allList (R.coordinates k d) (fun a i => u a i.1 i.2 = v a i.1 i.2)
    (fun i _ => (h _ _).eq (g _ _))).congr
  exact fun a => ⟨fun j => funext (fun x => funext (fun y => j (x,y) (coord_mem _))),
    by intro t; simp [t]⟩

theorem Family.feasible (h : Family C H) (p : Sentence) : Unary C (Feasible H p) := by
  intro A e c u z
  unfold Feasible
  apply Rel.block
  intro B f r s v g
  have m := Rel.atSentence (env:=fun a => extend (ops R) (v a) zeroEnv)
    (Fn.extend (w:=fun _ => zeroEnv) g (fun _ _ _ => Fn.zero f)) p
  refine m.both ?_
  unfold Only
  apply Rel.every
  intro D j t i w b
  have o := s.comp i
  have q := h j (o.gives c) _ (o z) _ b
  have a := b.eq (i.mat g)
  exact ((q.imp a).both (a.imp q)).congr (fun _ => iff_iff_implies_and_implies.symm)

theorem Family.defines (h : Family C H) (a : Algebraic x) (w : Only H x m) :
    Defines C m := by
  intro A e c v b
  exact (Def.substitute (x:=x) (p:=fun i t => H t (v i)) (Def.ofAlg a) c
    (fun f _ s y g => h f (s.gives c) _ g _ (s.mat b))).congr (fun _ => w _)

theorem dot_cast (m : Matrix R k d) (l : Block k d) (q : Nat → Rat) (n : Nat)
    (hn : n ≤ l.length) :
    dot m l (castM (fun _ j => q j)) n = combine (pick m l 0) q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dot,combine,ih (by omega),weight,dif_pos (show n < l.length by omega)]
    rfl

theorem transfer_form {y b : R} {v : Matrix R k d} (l : Block k d)
    (w : Only H x m) (u : Only H y v) (xy : x < y) (yb : y < b)
    {a : R} (ax : a < x) (stable : ∀ q, Constant H l a b q)
    (locality : ∀ q : Matrix Rat 1 l.length, Vanish H l y (castM q) →
      P.Near false y (fun t => Vanish H l t (castM q)))
    (ind : Independent m l) : Independent v l := by
  intro q z
  apply ind q
  let p : Matrix Rat 1 l.length := fun _ j => q j
  have g : Vanish H l y (castM p) := by
    intro m' h
    rw [(u _).mp h,dot_cast v l q _ (Nat.le_refl _)]
    exact z
  obtain ⟨r,yr,o⟩ := locality p g
  have yr' : y < r := yr
  have t : ∃ d, y < d ∧ d < r ∧ d < b := by
    by_cases h : r < b
    · obtain ⟨d,i,j⟩ := P.between yr'; exact ⟨d,i,j,lt_trans j h⟩
    · obtain ⟨d,i,j⟩ := P.between yb; exact ⟨d,i,by grind,j⟩
  obtain ⟨d,i,j,k⟩ := t
  have s : Somewhere a b (fun t => Vanish H l t (castM p)) :=
    ⟨y,d,lt_trans ax xy,i,k,fun t yt td => o t yt (lt_trans td j)⟩
  have r := stable _ s x ax (lt_trans xy yb) m ((w _).mpr rfl)
  rw [← dot_cast m l q _ (Nat.le_refl _)]
  exact r

def Preserves (H : R → Matrix R k d → Prop) (m : Matrix R k d) (l : Block k d)
    (n : Nat) (y : R) :=
  ∀ z, Algebraic z → High z n → ∀ q : Rat, y = z + rat q →
    ∀ v, Only H y v → Independent m l → Independent v l

theorem preserve_one (h : Family C H) (f : Free (x::C)) (w : Only H x m)
    (l : Block k d) : ∃ n, P.Near false x (Preserves H m l n) := by
  obtain ⟨a,b,ax,xb,s⟩ := regular_generic (H:=H) h f.head l
  obtain ⟨n,j⟩ := uniform (p:=Vanish H l) f.tail (Family.vanish (H:=H) h l)
  refine ⟨n,b,xb,?_⟩
  intro y xy yb z t k q e v u
  subst y
  exact transfer_form l w u xy yb ax s (j z t k q)

theorem preserve_all (h : Family C H) (f : Free (x::C)) (w : Only H x m)
    (ls : List (Block k d)) :
    ∃ n, P.Near false x (fun y => ∀ l ∈ ls, Preserves H m l n y) := by
  induction ls with
  | nil =>
    obtain ⟨y,e⟩ := P.next false x
    exact ⟨0,y,e,by simp⟩
  | cons l ls ih =>
    obtain ⟨n,e⟩ := preserve_one (H:=H) h f w l
    obtain ⟨k,g⟩ := ih
    refine ⟨n+k,(e.and g).mono ?_⟩
    intro y a r t z u b
    rcases List.mem_cons.mp t with eq|t
    · subst r; exact a.1 z u (fun p l => b p (by omega))
    · exact a.2 _ t z u (fun p l => b p (by omega))

theorem specialize (h : Family C H) (f : Free (x::C)) (w : Only H x m)
    {p : Sentence} {ls : List (Block k d)} (e : Meets p ls m) :
    ∃ v, Defines C v ∧ Meets p ls v := by
  obtain ⟨n,g⟩ := preserve_all (H:=H) h f w ls
  have b := generic (p:=Feasible H p) (Family.feasible (H:=H) h p) f.head ⟨m,e.1,w⟩
  obtain ⟨y,t,r⟩ := g.and b
  obtain ⟨z,u,k⟩ := high n
  obtain ⟨q,lo,hi⟩ := dense (show x-z < y-z by have : x < y := t; grind)
  obtain ⟨o,v,a,j⟩ := r (z+rat q) (show x < z+rat q by grind) (show z+rat q < y by grind)
  have alg : Algebraic (z+rat q) := In.algebraic u ((In.self _).add (In.ofRat _ _))
  exact ⟨v,Family.defines (H:=H) h alg j,a,fun l hl => o l hl z u k q rfl v j (e.2 _ hl)⟩

theorem algebraic_solution (p : Sentence) (ls : List (Block k d))
    (h : ∃ m, Meets p ls m) : ∃ m, Meets p ls m ∧ ∀ i j, Algebraic (m i j) := by
  obtain ⟨w,g⟩ := h
  obtain ⟨D,r⟩ := defines_some w
  obtain ⟨C,⟨m,u,v⟩,s⟩ := least List.length
    (fun c => ∃ m, Defines c m ∧ Meets p ls m) ⟨D,w,r,g⟩
  cases C with
  | nil => exact ⟨m,v,defines_nil u⟩
  | cons t C =>
    have f := irredundant u (fun _ z => s _ ⟨m,z,v⟩)
    obtain ⟨H,a,b⟩ := parametrize u
    obtain ⟨x,i,j⟩ := specialize (H:=H) b f a v
    have := s C ⟨x,i,j⟩
    simp at this; omega

theorem search_iff (p : Sentence) (ls : List (Block k d)) :
    (∃ n, yes p ls n = true) ↔ ∃ m, Meets p ls m := by
  rw [yes_iff]
  exact ⟨by rintro ⟨m,h,_⟩; exact ⟨m,h⟩,algebraic_solution p ls⟩

end EH26.Sweep.Scalar.Field.Uni.R.Enum
