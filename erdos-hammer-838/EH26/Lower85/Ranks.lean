module

public import EH26.Lower85.Homog

/-! Cup and cap ranks of a homogeneous type, and one common square for every
pair of sibling blocks. A cell (p,q) belongs to the ideal of a letter v if some
cup of cost at least p and some cap of cost at least q end at v and their last
edges come from one block for v. No order of slopes is used. -/

@[expose] public section
namespace Connect
open EH25.Opt

/-- Stage at which two letters separate, in either order. -/
abbrev dist (a : Code) (x y : Nat) := a.edge (min x y) (max x y)

theorem dist_comm (a : Code) (x y : Nat) : dist a x y = dist a y x := by
  unfold dist; rw [Nat.min_comm,Nat.max_comm]

theorem dist_lt (a : Code) {x y : Nat} (h : x ≤ y) : dist a x y = a.edge x y := by
  unfold dist; rw [Nat.min_eq_left h,Nat.max_eq_right h]

theorem dist_tri (a : Code) (x y z : Nat) : dist a x z ≤ max (dist a x y) (dist a y z) := by
  rcases Nat.le_total x y with p|p <;> rcases Nat.le_total y z with q|q <;>
    rcases Nat.le_total x z with r|r
  · rw [dist_lt a p,dist_lt a q,dist_lt a r,edge_split a p q]; exact Nat.le_refl _
  · rw [dist_lt a p,dist_lt a q,dist_comm a x z,dist_lt a r]
    have : x = z := by omega
    subst this; rw [a.edge_diag]; exact Nat.zero_le _
  · rw [dist_lt a p,dist_comm a y z,dist_lt a q,dist_lt a r]
    have := edge_split a r q; omega
  · rw [dist_lt a p,dist_comm a y z,dist_lt a q,dist_comm a x z,dist_lt a r]
    have := edge_split a r p; omega
  · rw [dist_comm a x y,dist_lt a p,dist_lt a q,dist_lt a r]
    have := edge_split a p r; omega
  · rw [dist_comm a x y,dist_lt a p,dist_lt a q,dist_comm a x z,dist_lt a r]
    have := edge_split a q r; omega
  · rw [dist_comm a x y,dist_lt a p,dist_comm a y z,dist_lt a q,dist_lt a r]
    have : x = z := by omega
    subst this; rw [a.edge_diag]; exact Nat.zero_le _
  · rw [dist_comm a x y,dist_lt a p,dist_comm a y z,dist_lt a q,dist_comm a x z,dist_lt a r]
    rw [edge_split a q p]; omega

/-- `Run a s c u v`: some chain of sign s with last edge uv costs c. -/
inductive Run (a : Code) (s : Bool) : Nat → Nat → Nat → Prop
  | pair {u v : Nat} : u < v → v ≤ a.last → Run a s (a.edge u v) u v
  | step {c w u v : Nat} : Run a s c w u → u < v → v ≤ a.last → a.sign w u v = s →
      Run a s (c + a.edge u v) u v

variable {a : Code} {s : Bool} {c u v v' : Nat}

theorem Run.lt (h : Run a s c u v) : u < v ∧ v ≤ a.last := by cases h <;> exact ⟨‹_›,‹_›⟩

theorem Run.edge_le (h : Run a s c u v) : a.edge u v ≤ c := by cases h <;> omega

/-- The last letter of a chain can move inside its block. -/
theorem Run.move (g : Homog a) (h : Run a s c u v) (lt : u < v') (hv' : v' ≤ a.last)
    (d : dist a v v' < a.edge u v) : Run a s c u v' := by
  have e := sibling_right a h.lt.1 lt d
  cases h with
  | pair _ _ => rw [← e]; exact .pair lt hv'
  | step r l hv t =>
    rw [← e]
    exact .step r lt hv' ((g.right _ _ _ _ r.lt.1 l lt hv hv' d).symm.trans t)

/-- Largest cost of a chain of sign s, at prices j. -/
def top (a : Code) (s : Bool) : Nat := ((a.runs s).map List.sum).foldr max 0

theorem le_foldr {x : Nat} {xs : List Nat} (h : x ∈ xs) : x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := ih h; omega

theorem increasing_sublist {xs : List Nat} {n : Nat} (h : xs.Pairwise (· < ·)) (b : ∀ x ∈ xs, x < n) :
    xs.Sublist (List.range n) := by
  induction n generalizing xs with
  | zero =>
    have : xs = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => by have := b x hx; omega
    rw [this]; exact .slnil
  | succ n ih =>
    rw [List.range_succ]
    by_cases hn : n ∈ xs
    · obtain ⟨ys,zs,rfl⟩ := List.append_of_mem hn
      obtain ⟨hy,hz,m⟩ := List.pairwise_append.mp h
      have hz' : zs = [] := List.eq_nil_iff_forall_not_mem.mpr fun z hz' => by
        have := (List.pairwise_cons.mp hz).1 z hz'
        have := b z (by simp [hz'])
        omega
      subst hz'
      exact (ih hy (fun y hy' => m y hy' n (by simp))).append (List.Sublist.refl _)
    · exact (ih h (fun x hx => by
        have := b x hx
        have : x ≠ n := fun e => hn (e ▸ hx)
        omega)).trans (List.sublist_append_left _ _)

theorem Run.chain (h : Run a s c u v) : ∀ ys, (u::v::ys).Pairwise (· < ·) →
    (∀ y ∈ ys, y ≤ a.last) → a.turns s (u::v::ys) = true →
    ∃ xs, xs.Pairwise (· < ·) ∧ (∀ x ∈ xs, x ≤ a.last) ∧ a.turns s xs = true ∧
      (a.charges xs).sum = c + (a.charges (v::ys)).sum := by
  induction h with
  | @pair u v lt hv =>
    intro ys p b t
    refine ⟨_,p,?_,t,by simp [Code.charges]⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl|rfl|hx
    · omega
    · exact hv
    · exact b x hx
  | @step c w u v r lt hv sg ih =>
    intro ys p b t
    have wu := r.lt.1
    obtain ⟨xs,p',b',t',e⟩ := ih (v::ys)
      (List.pairwise_cons.mpr ⟨by
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact wu
        · exact Nat.lt_trans wu ((List.pairwise_cons.mp p).1 x hx),p⟩)
      (by
        intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact hv
        · exact b y hy)
      (by rw [Code.turns,sg,t]; simp)
    refine ⟨xs,p',b',t',?_⟩
    rw [e,Code.charges,List.sum_cons]
    omega

theorem Run.le_top (h : Run a s c u v) : c ≤ top a s := by
  obtain ⟨xs,p,b,t,e⟩ := h.chain [] (by simp [h.lt.1]) (by simp) (by simp [Code.turns])
  have m : a.charges xs ∈ a.runs s := (a.mem_runs s _).mpr
    ⟨xs,increasing_sublist p (fun x hx => by have := b x hx; omega),t,rfl⟩
  have := le_foldr (List.mem_map_of_mem (f:=List.sum) m)
  simp only [Code.charges,List.sum_nil,Nat.add_zero] at e
  rw [← e]
  exact this

theorem greatest {P : Nat → Prop} {n : Nat} (ex : ∃ c, P c) (b : ∀ c, P c → c ≤ n) :
    ∃ m, P m ∧ ∀ c, P c → c ≤ m := by
  induction n with
  | zero =>
    obtain ⟨c,h⟩ := ex
    have := b c h
    exact ⟨c,h,fun d hd => by have := b d hd; omega⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨_,h,b⟩
    · exact ih fun c hc => by
        have := b c hc
        have : c ≠ n+1 := fun e => h (e ▸ hc)
        omega

/-- The rank ideal of a letter. -/
def Ideal (a : Code) (v p q : Nat) : Prop :=
  ∃ u u' c d, Run a true c u v ∧ Run a false d u' v ∧ dist a u u' < a.edge u v ∧ p ≤ c ∧ q ≤ d

theorem Ideal.down {p q p' q' : Nat} (h : Ideal a v p q) (hp : p' ≤ p) (hq : q' ≤ q) :
    Ideal a v p' q' := by
  obtain ⟨u,u',c,d,r,r',e,i,j⟩ := h
  exact ⟨u,u',c,d,r,r',e,Nat.le_trans hp i,Nat.le_trans hq j⟩

theorem Ideal.bound {p q : Nat} (h : Ideal a v p q) : p ≤ top a true ∧ q ≤ top a false := by
  obtain ⟨u,u',c,d,r,r',e,i,j⟩ := h
  exact ⟨Nat.le_trans i r.le_top,Nat.le_trans j r'.le_top⟩

/-- **One square per pair of sibling blocks.** Let u, v separate at stage j. The
square (X,X+j] × (Z,Z+j] is outside the ideal of every letter of the block of u
and inside the ideal of every letter of the block of v. -/
theorem common_square (g : Homog a) (pos : ∀ x y, x < y → y ≤ a.last → 1 ≤ a.edge x y)
    {u v : Nat} (lt : u < v) (hv : v ≤ a.last) :
    ∃ X Z, (∀ x, dist a x u < a.edge u v → ¬Ideal a x (X+1) (Z+1)) ∧
      (∀ y ≤ a.last, dist a y v < a.edge u v → Ideal a y (X + a.edge u v) (Z + a.edge u v)) := by
  have side {x : Nat} (h : dist a x u < a.edge u v) : x < v ∧ a.edge x v = a.edge u v := by
    have l : x < v := by
      apply Nat.lt_of_not_le
      intro b
      rw [dist_comm,dist_lt a (by omega : u ≤ x)] at h
      have := edge_split a (Nat.le_of_lt lt) b
      omega
    exact ⟨l,sibling_left a lt l (by rw [dist_comm] at h; exact h)⟩
  have side' {y : Nat} (h : dist a y v < a.edge u v) {x : Nat} (hx : dist a x u < a.edge u v) :
      x < y := by
    apply Nat.lt_of_not_le
    intro b
    have := (side hx).1
    rw [dist_lt a (by omega : y ≤ v)] at h
    have := edge_split a b (Nat.le_of_lt this)
    have := (side hx).2
    omega
  have p1 := pos u v lt hv
  have self : dist a u u < a.edge u v := by unfold dist; rw [Nat.min_self,Nat.max_self,a.edge_diag]; exact p1
  have pick (s : Bool) : ∃ m x, dist a x u < a.edge u v ∧ Run a s m x v ∧
      ∀ c x, dist a x u < a.edge u v → Run a s c x v → c ≤ m := by
    obtain ⟨m,⟨x,h,r⟩,b⟩ := greatest (P:=fun c => ∃ x, dist a x u < a.edge u v ∧ Run a s c x v)
      ⟨_,u,self,.pair lt hv⟩ (fun c ⟨x,_,r⟩ => r.le_top)
    exact ⟨m,x,h,r,fun c x h r => b c ⟨x,h,r⟩⟩
  obtain ⟨m,x1,h1,r1,b1⟩ := pick true
  obtain ⟨n,x2,h2,r2,b2⟩ := pick false
  have lm : a.edge u v ≤ m := (side h1).2 ▸ r1.edge_le
  have ln : a.edge u v ≤ n := (side h2).2 ▸ r2.edge_le
  refine ⟨m - a.edge u v,n - a.edge u v,?_,?_⟩
  · rintro x hx ⟨w,w',c,d,r,r',e,i,j⟩
    obtain ⟨xv,ex⟩ := side hx
    have sg := g.left w w' x v r.lt.1 r'.lt.1 xv hv e
    cases t : a.sign w x v with
    | true =>
      have := b1 _ x hx (.step r xv hv t)
      omega
    | false =>
      have := b2 _ x hx (.step r' xv hv (sg.symm.trans t))
      omega
  · intro y hy h
    rw [Nat.sub_add_cancel lm,Nat.sub_add_cancel ln]
    refine ⟨x1,x2,m,n,r1.move g (side' h h1) hy ?_,r2.move g (side' h h2) hy ?_,?_,
      Nat.le_refl _,Nat.le_refl _⟩
    · rw [dist_comm,(side h1).2]; exact h
    · rw [dist_comm,(side h2).2]; exact h
    · have t := dist_tri a x1 u x2
      rw [dist_comm a u x2] at t
      have e : a.edge x1 y = a.edge x1 v :=
        sibling_right a (side h1).1 (side' h h1) (by
          rw [(side h1).2]; exact (show dist a v y < _ by rw [dist_comm]; exact h))
      rw [e,(side h1).2]
      omega

end Connect
