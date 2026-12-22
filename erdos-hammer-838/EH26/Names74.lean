module

public import EH26.Gather74
public import EH26.Pad74
public import EH26.Truth70

/-! The symbol names used at one word, listed in the reader's own
key order. The list is filtered from the sorted keys of the padded table,
so it is descending in the group sizes and in the formal ranks at once. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Names74
open Std Lean.Grind Linear Group54 Describe60 Trajectory Gather74 Column67
open Order69 (Label)
open Order70 (keys token)

open Pad74 (shrink grow pad)
open scoped Classical
variable {a p q N : Nat}

abbrev Lab (p q : Nat) := Fin p ⊕ Fin q
abbrev Nm (p q : Nat) := Name (Fin p) (Fin q)

/-- Common labels sit at place zero. Repeated labels follow the site. -/
def spot (i : Nat) (u : Lab p q) : Nm p q :=
  (false,u,Sum.elim (fun _ => 0) (fun _ => i) u)

theorem spot_inj (i : Nat) (u v : Lab p q) (h : spot i u = spot i v) : u = v :=
  (Prod.mk.inj (Prod.mk.inj h).2).1

def named (x : Truth67.Key a) : Option (Nm p q) := (shrink (token x).1).map fun u => (false,u,x.1)

variable (hp : p ≤ a) (hq : q ≤ a)

def key (j : Nm p q) : Truth67.Key a :=
  match j.2.1 with
  | .inl i => (0,⟨i.val,Nat.lt_of_lt_of_le i.isLt hp⟩)
  | .inr i => (j.2.2,⟨i.val,Nat.lt_of_lt_of_le i.isLt hq⟩)

theorem named_key {x : Truth67.Key a} {j : Nm p q} (h : named x = some j) :
    key hp hq j = x ∧ token x = (grow hp hq j.2.1,j.2.2) := by
  obtain ⟨i,t⟩ := x
  cases i with
  | zero =>
    by_cases lt : t.val < p
    · simp [named,token,shrink,lt] at h
      subst h
      exact ⟨rfl,rfl⟩
    simp [named,token,shrink,lt] at h
  | succ i =>
    by_cases lt : t.val < q
    · simp [named,token,shrink,lt] at h
      subst h
      exact ⟨rfl,rfl⟩
    simp [named,token,shrink,lt] at h

variable (o : Sweep.Pivot.OrderTable (Label a))

def names (N : Nat) : List (Nm p q) := (keys o N).filterMap named

theorem lift_pairs {S : Truth67.Key a → Truth67.Key a → Prop} (h : (keys o N).Pairwise S) :
    (names o N : List (Nm p q)).Pairwise fun x y => S (key hp hq x) (key hp hq y) := by
  apply List.pairwise_filterMap.mpr
  apply h.imp
  intro x y s u hu v hv
  rwa [(named_key hp hq hu).1,(named_key hp hq hv).1]

include hp hq in
theorem nodup : (names o N : List (Nm p q)).Nodup := by
  apply (lift_pairs hp hq o (Order70.nodup o N)).imp
  exact fun h e => h (congrArg _ e)

theorem real {j : Nm p q} (h : j ∈ names o N) :
    j.2.2 ≤ N ∧ token (key hp hq j) = (grow hp hq j.2.1,j.2.2) := by
  obtain ⟨x,hx,e⟩ := List.mem_filterMap.mp h
  obtain ⟨k,t⟩ := named_key hp hq e
  refine ⟨?_,k ▸ t⟩
  have := (Order70.mem o x).mp hx
  rwa [← Order70.token_snd,t] at this

include hp in
theorem mem_common (i : Nat) (u : Fin p) : spot i (.inl u) ∈ (names o N : List (Nm p q)) :=
  List.mem_filterMap.mpr ⟨(0,⟨u.val,Nat.lt_of_lt_of_le u.isLt hp⟩),
    (Order70.mem o _).mpr (Nat.zero_le _),by simp [named,token,shrink,spot]⟩

include hq in
theorem mem_site {i : Nat} (hi : i < N) (u : Fin q) :
    spot (i+1) (.inr u) ∈ (names o N : List (Nm p q)) :=
  List.mem_filterMap.mpr ⟨(i+1,⟨u.val,Nat.lt_of_lt_of_le u.isLt hq⟩),
    (Order70.mem o _).mpr hi,by simp [named,token,shrink,spot]⟩

/-- Ranks descend along the list. -/
theorem ranks : (names o N : List (Nm p q)).Pairwise fun x y =>
    rank (keys o N) (key hp hq y) < rank (keys o N) (key hp hq x) :=
  lift_pairs hp hq o (descending _ (Order70.nodup o N))

section sizes
variable {G : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {D : Fin q → Index → Index → G} {H : Anchors D} {k : Fin p → G}

include hp hq in
/-- Group sizes descend along the same list, for every placement whose
place zero holds the common labels. -/
theorem sizes (t : Table H k) (e : Nat → Index) (inside : ∀ i, i ≤ N → H.Inside (e i))
    (ord : ∀ i j, i ≤ N → j ≤ N → (i < j ↔ e i < e j)) :
    (names (pad (a:=a) t.order) N : List (Nm p q)).Pairwise fun x y =>
      Tiny (Symbols.size H k y.2.1 (e y.2.2)) (Symbols.size H k x.2.1 (e x.2.2)) := by
  have ok := Pad74.pad_valid (a:=a) Sweep.Flags.rational t.order (t.checks Sweep.Flags.rational 3)
  apply (lift_pairs hp hq _ (Order70.sorted _ Sweep.Flags.rational ok N)).imp_of_mem
  intro x y hx hy b
  obtain ⟨bx,tx⟩ := real hp hq _ hx
  obtain ⟨by',ty⟩ := real hp hq _ hy
  have live {j : Nm p q} (h : token (key hp hq j) = (grow hp hq j.2.1,j.2.2)) :
      Live 0 j.2.1 j.2.2 := by
    obtain ⟨s,u,i⟩ := j
    cases u with
    | inl u => exact (congrArg Prod.snd h).symm
    | inr u => trivial
  apply (t.live_iff Sweep.Flags.rational (inside _ bx) (inside _ by')
    ⟨ord _ _ bx by',ord _ _ by' bx⟩ (live tx) (live ty) false).mp
  have sx := (Order70.token_snd (key hp hq x)).symm
  have sy := (Order70.token_snd (key hp hq y)).symm
  rw [tx] at sx
  rw [ty] at sy
  rw [Order70.beats,tx,ty,sx,sy,Pad74.pad_keep] at b
  exact b
end sizes

/-! ### Reading a placed row -/

variable {M : Type} [IntModule M]

include hp hq in
theorem gather (us : List (Lab p q)) (ud : us.Nodup) (c : Lab p q → Row)
    (off : ∀ u, u ∉ us → c u = []) (i : Nat)
    (mem : ∀ u ∈ us, spot i u ∈ (names o N : List (Nm p q))) (V : Nm p q → List M) :
    eval (names o N) V (place c false 0 i) =
      aggregate us (fun u => dot (c u) (V (spot i u))) := by
  unfold eval
  rw [collapse (nodup hp hq o) us ud (spot i) (spot_inj i) mem _ ?_]
  · apply agg_congr
    intro u _
    simp [place,spot]
  rintro ⟨s,u,m⟩ hj h
  unfold place
  split
  · next eq =>
    obtain ⟨rfl,e⟩ := eq
    change m = Sum.elim (fun _ => 0) (fun _ => i) u at e
    subst m
    by_cases hu : u ∈ us
    · exact False.elim (h u hu rfl)
    change dot (c u) _ = 0
    rw [off u hu]
    rfl
  · rfl

end EH26.Frame.Names74
