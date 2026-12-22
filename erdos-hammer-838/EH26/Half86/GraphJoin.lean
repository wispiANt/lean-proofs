module

public import EH26.Half86.GraphCode

/-! Joining two trees at a fixed time with a fixed first total. The root with
the larger stage is opened first, the first tree wins ties. -/

@[expose] public section
namespace Half
open EH25.Opt Erdos838.Core
namespace Tr

/-- The concatenation of a word of length d and a word, with relative mass q. -/
def glue (d : Nat) (q : Rat) (x y : Lf) : Lf := ⟨fun t => x.c t + y.c (t-d), q*(x.p*y.p)⟩

/-- Delay all tests and change the leaves. -/
def remap (d : Nat) (g : Lf → Lf) : Tr Lf → Tr Lf
  | leaf a => leaf (g a)
  | node s t l r => node s (t+d) (l.remap d g) (r.remap d g)

def join (d : Nat) (q : Rat) : Tr Lf → Tr Lf → Tr Lf
  | leaf a, B => B.remap d (glue d q a)
  | node s t l r, leaf b => (node s t l r).remap 0 (fun x => glue d q x b)
  | node s t l r, node s' t' l' r' =>
    if s' ≤ s then node s t (join d q l (node s' t' l' r')) (join d q r (node s' t' l' r'))
    else node s' (t'+d) (join d q (node s t l r) l') (join d q (node s t l r) r')
termination_by A B => sizeOf A + sizeOf B

def mass : Tr Lf → Rat
  | leaf a => a.p
  | node _ _ l r => l.mass + r.mass

/-- Masses of the blocks before stage j. -/
def blocks (j : Nat) : Tr Lf → List Rat
  | leaf a => [a.p]
  | node s _ l r => if s ≤ j then [l.mass + r.mass] else l.blocks j ++ r.blocks j

theorem leaves_remap (d : Nat) (g : Lf → Lf) : ∀ T : Tr Lf, (T.remap d g).leaves = T.leaves.map g
  | leaf _ => rfl
  | node _ _ l r => by simp only [remap, leaves, leaves_remap d g l, leaves_remap d g r, List.map_append]

theorem size_remap (d : Nat) (g : Lf → Lf) : ∀ T : Tr Lf, (T.remap d g).size = T.size
  | leaf _ => rfl
  | node _ _ l r => by simp only [remap, size, size_remap d g l, size_remap d g r]

theorem mass_remap (d : Nat) (g : Lf → Lf) (c : Rat) (h : ∀ x, (g x).p = c*x.p) :
    ∀ T : Tr Lf, (T.remap d g).mass = c*T.mass
  | leaf a => h a
  | node _ _ l r => by
    simp only [remap, mass, mass_remap d g c h l, mass_remap d g c h r, Rat.mul_add]

theorem blocks_remap (d j : Nat) (g : Lf → Lf) (c : Rat) (h : ∀ x, (g x).p = c*x.p) :
    ∀ T : Tr Lf, (T.remap d g).blocks j = (T.blocks j).map (c * ·)
  | leaf a => by simp only [remap, blocks, h, List.map_cons, List.map_nil]
  | node s _ l r => by
    simp only [remap, blocks, blocks_remap d j g c h l, blocks_remap d j g c h r,
      mass_remap d g c h]
    split
    · simp only [List.map_cons, List.map_nil, Rat.mul_add]
    · rw [List.map_append]

section Join
variable (d : Nat) (q : Rat)

theorem size_join (A B : Tr Lf) : (join d q A B).size = A.size * B.size := by
  induction A, B using join.induct with
  | case1 a B => rw [join, size_remap]; simp [size]
  | case2 s t l r b => rw [join, size_remap]; simp [size]
  | case3 s t l r s' t' l' r' h i1 i2 =>
    rw [join, if_pos h, size, i1, i2, size.eq_def (node s t l r), Nat.add_mul]
  | case4 s t l r s' t' l' r' h i1 i2 =>
    rw [join, if_neg h, size, i1, i2, size.eq_def (node s' t' l' r'), Nat.mul_add]

theorem mass_join (A B : Tr Lf) : (join d q A B).mass = q*(A.mass*B.mass) := by
  induction A, B using join.induct with
  | case1 a B => rw [join, mass_remap _ _ (q*a.p) (fun x => by simp only [glue]; grind)]; simp only [mass]; grind
  | case2 s t l r b =>
    rw [join, mass_remap _ _ (q*b.p) (fun x => by simp only [glue]; grind)]
    generalize node s t l r = A
    simp only [mass]; grind
  | case3 s t l r s' t' l' r' h i1 i2 =>
    rw [join, if_pos h, mass, i1, i2, mass.eq_def (node s t l r)]; grind
  | case4 s t l r s' t' l' r' h i1 i2 =>
    rw [join, if_neg h, mass, i1, i2, mass.eq_def (node s' t' l' r')]; grind

theorem leaves_join (A B : Tr Lf) : ∀ z ∈ (join d q A B).leaves,
    ∃ x ∈ A.leaves, ∃ y ∈ B.leaves, z = glue d q x y := by
  induction A, B using join.induct with
  | case1 a B =>
    intro z hz
    rw [join, leaves_remap, List.mem_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact ⟨a, List.mem_singleton.mpr rfl, y, hy, rfl⟩
  | case2 s t l r b =>
    intro z hz
    rw [join, leaves_remap, List.mem_map] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨x, hx, b, List.mem_singleton.mpr rfl, rfl⟩
  | case3 s t l r s' t' l' r' h i1 i2 =>
    intro z hz
    rw [join, if_pos h, leaves, List.mem_append] at hz
    rcases hz with hz|hz
    · obtain ⟨x, hx, y⟩ := i1 z hz
      exact ⟨x, by rw [leaves, List.mem_append]; exact .inl hx, y⟩
    · obtain ⟨x, hx, y⟩ := i2 z hz
      exact ⟨x, by rw [leaves, List.mem_append]; exact .inr hx, y⟩
  | case4 s t l r s' t' l' r' h i1 i2 =>
    intro z hz
    rw [join, if_neg h, leaves, List.mem_append] at hz
    rcases hz with hz|hz
    · obtain ⟨x, hx, y, hy, e⟩ := i1 z hz
      exact ⟨x, hx, y, by rw [leaves, List.mem_append]; exact .inl hy, e⟩
    · obtain ⟨x, hx, y, hy, e⟩ := i2 z hz
      exact ⟨x, hx, y, by rw [leaves, List.mem_append]; exact .inr hy, e⟩

theorem total_single {ι : Type} (a : ι) (F : ι → Rat) : total [a] F = F a := by
  simp only [total, Rat.add_zero]

/-- The blocks of a join are the products of the blocks. -/
theorem blocks_join (j : Nat) (F : Rat → Rat) (A B : Tr Lf) :
    total ((join d q A B).blocks j) F =
      total (A.blocks j) fun x => total (B.blocks j) fun y => F (q*(x*y)) := by
  induction A, B using join.induct with
  | case1 a B =>
    rw [join, blocks_remap _ _ _ (q*a.p) (fun x => by simp only [glue]; grind), total_map]
    simp only [blocks, total_single]
    exact total_congr' _ _ _ fun y _ => congrArg F (by grind)
  | case2 s t l r b =>
    rw [join, blocks_remap _ _ _ (q*b.p) (fun x => by simp only [glue]; grind), total_map]
    generalize node s t l r = A
    simp only [blocks, total_single]
    exact total_congr' _ _ _ fun y _ => congrArg F (by grind)
  | case3 s t l r s' t' l' r' h i1 i2 =>
    rw [join, if_pos h, blocks]
    by_cases hj : s ≤ j
    · rw [if_pos hj, blocks.eq_def j (node s t l r), blocks.eq_def j (node s' t' l' r')]
      simp only [if_pos hj, if_pos (Nat.le_trans h hj), total_single, mass_join]
      rw [mass.eq_def (node s' t' l' r')]
      exact congrArg F (by grind)
    · rw [if_neg hj, total_append, i1, i2, blocks.eq_def j (node s t l r)]
      simp only [if_neg hj, total_append]
  | case4 s t l r s' t' l' r' h i1 i2 =>
    rw [join, if_neg h, blocks]
    by_cases hj : s' ≤ j
    · rw [if_pos hj, blocks.eq_def j (node s t l r), blocks.eq_def j (node s' t' l' r')]
      simp only [if_pos hj, if_pos (show s ≤ j by omega), total_single, mass_join]
      rw [mass.eq_def (node s t l r)]
      exact congrArg F (by grind)
    · rw [if_neg hj, total_append, i1, i2, blocks.eq_def j (node s' t' l' r'), ← total_add]
      simp only [if_neg hj, total_append]
end Join

theorem wf_remap {d e L b : Nat} {g : Lf → Lf} (hL : e + d ≤ L)
    (h : ∀ x y t, (g x).c (t+d) + y ≤ (g x).c (t+d) + y)
    (gap : ∀ x y s t, x.c t + s ≤ y.c t → (g x).c (t+d) + s ≤ (g y).c (t+d)) :
    ∀ {T : Tr Lf} {b : Nat}, T.Wf Lf.c e b → (T.remap d g).Wf Lf.c L b
  | leaf _, _, _ => trivial
  | node s t l r, _, ⟨s1,sb,tl,wl,wr,ga⟩ => by
    refine ⟨s1,sb,by omega,wf_remap (b:=b) hL h gap wl,wf_remap (b:=b) hL h gap wr,?_⟩
    intro x hx y hy
    rw [leaves_remap, List.mem_map] at hx hy
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    exact gap x y s t (ga x hx y hy)

theorem path_glue {d e a a' : Nat} {q : Rat} {x y : Lf} (hx : Path d a x.c) (hy : Path e a' y.c) :
    Path (d+e) (a+a') (glue d q x y).c := by
  refine ⟨?_,?_,?_,?_⟩
  · show x.c 0 + y.c (0-d) = 0
    rw [Nat.zero_sub, hx.zero, hy.zero]
  · intro t
    exact Nat.add_le_add (hx.up t) (hy.mono (by omega))
  · intro t
    show x.c (t+1) + y.c (t+1-d) ≤ x.c t + y.c (t-d) + 1
    rcases Nat.lt_or_ge t d with h|h
    · rw [show t+1-d = 0 by omega, show t-d = 0 by omega]
      have := hx.one t; omega
    · rw [show t+1-d = t-d+1 by omega, hx.tot t h, hx.tot (t+1) (by omega)]
      have := hy.one (t-d); omega
  · intro t h
    show x.c t + y.c (t-d) = _
    rw [hx.tot t (by omega), hy.tot _ (by omega)]

theorem wf_join {d e a a' b : Nat} (q : Rat) (A B : Tr Lf) (hA : ∀ x ∈ A.leaves, Path d a x.c)
    (hB : ∀ y ∈ B.leaves, Path e a' y.c) (wA : A.Wf Lf.c d b) (wB : B.Wf Lf.c e b) :
    (join d q A B).Wf Lf.c (d+e) b := by
  induction A, B using join.induct generalizing b with
  | case1 u B =>
    rw [join]
    refine wf_remap (b:=b) (by omega) (fun _ _ _ => Nat.le_refl _) ?_ wB
    intro x y s t h
    simp only [glue, Nat.add_sub_cancel]; omega
  | case2 s t l r u =>
    rw [join]
    refine wf_remap (b:=b) (by omega) (fun _ _ _ => Nat.le_refl _) ?_ wA
    intro x y s t h
    simp only [glue, Nat.add_zero]; omega
  | case3 s t l r s' t' l' r' h i1 i2 =>
    obtain ⟨s1,sb,tl,wl,wr,ga⟩ := wA
    have wB' : (node s' t' l' r').Wf Lf.c e s := ⟨wB.1,h,wB.2.2⟩
    have hl : ∀ x ∈ l.leaves, Path d a x.c :=
      fun x hx => hA x (by rw [leaves, List.mem_append]; exact .inl hx)
    have hr : ∀ x ∈ r.leaves, Path d a x.c :=
      fun x hx => hA x (by rw [leaves, List.mem_append]; exact .inr hx)
    rw [join, if_pos h]
    refine ⟨s1,sb,by omega,i1 hl hB wl wB',i2 hr hB wr wB',?_⟩
    intro z hz z' hz'
    obtain ⟨x, hx, y, hy, rfl⟩ := leaves_join _ _ _ _ z hz
    obtain ⟨x', hx', y', hy', rfl⟩ := leaves_join _ _ _ _ z' hz'
    have := ga x hx x' hx'
    simp only [glue]
    rw [show t-d = 0 by omega, (hB y hy).zero, (hB y' hy').zero]
    omega
  | case4 s t l r s' t' l' r' h i1 i2 =>
    obtain ⟨s1,sb,tl,wl,wr,ga⟩ := wB
    have wA' : (node s t l r).Wf Lf.c d s' := ⟨wA.1,by omega,wA.2.2⟩
    have hl : ∀ x ∈ l'.leaves, Path e a' x.c :=
      fun x hx => hB x (by rw [leaves, List.mem_append]; exact .inl hx)
    have hr : ∀ x ∈ r'.leaves, Path e a' x.c :=
      fun x hx => hB x (by rw [leaves, List.mem_append]; exact .inr hx)
    rw [join, if_neg h]
    refine ⟨s1,sb,by omega,i1 hA hl wA' wl,i2 hA hr wA' wr,?_⟩
    intro z hz z' hz'
    obtain ⟨x, hx, y, hy, rfl⟩ := leaves_join _ _ _ _ z hz
    obtain ⟨x', hx', y', hy', rfl⟩ := leaves_join _ _ _ _ z' hz'
    have := ga y hy y' hy'
    simp only [glue, Nat.add_sub_cancel]
    rw [(hA x hx).tot _ (by omega), (hA x' hx').tot _ (by omega)]
    omega

/-- The blocks before a stage at or above all decisions form one block. -/
theorem blocks_all {T : Tr Lf} {L b j : Nat} (w : T.Wf Lf.c L b) (h : b ≤ j) : T.blocks j = [T.mass] := by
  cases T with
  | leaf => rfl
  | node s t l r => rw [blocks, if_pos (Nat.le_trans w.2.1 h), mass]

/-! ### Decisions -/

/-- A tree of words of length L with a ones, positive masses of sum 1. -/
structure Good (L a b : Nat) (T : Tr Lf) : Prop where
  wf : T.Wf Lf.c L b
  path : ∀ x ∈ T.leaves, Path L a x.c
  unit : T.mass = 1
  pos : ∀ x ∈ T.leaves, 0 < x.p

abbrev Opt := Rat × Tr Lf × Tr Lf

/-- All options at one time d: a right comb of threshold tests. -/
def comb (s d : Nat) : List Opt → Tr Lf
  | [] => leaf ⟨fun _ => 0, 0⟩
  | [o] => join d o.1 o.2.1 o.2.2
  | o :: o' :: os => node s d (join d o.1 o.2.1 o.2.2) (comb s d (o' :: os))

/-- Increasing first counts with gaps at least s. -/
def Fits (s d e a : Nat) : Nat → List Opt → Prop
  | _, [] => True
  | lo, o :: os => 0 < o.1 ∧ ∃ x y, lo ≤ x ∧ x + y = a ∧ Good d x s o.2.1 ∧ Good e y s o.2.2 ∧
      Fits s d e a (x+s) os

section Comb
variable {s d e a : Nat}

theorem comb_good : ∀ (os : List Opt) (lo : Nat), os ≠ [] → 1 ≤ s → Fits s d e a lo os →
    (comb s d os).Wf Lf.c (d+e) s ∧ (∀ z ∈ (comb s d os).leaves, Path (d+e) a z.c) ∧
      (∀ z ∈ (comb s d os).leaves, 0 < z.p) ∧ ∀ z ∈ (comb s d os).leaves, lo ≤ z.c d
  | [], _, h, _, _ => absurd rfl h
  | o :: os, lo, _, s1, ⟨q0,x,y,lx,xy,gA,gB,rest⟩ => by
    have jw := wf_join o.1 o.2.1 o.2.2 gA.path gB.path gA.wf gB.wf
    have jp : ∀ z ∈ (join d o.1 o.2.1 o.2.2).leaves, Path (d+e) a z.c ∧ 0 < z.p ∧ z.c d = x := by
      intro z hz
      obtain ⟨u, hu, v, hv, rfl⟩ := leaves_join _ _ _ _ z hz
      refine ⟨xy ▸ path_glue (gA.path u hu) (gB.path v hv),
        Rat.mul_pos q0 (Rat.mul_pos (gA.pos u hu) (gB.pos v hv)), ?_⟩
      show u.c d + v.c (d-d) = x
      rw [Nat.sub_self, (gB.path v hv).zero, (gA.path u hu).tot d (Nat.le_refl _)]
      rfl
    cases os with
    | nil =>
      exact ⟨jw, fun z hz => (jp z hz).1, fun z hz => (jp z hz).2.1, fun z hz => by
        rw [(jp z hz).2.2]; exact lx⟩
    | cons o' os =>
      obtain ⟨cw,cp,cq,cl⟩ := comb_good (o'::os) (x+s) (by simp) s1 rest
      refine ⟨⟨s1,Nat.le_refl _,by omega,jw,cw,?_⟩,?_,?_,?_⟩
      · intro z hz z' hz'
        rw [(jp z hz).2.2]; exact cl z' hz'
      all_goals
        intro z hz
        rw [comb, leaves, List.mem_append] at hz
        rcases hz with hz|hz
      · exact (jp z hz).1
      · exact cp z hz
      · exact (jp z hz).2.1
      · exact cq z hz
      · rw [(jp z hz).2.2]; exact lx
      · have := cl z hz; omega

theorem comb_mass : ∀ (os : List Opt) (lo : Nat), Fits s d e a lo os →
    (comb s d os).mass = total os fun o => o.1
  | [], _, _ => rfl
  | [o], lo, ⟨_,_,_,_,_,gA,gB,_⟩ => by
    rw [comb, mass_join, gA.unit, gB.unit, total_single]; grind
  | o :: o' :: os, lo, ⟨_,x,_,_,_,gA,gB,rest⟩ => by
    rw [comb, mass, mass_join, gA.unit, gB.unit, comb_mass (o'::os) _ rest, total.eq_def (o::o'::os)]
    grind

theorem comb_size : ∀ (os : List Opt), os ≠ [] → ∀ n, (∀ o ∈ os, o.2.1.size * o.2.2.size ≤ n) →
    (comb s d os).size ≤ os.length * n
  | [], h, _, _ => absurd rfl h
  | [o], _, n, h => by
    rw [comb, size_join]; have := h o (by simp); simp only [List.length_cons, List.length_nil]; omega
  | o :: o' :: os, _, n, h => by
    have a := h o (by simp)
    have b := comb_size (o'::os) (by simp) n fun x hx => h x (by simp [List.mem_cons.mp hx])
    rw [comb, size, size_join, List.length_cons, Nat.succ_mul]
    omega

theorem comb_blocks {j : Nat} (h : j < s) (F : Rat → Rat) : ∀ os : List Opt, os ≠ [] →
    total ((comb s d os).blocks j) F = total os fun o =>
      total (o.2.1.blocks j) fun x => total (o.2.2.blocks j) fun y => F (o.1*(x*y))
  | [], h => absurd rfl h
  | [o], _ => by rw [comb, blocks_join, total_single]
  | o :: o' :: os, _ => by
    rw [comb, blocks, if_neg (by omega), total_append, blocks_join, comb_blocks h F (o'::os) (by simp),
      total.eq_def (o::o'::os)]
end Comb

end Tr
end Half
