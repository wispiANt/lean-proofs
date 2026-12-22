module

public import EH26.Packet80

@[expose] public section
noncomputable section
namespace EH26.Frame.Free80
open Std Lean.Grind Linear Trajectory Describe60 Original74 Array74 Joint55
open Sweep.Scalar Sweep.Scalar.Field.Uni
open R.Enum (Block basis)
open Truth67 (Expr Menu column)
open Order69 (Label)
open scoped Classical

/-! ### Mixed rows -/

section mixed
variable {J M : Type} [IntModule M] {N : Nat}

/-- The value of a list of rows, each read on one stage at its own positions. -/
def mixed (v : J → List (Fin N) → List M) : List (J × List (Fin N) × Row) → M
  | [] => 0
  | s :: t => dot s.2.2 (v s.1 s.2.1) + mixed v t

theorem mixed_single (v : J → List (Fin N) → List M) (s : J × List (Fin N) × Row) :
    mixed v [s] = dot s.2.2 (v s.1 s.2.1) := by
  simp only [mixed]
  exact AddCommMonoid.add_zero _

/-- The sum of the rows of a mixed row as one row. -/
def gather (q : J × List (Fin N) × Row → Row) : List (J × List (Fin N) × Row) → Row
  | [] => []
  | s :: t => sum (q s) (gather q t)

theorem gather_dot (q : J × List (Fin N) × Row → Row) (V : List M)
    (t : List (J × List (Fin N) × Row)) :
    dot (gather q t) V = mixed (fun _ _ => V) (t.map fun s => (s.1,s.2.1,q s)) := by
  induction t with
  | nil => rfl
  | cons s t ih => simp only [gather,mixed,List.map_cons,dot_sum,ih]

theorem mixed_congr {J' : Type} (v : J → List (Fin N) → List M) (v' : J' → List (Fin N) → List M)
    (f : J' × List (Fin N) × Row → J × List (Fin N) × Row)
    (pos : ∀ s, (f s).2.1 = s.2.1)
    (e : ∀ s, dot (f s).2.2 (v (f s).1 s.2.1) = dot s.2.2 (v' s.1 s.2.1))
    (t : List (J' × List (Fin N) × Row)) : mixed v (t.map f) = mixed v' t := by
  induction t with
  | nil => rfl
  | cons s t ih => simp only [List.map_cons,mixed,ih,pos,e]
end mixed

set_option linter.unusedSectionVars false

variable {G C J : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] [DecidableEq C] {a : Nat}

/-- The actual columns of a stage at a selection. -/
def Side.vals (S : Side G) {N : Nat} (g : Fin N → Index) (is : List (Fin N)) : List G :=
  S.common ++ is.flatMap fun i => S.site (g i)

/-- **Mixed signs.** Every finite list of mixed rows has the same signs on
the menus and on the columns of the stages, at one common selection. -/
def MixedSigns (o : Sweep.Pivot.OrderTable (Label a)) {k d : Nat} (l : Block k d)
    (x : Matrix R k d) (h : R.Enum.Independent x l) (c : Index → C) (S : J → Side G)
    (m : J → Menu C a) : Prop :=
  ∀ (N : Nat) (ρ : Fin N → C) (tests : List (List (J × List (Fin N) × Row))),
    ∃ g : Fin N → Index, (∀ i j, i < j → g i < g j) ∧ (fun i => c (g i)) = ρ ∧
      ∀ t ∈ tests, polarity (mixed (fun j is => formal o l x h (m j) N ρ is) t) =
        polarity (mixed (fun j is => (S j).vals g is) t)

variable {o : Sweep.Pivot.OrderTable (Label a)} {k d : Nat} {l : Block k d}
  {x : Matrix R k d} {h : R.Enum.Independent x l} {c : Index → C}

/-- Mixed signs give the signs of `Family80`. -/
theorem MixedSigns.signs {S : J → Side G} {m : J → Menu C a} (signs : MixedSigns o l x h c S m) :
    Signs o l x h c S m := by
  intro N ρ tests
  obtain ⟨g,inc,col,ok⟩ := signs N ρ (tests.map fun t => [t])
  refine ⟨g,inc,col,fun t ht => ?_⟩
  have := ok _ (List.mem_map_of_mem ht)
  rwa [mixed_single,mixed_single] at this

/-- Mixed signs pass to new stages whose rows are rows of old stages. -/
theorem MixedSigns.pull {J' : Type} {S : J → Side G} {m : J → Menu C a} {S' : J' → Side G}
    {m' : J' → Menu C a} (signs : MixedSigns o l x h c S m) (φ : J' → J)
    (row : ∀ (j : J') (N : Nat) (ρ : Fin N → C) (is : List (Fin N)) (p : Row), ∃ q : Row,
      (∀ g : Fin N → Index, (fun i => c (g i)) = ρ → dot q ((S (φ j)).vals g is) = dot p ((S' j).vals g is)) ∧
      dot q (formal o l x h (m (φ j)) N ρ is) = dot p (formal o l x h (m' j) N ρ is)) :
    MixedSigns o l x h c S' m' := by
  intro N ρ tests
  have one (s : J' × List (Fin N) × Row) := row s.1 N ρ s.2.1 s.2.2
  obtain ⟨q,hq⟩ := Classical.axiomOfChoice one
  let f : J' × List (Fin N) × Row → J × List (Fin N) × Row := fun s => (φ s.1,s.2.1,q s)
  obtain ⟨g,inc,col,ok⟩ := signs N ρ (tests.map fun t => t.map f)
  refine ⟨g,inc,col,fun t ht => ?_⟩
  have := ok _ (List.mem_map_of_mem ht)
  rwa [mixed_congr (fun j is => formal o l x h (m j) N ρ is)
      (fun j is => formal o l x h (m' j) N ρ is) f (fun _ => rfl) (fun s => (hq s).2),
    mixed_congr (fun j is => (S j).vals g is) (fun j is => (S' j).vals g is) f (fun _ => rfl)
      (fun s => (hq s).1 g col)] at this

attribute [local instance] funModule in
/-- **One array for finitely many stages, with mixed rows.** The array of
`Family80.family` keeps the signs of all mixed rows. -/
theorem family_mixed (paint : Index.painted c) (cs : List C) (full : ∀ b, b ∈ cs)
    (div : Divisible G) (js : List J) (nd : js.Nodup) (every : ∀ j, j ∈ js) (S : J → Side G)
    (large : (js.flatMap fun j => (S j).common).length +
      2*(cs.length*(js.map fun j => (S j).n).sum) ≤ a) :
    ∃ (o : Sweep.Pivot.OrderTable (Label a)) (d : Nat) (x : Matrix R 1 (d+1))
      (l : Block 1 (d+1)) (h : R.Enum.Independent x l) (m : J → Menu C a),
      Truth70.Valid o ∧ (∀ j, Fits (m j) (S j).common.length (S j).n) ∧
      MixedSigns o l x h c S m := by
  let n := (js.map fun j => (S j).n).sum
  let all := fun i : Index => js.flatMap fun j => (S j).site i
  have allen (i) : (all i).length = n := by
    simp only [all,List.length_flatMap,(S _).size,n]
  let v : Index → Nat → G := fun i r => (all i)[r]?.getD 0
  have rows (i) : localRow n v i = all i := by
    apply List.ext_getElem
    · simp [localRow,allen]
    intro r h₁ h₂
    simp [localRow,v,h₂]
  obtain ⟨o,d,x,l,h,m,valid,hc,hs,fixed,own,batch,_,_⟩ :=
    original (A:=Unit) paint cs full div (js.flatMap fun j => (S j).common) n v large
  obtain ⟨E,le,eE⟩ := cuts js nd (fun j => (S j).common.length) m.common (by
    rw [hc,List.length_flatMap])
  replace le := fun j => le j (every j)
  have pieces (b : C) := cuts js nd (fun j => (S j).n) (Truth67.slots m (some b)) (hs b)
  obtain ⟨L,hL⟩ := Classical.axiomOfChoice pieces
  let menus : J → Menu C a := fun j => slotted (E j) cs fun b => L b j
  have slot (j b) : Truth67.slots (menus j) (some b) = L b j :=
    slotted_slots _ _ _ _ (full b)
  refine ⟨o,d,x,l,h,menus,valid,fun j => ⟨le j,fun b => ?_,fun e he => ?_,fun b e he => ?_⟩,?_⟩
  · rw [slot]; exact (hL b).1 j (every j)
  · exact fixed e (eE ▸ List.mem_flatMap.mpr ⟨j,every j,he⟩)
  · rw [slot] at he
    exact own b e ((hL b).2 ▸ List.mem_flatMap.mpr ⟨j,every j,he⟩)
  intro N ρ tests
  let X := Fin N → Index
  let xs := List.finRange N
  -- one row on the concatenation at all positions for each part of a mixed row
  have lift (t : J × List (Fin N) × Row) : ∃ q : Row,
      (∀ g : X, dot q ((js.flatMap fun j => (S j).common) ++
          xs.flatMap fun i => localRow n v (g i)) = dot t.2.2 ((S t.1).vals g t.2.1)) ∧
      dot q (formal o l x h m N ρ xs) = dot t.2.2 (formal o l x h (menus t.1) N ρ t.2.1) := by
    have hj := every t.1
    let ev := Truth70.eval o l x h N []
    let at' := fun i : Fin N => Truth70.eval o l x h N [i.val]
    let K := fun j => still (X:=X) (S j).common
    let W := fun (i : Fin N) j => spread (S j).n fun g : X => (S j).site (g i)
    let K' := fun j => (E j).map ev
    let W' := fun (i : Fin N) j => (L (ρ i) j).map (at' i)
    have lenK (j) : (K j).length = (K' j).length := by simp [K,K',still,le]
    have lenW (i) (j) : (W i j).length = (W' i j).length := by
      simp only [W,W',spread_length,List.length_map,(hL _).1 j (every j)]
    have lenA (i) : (js.flatMap (W i)).length = (js.flatMap (W' i)).length :=
      Array74.flat_length js (lenW i)
    let big : List (X → G) := js.flatMap K ++ xs.flatMap fun i => js.flatMap (W i)
    let small : List (X → G) := K t.1 ++ t.2.1.flatMap fun i => W i t.1
    let Big := js.flatMap K' ++ xs.flatMap fun i => js.flatMap (W' i)
    let Small := K' t.1 ++ t.2.1.flatMap fun i => W' i t.1
    have P : Project big Big small Small := by
      refine ((Project.head (Array74.flat_length js lenK)).trans (project_pick js lenK t.1 hj)).append
        (((Project.tail (Array74.flat_length js lenK) (Array74.flat_length xs lenA)).trans
          (project_sel t.2.1 xs lenA fun i => by simp [xs,List.finRange])).trans
          (project_flat t.2.1 lenA fun i => project_pick js (lenW i) t.1 hj))
    obtain ⟨q,one,two⟩ := uniform_row P t.2.2
    refine ⟨q,fun g => ?_,?_⟩
    · have := one g
      simp only [big,small,K,W,List.map_append,List.map_flatMap,still_apply,
        fun i j => spread_apply (f:=fun g : X => (S j).site (g i)) g ((S j).size _)] at this
      simpa only [rows,all,Side.vals] using this
    · have e : formal o l x h m N ρ xs = Big := by
        simp only [formal,Big,K',W',ev,at',← eE,← (hL _).2,List.map_flatMap]
      have e' : formal o l x h (menus t.1) N ρ t.2.1 = Small := by
        simp only [formal,Small,K',W',ev,at',slot]
        rfl
      rw [e,e']; exact two
  obtain ⟨q,hq⟩ := Classical.axiomOfChoice lift
  obtain ⟨g,inc,col,ok⟩ := batch N ρ (tests.map fun t => (xs,gather q t))
  refine ⟨g,inc,col,fun t ht => ?_⟩
  have := ok _ (List.mem_map_of_mem ht)
  rw [gather_dot,gather_dot] at this
  rwa [mixed_congr (fun _ _ => formal o l x h m N ρ xs)
      (fun j is => formal o l x h (menus j) N ρ is) (fun s => (s.1,s.2.1,q s)) (fun _ => rfl)
      (fun s => (hq s).2),
    mixed_congr (fun _ _ => (js.flatMap fun j => (S j).common) ++ xs.flatMap fun i => localRow n v (g i))
      (fun j is => (S j).vals g is) (fun s => (s.1,s.2.1,q s)) (fun _ => rfl)
      (fun s => (hq s).1 g)] at this

/-- **Own and free columns of finitely many stages, with mixed rows.** The
array of `Pair80.pairs` keeps the signs of all mixed rows. -/
theorem pairs_mixed (paint : Index.painted c) (cs : List C) (full : ∀ b, b ∈ cs)
    (div : Divisible G) (js : List J) (nd : js.Nodup) (every : ∀ j, j ∈ js) (S : J → Both G C)
    (agree : ∀ j, (S j).Agree c)
    (large : (js.flatMap fun j => (S j).common).length +
      2*(cs.length*(js.map fun j => (S j).n+(S j).n).sum) ≤ a) :
    ∃ (o : Sweep.Pivot.OrderTable (Label a)) (d : Nat) (x : Matrix R 1 (d+1))
      (l : Block 1 (d+1)) (h : R.Enum.Independent x l) (m u : J → Menu C a),
      Truth70.Valid o ∧ (∀ j, Twin o l x h c (S j) (m j) (u j)) ∧
      MixedSigns o l x h c (sides S) (menus m u) := by
  obtain ⟨o,d,x,l,h,M,valid,fits,mixedSigns⟩ :=
    family_mixed paint cs full div js nd every (fun j => (S j).side) large
  have signs := mixedSigns.signs
  let β : J → C → Prop := fun j b => (S j).κ b = b
  let m := fun j => half (M j) cs (S j).n fun _ => True
  let u := fun j => half (M j) cs (S j).n (β j)
  have slot (j) (γ : C → Prop) (b) : Truth67.slots (half (M j) cs (S j).n γ) (some b) =
      if γ b then (Truth67.slots (M j) (some b)).take (S j).n
        else (Truth67.slots (M j) (some b)).drop (S j).n := slotted_slots _ _ _ _ (full b)
  have fit (j) (γ : C → Prop) : Fits (half (M j) cs (S j).n γ) (S j).common.length (S j).n := by
    refine ⟨(fits j).common,fun b => ?_,(fits j).fixed,fun b e he => ?_⟩
    · have := (fits j).sites b
      change _ = (S j).n + (S j).n at this
      rw [slot]
      split
      · rw [List.length_take]; omega
      · rw [List.length_drop]; omega
    · rw [slot] at he
      split at he
      · exact (fits j).own b e (List.mem_of_mem_take he)
      · exact (fits j).own b e (List.mem_of_mem_drop he)
  have ownRow (j N) (ρ : Fin N → C) (is : List (Fin N)) (p : Row) : ∃ q : Row,
      (∀ g : Fin N → Index, dot q ((S j).side.common ++ is.flatMap fun i => (S j).side.site (g i)) =
        dot p ((S j).common ++ is.flatMap fun i => (S j).own (g i))) ∧
      dot q (formal o l x h (M j) N ρ is) = dot p (formal o l x h (m j) N ρ is) := by
    obtain ⟨q,one,two⟩ := half_row o l x h (S j) (M j) cs full (fits j) (fun _ => True) N ρ is p
    exact ⟨q,by simpa only [if_true] using one,two⟩
  have freeRow (j N) (ρ : Fin N → C) (is : List (Fin N)) (p : Row) : ∃ q : Row,
      (∀ g : Fin N → Index, (fun i => c (g i)) = ρ →
        dot q ((S j).side.common ++ is.flatMap fun i => (S j).side.site (g i)) =
        dot p ((S j).common ++ is.flatMap fun i => (S j).free (g i))) ∧
      dot q (formal o l x h (M j) N ρ is) = dot p (formal o l x h (u j) N ρ is) := by
    obtain ⟨q,one,two⟩ := half_row o l x h (S j) (M j) cs full (fits j) (β j) N ρ is p
    refine ⟨q,fun g e => (one g).trans (congrArg (fun ys => dot p ((S j).common ++ ys)) ?_),two⟩
    unfold List.flatMap
    refine congrArg List.flatten (List.map_congr_left fun i _ => ?_)
    split
    · rename_i t
      exact (agree j (g i) (by rw [congrFun e i]; exact t)).symm
    · rfl
  refine ⟨o,d,x,l,h,m,u,valid,fun j => ⟨fit j _,fit j _,rfl,fun b hb => ?_,?_⟩,?_⟩
  · change β j b at hb
    simp only [m,u,slot,if_pos hb,if_true]
  · intro N ρ is p q same
    obtain ⟨p',po,pf⟩ := ownRow j N ρ is p
    obtain ⟨q',qo,qf⟩ := freeRow j N ρ is q
    obtain ⟨g,inc,col,ok⟩ := signs N ρ [(j,is,sum p' (times (-1) q'))]
    have := ok _ (.head _)
    simp only [dot_sum,dot_neg] at this
    change polarity _ = polarity (dot p' ((S j).side.common ++ _) + -dot q' ((S j).side.common ++ _)) at this
    rw [po g,qo g col,same g inc col,AddCommGroup.add_neg_cancel,pf,qf] at this
    have z : dot p (formal o l x h (m j) N ρ is) + -dot q (formal o l x h (u j) N ρ is) = 0 := by
      unfold polarity at this
      split at this
      · assumption
      · simp at this
    grind
  · refine mixedSigns.pull Prod.fst fun ⟨j,b⟩ N ρ is p => ?_
    cases b with
    | true =>
      obtain ⟨q,one,two⟩ := ownRow j N ρ is p
      exact ⟨q,fun g _ => one g,two⟩
    | false => exact freeRow j N ρ is p


section passes
open Cert50 Natural Truth67 Records74 EH25.SweepOnline
variable {F : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]

/-- **One array for all passes on a line, with mixed rows.** The array of
`Supply80.packet` keeps the signs of all mixed rows of own and free columns. -/
theorem packet_mixed {iv : P.IVT F} {c : Index → C} (paint : Index.painted c) (cs : List C)
    (full : ∀ b, b ∈ cs) (js : List J) (nd : js.Nodup) (every : ∀ j, j ∈ js)
    (S : J → Supply iv c)
    (large : (js.flatMap fun j => (S j).new.common).length +
      2*(cs.length*(js.map fun j => (S j).width+(S j).width).sum) ≤ a) :
    ∃ (V : J → Index → List (Group F))
      (rep : ∀ j, Reproduces iv (S j).κ c (S j).tape (S j).tests (S j).new (S j).recipe (S j).width (V j))
      (o : EH26.Sweep.Pivot.OrderTable (Label a)) (d : Nat) (x : Matrix R 1 (d+1))
      (l : Block 1 (d+1)) (h : R.Enum.Independent x l) (m u : J → Menu C a),
      Truth70.Valid o ∧
      (∀ j, Twin o l x h c ((S j).both (V j) (rep j)) (m j) (u j)) ∧
      (∀ j, Generates o l x h (S j).κ (m j) (u j) (S j).graph) ∧
      MixedSigns o l x h c (sides fun j => (S j).both (V j) (rep j)) (menus m u) := by
  obtain ⟨V,rep⟩ := Classical.axiomOfChoice fun j => (S j).free paint
  obtain ⟨o,d,x,l,h,m,u,valid,twin,signs⟩ := pairs_mixed paint cs full (Natural.divisible iv) js nd
    every (fun j => (S j).both (V j) (rep j)) (fun j i e => (rep j).canonical i e) large
  exact ⟨V,rep,o,d,x,l,h,m,u,valid,twin,fun j => generates paint (S j) (rep j) (twin j),signs⟩
end passes

section filled
open Trajectory Cert50 Truth67 Run70 Cert64 Test69 Wire72 Records74
open EH26.Sweep.Scalar.Field (Sign)
open Records75 (Embeds)
variable {F : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [Lean.Grind.OrderedRing F] {iv : P.IVT F}

/-- The own columns of the passes as sides. -/
def ownSides {c : Index → C} (S : J → Supply iv c) : J → Side (Natural.Group F) :=
  fun j => ⟨(S j).new.common,(S j).new.site,(S j).width,(S j).size⟩

/-- **Free columns for every packet, with mixed rows.** The construction
retains the signs of all mixed rows of the own columns of the passes. -/
theorem every_stage_mixed {c : Index → C} (paint : Index.painted c) (cs : List C)
    (full : ∀ b, b ∈ cs)
    (js : List J) (nd : js.Nodup) (every : ∀ j, j ∈ js) (S : J → Supply iv c)
    (large : (js.flatMap fun j => (S j).new.common).length +
      2*(cs.length*(js.map fun j => (S j).width+(S j).width).sum) ≤ a) :
    ∃ (o : EH26.Sweep.Pivot.OrderTable (Order69.Label a)) (d : Nat) (x : Matrix R 1 (d+1))
      (l : Block 1 (d+1)) (h : R.Enum.Independent x l) (σ : J → Src C a),
      Truth70.Valid o ∧
      (∀ j, (σ j).graph = (S j).graph ∧ Fits (σ j).menu (S j).new.common.length (S j).width) ∧
      MixedSigns o l x h c (ownSides S) (fun j => (σ j).menu) ∧
      ∀ (b : Base) (L : Block b.rows b.cols) (O : EH26.Sweep.Pivot.OrderTable (Order69.Label a))
        (Y : Type) [DecidableEq Y] (s : Schedule Y) (e : Embeds C Y) (vs : List (Stage a))
        (ss : Srcs C a) (T : Tests), StaticAll b s vs T → Loads s e vs ss T →
        EachRead (fun κ τ => τ = startSrc C a ∨ ∃ j, (S j).κ = κ ∧ τ = σ j) s e vs ss →
        ∃ V us out, fillAll O b L s V vs T = some (us,out) ∧
          Run72.build O b L s us T = some out ∧ Ready out.top T ∧ KeptAll vs us ∧
          AllCarry o l x h s e us ss T := by
  obtain ⟨V,rep,o,d,x,l,h,m,u,valid,twin,gen,signs⟩ := packet_mixed paint cs full js nd every S large
  refine ⟨o,d,x,l,h,fun j => (S j).src (m j) (twin j).own.fixed (twin j).own.own,valid,
    fun j => ⟨rfl,(twin j).own⟩,?_,?_⟩
  · exact signs.pull (fun j => (j,true)) fun j N ρ is p => ⟨p,fun _ _ => rfl,rfl⟩
  · intro b L O Y _ s e vs ss T static loads reads
    refine build_true o l x h b L O s e vs ss T static loads (reads.mono ?_ s e vs ss)
    rintro κ τ (rfl | ⟨j,rfl,rfl⟩)
    · exact ⟨_,solved_start o l x h κ⟩
    · exact ⟨u j,(twin j).free.fixed,(twin j).free.own,(twin j).common,(twin j).canonical,gen j⟩
end filled

end EH26.Frame.Free80
