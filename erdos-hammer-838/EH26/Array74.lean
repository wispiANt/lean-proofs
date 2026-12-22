module

public import EH26.Original74
public import EH26.Seed71Next

/-! The colored array in the reader's format. A homogenized array
gives one validated order table, one independent block and one expression
menu with the same integer row signs on every color word. The original
finite requirements and the exact edges transfer to every word. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Array74
open Std Lean.Grind Linear Group54 Basis66 Describe60 Trajectory Joint55 Original74
open Sweep.Scalar Sweep.Scalar.Field.Uni
open R.Enum (Block basis)
open Truth67 (Expr Menu column)
open Order69 (Label)
open Order70 (keys)
open scoped Classical
set_option linter.unusedSectionVars false

section project
variable {G M I : Type} [IntModule G] [IntModule M] {F F' : I → List G} {T T' : I → List M}

theorem flat_length (is : List I) (len : ∀ i, (F i).length = (T i).length) :
    (is.flatMap F).length = (is.flatMap T).length := by
  simp only [List.length_flatMap,len]

theorem project_flat (is : List I) (len : ∀ i, (F i).length = (T i).length)
    (h : ∀ i, Project (F i) (T i) (F' i) (T' i)) :
    Project (is.flatMap F) (is.flatMap T) (is.flatMap F') (is.flatMap T') := by
  induction is with
  | nil => exact ⟨rfl,fun p => ⟨p,rfl,rfl⟩⟩
  | cons i is ih =>
    simp only [List.flatMap_cons]
    exact ((Project.head (len i)).trans (h i)).append
      ((Project.tail (len i) (flat_length is len)).trans ih)

theorem project_pick (xs : List I) (len : ∀ i, (F i).length = (T i).length) (j : I)
    (hj : j ∈ xs) : Project (xs.flatMap F) (xs.flatMap T) (F j) (T j) := by
  induction xs with
  | nil => simp at hj
  | cons i xs ih =>
    simp only [List.flatMap_cons]
    rcases List.mem_cons.mp hj with rfl | h
    · exact Project.head (len _)
    exact (Project.tail (len i) (flat_length xs len)).trans (ih h)

theorem project_sel (is xs : List I) (len : ∀ i, (F i).length = (T i).length)
    (sub : ∀ i, i ∈ xs) :
    Project (xs.flatMap F) (xs.flatMap T) (is.flatMap F) (is.flatMap T) := by
  induction is with
  | nil => exact ⟨rfl,fun p => ⟨[],(empty p).symm,(empty p).symm⟩⟩
  | cons i is ih =>
    simp only [List.flatMap_cons]
    exact (project_pick xs len i (sub i)).append ih
end project

theorem line {N : Nat} {g : Fin N → Index} (inc : ∀ i j, i < j → g i < g j) :
    Increasing ((List.finRange N).map g) := by
  apply List.pairwise_map.mpr
  refine List.pairwise_iff_getElem.mpr fun i j hi hj lt => ?_
  rw [List.getElem_finRange,List.getElem_finRange]
  exact inc _ _ lt

/-- Any two increasing placements agree on every list of positions. -/
theorem placements {G : Type} [IntModule G] [LT G] {K : List G} {W : Index → List G}
    (uni : Uniform K W) (width : ∀ i j, (W i).length = (W j).length) {N : Nat}
    (g g' : Fin N → Index) (inc : ∀ i j, i < j → g i < g j)
    (inc' : ∀ i j, i < j → g' i < g' j) (is : List (Fin N)) :
    cone (K ++ is.flatMap (fun i => W (g i))) = cone (K ++ is.flatMap (fun i => W (g' i))) := by
  have e := uni _ _ (line inc) (line inc') (by simp)
  rw [List.flatMap_map,List.flatMap_map] at e
  have len : ∀ i, (W (g i)).length = (W (g' i)).length := fun i => width _ _
  exact ((Project.head rfl).append ((Project.tail rfl (flat_length _ len)).trans
    (project_sel is _ len Word53.listed))).same e

variable {a : Nat} {C : Type} [DecidableEq C]

/-- The block list cut into the consecutive slots of the colors. -/
def slices (n : Nat) : List C → List (Expr a) → List (C × List (Expr a))
  | [], _ => []
  | b::cs, L => (b,L.take n) :: slices n cs (L.drop n)

def menu (E L : List (Expr a)) (n : Nat) (cs : List C) : Menu C a := ⟨E,slices n cs L,[]⟩

theorem slot_of (E L : List (Expr a)) (n : Nat) (cs : List C) (len : L.length = cs.length*n)
    (b : C) (hb : b ∈ cs) {G M : Type} [IntModule G] [IntModule M] (f : C → List G)
    (size : ∀ b, (f b).length = n) (φ : Expr a → M) :
    (Truth67.slots (menu E L n cs) (some b)).length = n ∧
    (∀ e ∈ Truth67.slots (menu E L n cs) (some b), e ∈ L) ∧
    Project (cs.flatMap f) (L.map φ) (f b) ((Truth67.slots (menu E L n cs) (some b)).map φ) := by
  induction cs generalizing L with
  | nil => simp at hb
  | cons d cs ih =>
    rw [List.length_cons,Nat.succ_mul] at len
    have cut : L.map φ = (L.take n).map φ ++ (L.drop n).map φ := by
      rw [← List.map_append,List.take_append_drop]
    have lt : ((L.take n).map φ).length = n := by simp; omega
    have ld : (L.drop n).length = cs.length*n := by simp; omega
    by_cases e : d = b
    · subst d
      have s : Truth67.slots (menu E L n (b::cs)) (some b) = L.take n := by
        simp [Truth67.slots,menu,slices]
      rw [s,cut,List.flatMap_cons]
      exact ⟨by simpa using lt,fun _ h => List.mem_of_mem_take h,
        Project.head ((size b).trans lt.symm)⟩
    have s : Truth67.slots (menu E L n (d::cs)) (some b) = Truth67.slots (menu E (L.drop n) n cs) (some b) := by
      simp [Truth67.slots,menu,slices,e]
    obtain ⟨i,j,k⟩ := ih (L.drop n) ld ((List.mem_cons.mp hb).resolve_left (Ne.symm e))
    rw [s,cut,List.flatMap_cons]
    refine ⟨i,fun e h => List.mem_of_mem_drop (j e h),(Project.tail ((size d).trans lt.symm) ?_).trans k⟩
    rw [List.length_map,ld]
    exact width cs f n size

variable (o : Sweep.Pivot.OrderTable (Label a)) {k d : Nat} (l : Block k d)
  (x : Matrix R k d) (h : R.Enum.Independent x l) (m : Menu C a)

/-- The entries read at a list of positions of a color word. These are
the common tuple and the points used by the seed test. -/
def formal (N : Nat) (ρ : Fin N → C) (is : List (Fin N)) : List (Formal Nat R) :=
  m.common.map (Truth70.eval o l x h N []) ++
    is.flatMap fun i => (Truth67.slots m (some (ρ i))).map (Truth70.eval o l x h N [i.val])

/-! ### Representation of a homogenized array -/
section represent
variable {G : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G]

/-- Equal linear types at every word, placement and list of positions. -/
structure Represents (c : Index → C) (K : List G) (u : Index → C → List G) (n : Nat) : Prop where
  valid : Truth70.Valid o
  common : m.common.length = K.length
  sites : ∀ b, (Truth67.slots m (some b)).length = n
  fixed : ∀ e ∈ m.common, Original74.Fixed e
  own : ∀ b, ∀ e ∈ Truth67.slots m (some b), Original74.Local e
  same : ∀ (N : Nat) (g : Fin N → Index), (∀ i j, i < j → g i < g j) → ∀ is : List (Fin N),
    cone (K ++ is.flatMap fun i => select c u (g i)) =
      cone (formal o l x h m N (fun i => c (g i)) is)

theorem represent (c : Index → C) (cs : List C) (full : ∀ b, b ∈ cs) (K : List G) (n : Nat)
    (u : Index → C → List G) (size : ∀ i b, (u i b).length = n)
    (uni : Uniform K (block cs u)) (hom : Group54.Homogeneous K (block cs u))
    (div : Divisible G) (dense : Dense Index) {l₀ r₀ : Index} (lr : l₀ < r₀)
    (large : K.length + 2*(cs.length*n) ≤ a) :
    ∃ (o : Sweep.Pivot.OrderTable (Label a)) (d : Nat) (x : Matrix R 1 (d+1))
      (l : Block 1 (d+1)) (h : R.Enum.Independent x l) (m : Menu C a),
      Represents o l x h m c K u n := by
  have wide (i) : (block cs u i).length = cs.length*n := width cs _ _ (size i)
  obtain ⟨ps,qs,hq,hp,H,hl,hr,⟨t⟩,P,Q,D,F⟩ := Basis66.simultaneous hom dense lr
  subst l₀
  subst r₀
  rw [wide] at hq
  simp only [List.length_append,wide] at hp
  obtain ⟨d,x,l,h,E,L,le,ll,fE,fL,ok⟩ := describes (a:=a) hom H F D div t (by omega) (by omega)
  rw [wide] at ll
  refine ⟨_,d,x,l,h,menu E L n cs,Pad74.pad_valid _ _ (t.checks _ 3),le,?_,fE,?_,?_⟩
  · exact fun b => (slot_of E L n cs ll b (full b) (u H.l) (size _) (fun _ => (0:G))).1
  · exact fun b e he => fL e ((slot_of E L n cs ll b (full b) (u H.l) (size _)
      (fun _ => (0:G))).2.1 e he)
  intro N g inc is
  obtain ⟨e,inside,mono⟩ := Symbols.embed H (N+1)
  have ord (i j : Nat) (hi : i ≤ N) (hj : j ≤ N) : i < j ↔ e i < e j := by
    refine ⟨fun ij => mono i j ij (by omega),fun lt => ?_⟩
    rcases Nat.lt_trichotomy i j with q | q | q
    · exact q
    · subst j; exact False.elim (Preorder.lt_irrefl _ lt)
    exact False.elim (Preorder.not_gt_of_lt lt (mono _ _ q (by omega)))
  have step := placements uni (fun i j => (wide i).trans (wide j).symm) g
    (fun i => e (i.val+1)) inc (fun i j ij => mono _ _ (Nat.succ_lt_succ ij) (by omega)) is
  have desc := ok N e (fun i hi => inside i (by omega)) ord (is.map Fin.val)
    (fun i hi => by obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi; exact j.isLt)
  rw [List.flatMap_map,List.flatMap_map] at desc
  refine Project.same ?_ (step.trans desc)
  have lens (i : Fin N) : (block cs u (g i)).length =
      (L.map (Truth70.eval (Pad74.pad t.order) l x h N [i.val])).length := by
    rw [wide,List.length_map,ll]
  refine (Project.head (by rw [List.length_map,le])).append
    ((Project.tail (by rw [List.length_map,le]) (flat_length is lens)).trans
      (project_flat is lens fun i => ?_))
  exact (slot_of E L n cs ll _ (full _) (u (g i)) (size _) _).2.2

end represent

/-! ### From arbitrary original data -/
section original
variable {G A : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G]

theorem read_same {G M : Type} [IntModule G] [LT G] [IntModule M] [LT M] {X : List G}
    {Y : List M} (e : cone X = cone Y) (r : Report A) : r.read X = r.read Y := by
  unfold Report.read
  simp only [e]
  refine Prod.ext rfl (funext fun q => ?_)
  change (dot q _ < 0) = (dot q _ < 0)
  rw [combination,combination]
  exact congrFun e _

/-- The whole word, with all its positions in order. -/
def word (bs : List C) := formal o l x h m bs.length bs.get (List.finRange bs.length)

/-- Every word is realized by an increasing placement. -/
theorem spelled {c : Index → C} (paint : Index.painted c) {N : Nat} (ρ : Fin N → C) :
    ∃ g : Fin N → Index, (∀ i j, i < j → g i < g j) ∧ (fun i => c (g i)) = ρ := by
  obtain ⟨p,q,_,lt,_⟩ := paint.2 ⟨[]⟩ (c ⟨[]⟩)
  obtain ⟨xs,⟨inc,_⟩,e⟩ := Gap45.spell paint ⟨⟨[]⟩,q,lt⟩ ((List.finRange N).map ρ)
  have len : xs.length = N := by simpa using congrArg List.length e
  refine ⟨fun i => xs[i.val]'(by omega),fun i j ij =>
    List.pairwise_iff_getElem.mp inc _ _ _ _ ij,funext fun i => ?_⟩
  have := congrArg (fun ys => ys[i.val]?) e
  simpa [len,i.isLt] using this

/-- **Original-coordinate columns.** Start from any finite common tuple
and n local entries per position on a densely colored order. One table,
one independent block and one rational menu satisfy all of the following.
Every finite batch of integer rows on a word has the signs it has at an
actual increasing selection of the original data with the same colors.
All word sentences and paired reports of the original data hold on every
word. Rows which vanish on all original selections vanish exactly. -/
theorem original {c : Index → C} (paint : Index.painted c) (cs : List C)
    (full : ∀ b, b ∈ cs) (div : Divisible G) (K : List G) (n : Nat) (v : Index → Nat → G)
    (large : K.length + 2*(cs.length*n) ≤ a) :
    ∃ (o : Sweep.Pivot.OrderTable (Label a)) (d : Nat) (x : Matrix R 1 (d+1))
      (l : Block 1 (d+1)) (h : R.Enum.Independent x l) (m : Menu C a),
      Truth70.Valid o ∧ m.common.length = K.length ∧
      (∀ b, (Truth67.slots m (some b)).length = n) ∧
      (∀ e ∈ m.common, Original74.Fixed e) ∧ (∀ b, ∀ e ∈ Truth67.slots m (some b), Original74.Local e) ∧
      (∀ (N : Nat) (ρ : Fin N → C) (tests : List (List (Fin N) × Row)),
        ∃ g : Fin N → Index, (∀ i j, i < j → g i < g j) ∧ (fun i => c (g i)) = ρ ∧
          ∀ t ∈ tests, polarity (dot t.2 (formal o l x h m N ρ t.1)) =
            polarity (dot t.2 (K ++ t.1.flatMap fun i => localRow n v (g i)))) ∧
      (∀ Rq : Requirements C A, Rq.Holds c K (localRow n v) →
        (∀ bs rows accept, Rq.words bs rows accept →
          accept (rows.map (cone (word o l x h m bs)))) ∧
        (∀ bs bs' p q, Rq.pairs bs bs' p q →
          p.read (word o l x h m bs) = q.read (word o l x h m bs'))) ∧
      (∀ row : List C → Row, (∀ xs : List Index, Increasing xs →
          dot (row (xs.map c)) (K ++ xs.flatMap (localRow n v)) = 0) →
        ∀ bs, dot (row bs) (word o l x h m bs) = 0) := by
  obtain ⟨U,u,size,uni,hom,_,back⟩ := homogenize paint cs full K n v
  have dense : Dense Index := by
    intro i j ij
    obtain ⟨z,a,b,_⟩ := paint.1 i j ij (c i)
    exact ⟨z,a,b⟩
  obtain ⟨_,_,_,lr,_⟩ := paint.2 ⟨[]⟩ (c ⟨[]⟩)
  have dl : (diag U K).length = K.length := by simp [diag]
  obtain ⟨o,d,x,l,h,m,rep⟩ := represent c cs full (diag U K) n u size uni hom
    (divisible U div) dense lr (by rwa [dl])
  have batch (N : Nat) (ρ : Fin N → C) (tests : List (List (Fin N) × Row)) :
      ∃ g : Fin N → Index, (∀ i j, i < j → g i < g j) ∧ (fun i => c (g i)) = ρ ∧
        ∀ t ∈ tests, polarity (dot t.2 (formal o l x h m N ρ t.1)) =
          polarity (dot t.2 (K ++ t.1.flatMap fun i => localRow n v (g i))) := by
    obtain ⟨g,inc,rfl⟩ := spelled paint ρ
    obtain ⟨f,fi,fc,ok⟩ := back _ (line inc) (tests.flatMap fun t =>
      [(t.1.map g,t.2),(t.1.map g,times (-1) t.2)])
    rw [List.map_map] at fi fc
    refine ⟨f ∘ g,?_,?_,?_⟩
    · intro i j ij
      have := List.pairwise_iff_getElem.mp (List.pairwise_map.mp fi) i.val j.val
        (by simp) (by simp) ij
      simpa using this
    · funext i
      have := congrArg (fun ys => ys[i.val]?) fc
      simpa [i.isLt] using this
    intro t ht
    have one := ok _ (List.mem_flatMap.mpr ⟨t,ht,.head _⟩)
    have two := ok _ (List.mem_flatMap.mpr ⟨t,ht,.tail _ (.head _)⟩)
    simp only [List.map_map,List.flatMap_map] at one two
    rw [rep.same N g inc t.1] at one two
    unfold cone at one two
    rw [dot_neg,dot_neg] at two
    simp only [Function.comp_apply] at one two ⊢
    unfold polarity
    split <;> split <;> grind
  have words (xs : List Index) (hx : Increasing xs) :
      cone (diag U K ++ xs.flatMap (select c u)) = cone (word o l x h m (xs.map c)) := by
    let bs := xs.map c
    have len : bs.length = xs.length := List.length_map c
    let g : Fin bs.length → Index := fun i => xs[i.val]'(len ▸ i.isLt)
    have s := rep.same bs.length g (fun i j ij =>
      List.pairwise_iff_getElem.mp hx i.val j.val _ _ ij) (List.finRange bs.length)
    have a : (List.finRange bs.length).map g = xs := by
      apply List.ext_getElem <;> simp [g,bs]
    have b : (fun i => c (g i)) = bs.get := by
      funext i
      simp [g,bs]
    rw [b,← List.flatMap_map g (select c u),a] at s
    exact s
  refine ⟨o,d,x,l,h,m,rep.valid,rep.common.trans dl,rep.sites,rep.fixed,rep.own,batch,?_,?_⟩
  · intro Rq old
    obtain ⟨one,two⟩ := back.preserves old
    have real (bs : List C) : ∃ xs, Increasing xs ∧ xs.map c = bs := by
      obtain ⟨p,q,_,lt,_⟩ := paint.2 ⟨[]⟩ (c ⟨[]⟩)
      obtain ⟨xs,⟨inc,_⟩,e⟩ := Gap45.spell paint ⟨⟨[]⟩,q,lt⟩ bs
      exact ⟨xs,inc,e⟩
    constructor
    · intro bs rows accept req
      obtain ⟨xs,inc,rfl⟩ := real bs
      rw [← words xs inc]
      exact one xs inc rows accept req
    · intro bs bs' p q req
      obtain ⟨xs,inc,rfl⟩ := real bs
      obtain ⟨ys,inc',rfl⟩ := real bs'
      rw [← read_same (words xs inc) p,← read_same (words ys inc') q]
      exact two xs ys inc inc' p q req
  intro row zero bs
  obtain ⟨g,inc,col,ok⟩ := batch bs.length bs.get [(List.finRange bs.length,row bs)]
  have t := ok _ (.head _)
  have eq : ((List.finRange bs.length).map g).map c = bs := by
    rw [List.map_map]
    change (List.finRange bs.length).map (fun i => c (g i)) = bs
    rw [col]
    apply List.ext_getElem <;> simp
  have z := zero _ (line inc)
  rw [eq,List.flatMap_map] at z
  rw [z] at t
  change polarity (dot (row bs) (word o l x h m bs)) = _ at t
  unfold polarity at t
  split at t <;> simp_all

end original
end EH26.Frame.Array74
