module

public import EH26.Pivot67Mask
public import EH26.Pivot69Block

@[expose] public section
namespace EH26.Frame.Pivot69
open Sweep Sweep.Flags Erdos838.Group Symbols61 Pass62
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open EH25.SweepOnline (orient_map)
set_option maxHeartbeats 2500000
variable {k d a n c : Nat} {B : Type} [DecidableEq B]
    (l : Block k d) (u : Truth67.Menu B a) (T : Cert50.Tests) (back : Bool)
    (decode : Fin c → B) (rows : Slots68.Rows c a) (legal : Fin c → Fin c → Bool)

theorem contains (x y : Fin c) (q : Req c) (mem : q ∈ requests T c) :
    request back u T decode rows x y q ⊆ pool back u T decode rows :=
  fun _ he => List.mem_flatMap.mpr ⟨x,Word53.listed _,List.mem_flatMap.mpr
    ⟨y,Word53.listed _,List.mem_flatMap.mpr ⟨q,mem,he⟩⟩⟩

theorem obs_mem (ps : Pattern c) (small : ps.length ≤ cap T) : Req.obs ps ∈ requests T c := by
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨ps.length,List.mem_range.mpr (Nat.lt_succ_of_le small),
    List.mem_map.mpr ⟨ps,Lead52.listed ps (alphabet c) ?_,rfl⟩⟩
  rintro ⟨x,o⟩
  exact List.mem_flatMap.mpr ⟨x,Word53.listed _,List.mem_map.mpr ⟨o,by cases o <;> simp,rfl⟩⟩

theorem linked (w : Word c) (xs : List Nat) (sub : xs ∈ Cert50.parts (List.range w.n)) :
    Linked back w.p (Pivot57.Menu.atRank xs) (argsFor back xs.length)
      (Marks68.roles back w.n xs) xs.length := by
  let val (i : Nat) : Fin w.n := if h : i < w.n then ⟨pos back w.n i,Chain68.pos_lt _ h⟩ else ⟨w.p,w.hp⟩
  have eq : Marks68.roles back w.n xs = EH25.SweepOnline.orient back (xs.map val) := by
    rw [Marks68.roles,← EH25.SweepOnline.orient_map]
    have sub' : ∀ i ∈ EH25.SweepOnline.orient back xs, i < w.n := by
      intro i hi
      apply List.mem_range.mp
      apply (Cert50.parts_mem.mp sub).subset
      cases back <;> simpa [EH25.SweepOnline.orient] using hi
    generalize EH25.SweepOnline.orient back xs = ys at *
    induction ys with
    | nil => rfl
    | cons i ys ih =>
      have hi := sub' i (.head _)
      simp only [List.filterMap_cons,Chain68.pos_lt back hi,dif_pos,List.map_cons,
        ih (fun j hj => sub' j (.tail _ hj))]
      simp [val,hi]
  rw [eq]
  have atI (j : Nat) (hj : j < xs.length) :
      (Pivot57.Menu.atRank xs j < w.n) ∧ (val xs[j]).val = pos back w.n (Pivot57.Menu.atRank xs j) := by
    have hi := List.mem_range.mp ((Cert50.parts_mem.mp sub).subset (List.getElem_mem hj))
    rw [Pivot57.Menu.at_get _ _ hj]
    exact ⟨hi,by simp [val,hi]⟩
  refine ⟨w.hp,by cases back <;> simp [argsFor,EH25.SweepOnline.orient],?_⟩
  intro j hj
  cases back
  · have h : j < xs.length := by simpa [argsFor,EH25.SweepOnline.orient] using hj
    simp [argsFor,EH25.SweepOnline.orient,h,(atI j h).1,(atI j h).2]
  have h : j < xs.length := by simpa [argsFor,EH25.SweepOnline.orient] using hj
  have hi : xs.length - 1 - j < xs.length := by omega
  simp [argsFor,EH25.SweepOnline.orient,h,List.getElem_reverse,hi,(atI _ hi).1,(atI _ hi).2]

theorem large (cs : List B) (h : cap T < cs.length) :
    Cert50.nonzero (Marks68.observations u T cs) = [] := by
  have nil : T.filter (fun t => t.1 == cs.length) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro t ht eq
    have le : t.1 ≤ (T.map Prod.fst).foldr max 0 := by
      have mem : t.1 ∈ T.map Prod.fst := List.mem_map_of_mem ht
      clear h ht
      generalize T.map Prod.fst = ns at *
      induction ns with
      | nil => contradiction
      | cons i ns ih =>
        rcases List.mem_cons.mp mem with e|m
        · rw [e]; exact Nat.le_max_left _ _
        exact Nat.le_trans (ih m) (Nat.le_max_right _ _)
    have := eq_of_beq eq
    unfold cap at h
    omega
  simp [Marks68.observations,Lead52.termsAt,nil,Cert50.nonzero]

local notation "P" => pool back u T decode rows
local notation "G" => request back u T decode rows
local notation "M" => build l P back T G
local notation "Rr" => row l back T P G
local notation "incl" => contains u T back decode rows
theorem obs_eq (w : Word c) (xs : List Nat) (s : Bool) :
    observed back u T decode w.alt (Pivot57.Menu.roles w xs) s =
      Cert50.nonzero (Marks68.observations u T
        ((EH25.SweepOnline.orient back (xs.map (colors w s))).map decode)) := by
  unfold observed
  simp only [Pivot57.Menu.roles,List.map_map]
  congr 4
  apply List.map_congr_left
  intro j _
  cases s <;> by_cases h : j = w.p <;>
    simp [colors,Erdos838.Sweep.pivot,rel,h] <;> split <;> simp_all

theorem matched (n : Nat) (ok : Aligned u T back decode rows legal) :
    Pivot67.Matches legal (menu l u T back decode rows legal) (Answer68.keysFor back a n)
      (Slots68.blocks l n back rows (Marks68.observe l u T back decode n)) n := by
  apply (Pivot67.matches_iff ..).mpr
  constructor
  · intro w hn valid s xs sub
    subst n
    let ps := Pivot57.Menu.roles w xs
    have len : ps.length = xs.length := List.length_map _
    have same : ∀ z ∈ ps, z.2 = .eq → z.1 = w.color w.p := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
      simp only [rel]
      split <;> simp_all
    let es := observed back u T decode w.alt ps
    change ((M).block w xs ((packs ps.length (argsFor back ps.length) (argsFor back ps.length)
      (es false) (es true)).map (tag P))).map _ = Marks68.observe l u T back decode w.n xs _
    rw [len]
    have obs : es s = _ := obs_eq u T back decode w xs s
    unfold Marks68.observe
    dsimp only
    rw [← obs]
    by_cases h : xs.length ≤ cap T
    · have lt : ps.length ≤ cap T := len.symm ▸ h
      have he := ok.obs _ _ valid ps lt same
      have mem := incl (w.color w.p) w.alt (.obs ps) (obs_mem T _ lt)
      rw [request,len] at mem
      have e := Rr w s xs (argsFor back xs.length) (argsFor back xs.length)
        (es false) (es true) _ (by rw [ite_self];exact linked back w xs sub) h he mem
      simpa only [show (if s then es true else es false) = es s by cases s <;> rfl] using e
    have nil (s : Bool) : es s = [] := by
      rw [show es s = _ from obs_eq u T back decode w xs s]
      apply large
      cases back <;> simp [EH25.SweepOnline.orient] <;> omega
    simp [nil,packs,Pivot57.Menu.block]
  · intro w hn valid s
    subst n
    have mem := incl (w.color w.p) w.alt .col (by simp [requests])
    have e := Rr w s [] [none] [none] _ _ (Slots68.roles w.n back w.p)
      (by simp [Slots68.roles,w.hp]; exact ⟨w.hp,rfl,fun j h => by obtain rfl : j = 0 := (by simpa using h); rfl⟩) (Nat.zero_le _) (ok.col _ _ valid) mem
    cases s <;> exact e
  · intro w hn valid s i hi
    subst n
    have lt := Nat.lt_trans hi w.hp
    have mem := incl (w.color w.p) w.alt (.past (w.color i)) (by simp [requests,Word53.listed])
    have eq := Rr w s [i] [some 0] [some 0] (rows.column (w.color i)) (rows.column (w.color i))
      (Slots68.roles w.n back i) (by simp [Slots68.roles,lt]; exact ⟨w.hp,rfl,fun j h => by obtain rfl : j = 0 := (by simpa using h); exact ⟨by decide,lt,rfl⟩⟩)
      (Nat.le_max_left _ _) rfl mem
    rw [ite_self] at eq
    exact eq
  · intro w hn valid s
    subst n
    have mem := incl (w.color w.p) w.alt .common (by simp [requests])
    cases s
    · exact Rr w false [] [none] [] _ _ (Slots68.roles w.n back w.p)
        (by simp [Slots68.roles,w.hp]; exact ⟨w.hp,rfl,fun j h => by obtain rfl : j = 0 := (by simpa using h); rfl⟩) (Nat.zero_le _) (ok.common _ _ valid) mem
    exact Rr w true [] [none] [] _ _ ([] : List (Fin w.n))
      (by exact ⟨w.hp,rfl,by simp⟩) (Nat.zero_le _) (ok.common _ _ valid) mem

end EH26.Frame.Pivot69
