module

public import Transversals.Clauses

@[expose] public section

-- TestFormula
section
/-
Small Boolean circuits for bounded-depth quantified formulas. Each
quantifier ranges over at most n fixed alternatives. Relations among
the fixed indices do not depend on the input word and cost at most
a constant per occurrence. Each level costs a factor of at most n².
-/

open Finset
open scoped Classical
namespace ShortClauses.Formula
open MaximumTransversals.Proximity

variable {A I : Type} {n d : ℕ}

def Small (n d : ℕ) (p : (A → Bool) → Prop) : Prop :=
  Circuit A (fun x => decide (p x)) (n^(2*d+1))

private theorem space (hn : 2 ≤ n) :
    n * (n^(2*d+1)+1) + 1 ≤ n^(2*(d+1)+1) := by
  let m := n^(2*d+1)
  have hm : 2 ≤ m := hn.trans (by
    simpa using Nat.pow_le_pow_right (n := n) (by omega) (show 1 ≤ 2*d+1 by omega))
  rw [show 2*(d+1)+1 = 2*d+1+2 by omega, pow_add n (2*d+1) 2, sq, ← mul_assoc]
  have h : n*(m+1)+1 ≤ m*n*2 := by nlinarith
  exact h.trans (Nat.mul_le_mul_left _ hn)

theorem atom (hn : 2 ≤ n) (i : A) :
    Small n d (fun x => x i = true) := by
  have h := (Circuit.input i).weaken (Nat.one_le_pow (2*d+1) n (by omega))
  simpa [Small] using h

theorem fixed (hn : 2 ≤ n) (P : Prop) :
    Small n d (A := A) (fun _ => P) :=
  (Circuit.const (decide P)).weaken (Nat.one_le_pow _ _ (by omega))

theorem pair (hn : 2 ≤ n) (op : Prop → Prop → Prop)
    {p q : (A → Bool) → Prop} (hp : Small n d p) (hq : Small n d q) :
    Small n (d+1) (fun x => op (p x) (q x)) := by
  let f : Bool → Bool → Bool := fun a b => decide (op (a = true) (b = true))
  have g := Circuit.gate f hp hq
  have h : n^(2*d+1)+n^(2*d+1)+1 ≤ n^(2*(d+1)+1) := by
    apply le_trans _ (space hn)
    have := Nat.mul_le_mul_right (n^(2*d+1)+1) hn
    omega
  unfold Small
  convert g.weaken h using 1
  funext x
  rw [Bool.eq_iff_iff]
  simp [f]

private theorem allCost (p : I → (A → Bool) → Prop)
    (h : ∀ i, Small n d (p i)) (s : Finset I) :
    Circuit A (fun x => decide (∀ i ∈ s, p i x)) (s.card * (n^(2*d+1)+1) + 1) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Circuit.const (A := A) true)
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, add_mul, one_mul]
    convert Circuit.gate Bool.and (h i) ih using 1
    · funext x
      simp
    · omega

private theorem anyCost (p : I → (A → Bool) → Prop)
    (h : ∀ i, Small n d (p i)) (s : Finset I) :
    Circuit A (fun x => decide (∃ i ∈ s, p i x)) (s.card * (n^(2*d+1)+1) + 1) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Circuit.const (A := A) false)
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, add_mul, one_mul]
    convert Circuit.gate Bool.or (h i) ih using 1
    · funext x
      simp
    · omega

theorem all [Fintype I] (hn : 2 ≤ n) (hi : Fintype.card I ≤ n)
    {p : I → (A → Bool) → Prop} (h : ∀ i, Small n d (p i)) :
    Small n (d+1) (fun x => ∀ i, p i x) := by
  have fit : (univ : Finset I).card * (n^(2*d+1)+1) + 1 ≤ n^(2*(d+1)+1) := by
    rw [card_univ]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) 1).trans (space hn)
  unfold Small
  convert (allCost p h univ).weaken fit using 1
  funext x
  rw [Bool.eq_iff_iff]
  simp

theorem any [Fintype I] (hn : 2 ≤ n) (hi : Fintype.card I ≤ n)
    {p : I → (A → Bool) → Prop} (h : ∀ i, Small n d (p i)) :
    Small n (d+1) (fun x => ∃ i, p i x) := by
  have fit : (univ : Finset I).card * (n^(2*d+1)+1) + 1 ≤ n^(2*(d+1)+1) := by
    rw [card_univ]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) 1).trans (space hn)
  unfold Small
  convert (anyCost p h univ).weaken fit using 1
  funext x
  rw [Bool.eq_iff_iff]
  simp

end ShortClauses.Formula
end

-- TestExactEntry
section
/-
A field symbol is stored in one-hot notation. A malformed column
denotes zero. The decoder and any fixed ternary operation on symbols
have bounded-depth formulas with fan-in at most the field size.
-/

open scoped Classical
noncomputable section
namespace ShortClauses.ExactLine
open Formula

variable {F A : Type} [Zero F] [Fintype F] {n d : ℕ}

def Named (r : F → Bool) (x : F) : Prop := ∀ i, r i = true ↔ x = i

def read (r : F → Bool) : F :=
  if h : ∃ x, Named r x then h.choose else 0

def code (x i : F) : Bool := decide (x = i)

theorem read_named {r : F → Bool} {x : F} (h : Named r x) : read r = x := by
  have ex : ∃ y, Named r y := ⟨_,h⟩
  rw [read,dite_eq_left ex]
  exact (ex.choose_spec x).mp ((h x).mpr rfl)

theorem read_code (x : F) : read (code x) = x :=
  read_named (fun i => by simp [code])

private theorem read_iff (r : F → Bool) (x : F) :
    read r = x ↔ Named r x ∨ (¬(∃ y, Named r y) ∧ x = 0) := by
  by_cases h : ∃ y, Named r y
  · rw [read,dite_eq_left h]
    constructor
    · rintro rfl
      exact .inl h.choose_spec
    · rintro (hx|hn)
      · exact (h.choose_spec x).mp ((hx x).mpr rfl)
      · exact (hn.1 h).elim
  · have hx : ¬Named r x := fun a => h ⟨x,a⟩
    simp [read,h,hx,eq_comm]

def Symbol (n d : ℕ) (f : (A → Bool) → F) : Prop :=
  ∀ z, Small n d (fun m => f m = z)

omit [Zero F] in
private theorem named (hn : 2 ≤ n) (hf : Fintype.card F ≤ n) (v : F → A) (z : F) :
    Small n (d+2) (fun m => Named (fun i => m (v i)) z) := by
  apply Formula.all hn hf
  intro i
  exact pair hn Iff (atom hn (v i)) (fixed hn (z = i))

theorem entry (hn : 2 ≤ n) (hf : Fintype.card F ≤ n) (v : F → A) :
    Symbol n (d+4) (fun m => read (fun i => m (v i))) := by
  intro z
  simp only [read_iff]
  apply pair hn (fun a b => a ∨ (¬b ∧ z = 0))
  · exact named (d := d+1) hn hf v z
  · apply Formula.any hn hf
    exact fun i => named hn hf v i

omit [Zero F] in
theorem operate (hn : 2 ≤ n) (hf : Fintype.card F ≤ n)
    (op : F → F → F → F) {f g h : (A → Bool) → F}
    (sf : Symbol n d f) (sg : Symbol n d g) (sh : Symbol n d h) :
    Symbol n (d+6) (fun m => op (f m) (g m) (h m)) := by
  intro z
  have key (m) : op (f m) (g m) (h m) = z ↔
      ∃ x y u : F, f m = x ∧ g m = y ∧ h m = u ∧ op x y u = z := by simp
  simp only [key]
  apply Formula.any hn hf
  intro x
  apply Formula.any hn hf
  intro y
  apply Formula.any hn hf
  intro u
  have lift {f : (A → Bool) → F} (a : Symbol n d f) (i : F) :
      Small n (d+1) (fun m => f m = i) := by
    simpa only [and_self] using pair hn And (a i) (a i)
  have lift' : Small n (d+2) (fun m => f m = x) := by
    simpa only [and_self] using pair hn And (lift sf x) (lift sf x)
  exact pair hn And lift' (pair hn And (lift sg y) (pair hn And (sh u) (fixed hn _)))

omit [Zero F] in
theorem agree (hn : 2 ≤ n) (hf : Fintype.card F ≤ n)
    {f g : (A → Bool) → F} (sf : Symbol n d f) (sg : Symbol n d g) :
    Small n (d+2) (fun m => f m = g m) := by
  have key (m) : f m = g m ↔ ∃ z, f m = z ∧ g m = z := by simp [eq_comm]
  simp only [key]
  apply Formula.any hn hf
  intro z
  exact pair hn And (sf z) (sg z)

end ShortClauses.ExactLine
end
end

-- TestExactSum
section
/-
Short addition traces. A sum of at most n contributions costs
polynomial size even if the addition table is given as a truth table.
Every prefix, including the two endpoints, is explicitly checked.
-/

open Finset
open scoped Classical
noncomputable section
namespace ShortClauses.ExactLine

variable {F A J : Type} [Field F] [Fintype F] [Fintype J] {n d : ℕ}

abbrev Steps (J : Type) [Fintype J] := Fin (Fintype.card J + 1)

def trace (u : J → F) (i : Steps J) : F :=
  ∑ j ∈ univ.filter (fun j => (Fintype.equivFin J j).val < i.val), u j

def Adds (u : J → F) (z : F) (w : Steps J → F) : Prop :=
  w 0 = 0 ∧ w (Fin.last _) = z ∧ ∀ i : Fin (Fintype.card J),
    w i.succ = w i.castSucc + u ((Fintype.equivFin J).symm i)

omit [Fintype F] in
theorem trace_valid (u : J → F) : Adds u (∑ j, u j) (trace u) := by
  refine ⟨by simp [trace],?_,?_⟩
  · have eq : univ.filter (fun j => (Fintype.equivFin J j).val < Fintype.card J) =
        univ := filter_true_of_mem (fun j _ => (Fintype.equivFin J j).isLt)
    simp only [trace,Fin.val_last,eq]
  · intro i
    let e := Fintype.equivFin J
    have eq : univ.filter (fun j => (e j).val < i.succ.val) =
        insert (e.symm i) (univ.filter (fun j => (e j).val < i.castSucc.val)) := by
      ext j
      simp only [mem_filter,mem_univ,true_and,mem_insert,← Equiv.apply_eq_iff_eq e,
        Equiv.apply_symm_apply,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
      omega
    change (∑ j ∈ univ.filter (fun j => (e j).val < i.succ.val), u j) =
      (∑ j ∈ univ.filter (fun j => (e j).val < i.castSucc.val), u j) + u (e.symm i)
    rw [eq,sum_insert (by simp),add_comm]

omit [Fintype F] in
theorem Adds.result {u : J → F} {z : F} {w : Steps J → F} (h : Adds u z w) :
    z = ∑ j, u j := by
  have t := trace_valid u
  have eq (i : Steps J) : w i = trace u i := by
    induction i using Fin.induction with
    | zero => exact h.1.trans t.1.symm
    | succ i ih => rw [h.2.2 i,t.2.2 i,ih]
  exact h.2.1.symm.trans ((eq _).trans t.2.1)

open Formula

theorem small_trace (hn : 2 ≤ n) (hf : Fintype.card F ≤ n) (hj : Fintype.card J ≤ n)
    (k : J → F) {v : J → (A → Bool) → F} {w : Steps J → (A → Bool) → F}
    {z : (A → Bool) → F}
    (sv : ∀ i, Symbol n (d+4) (v i))
    (sw : ∀ i l, Symbol n (l+4) (w i))
    (sz : Symbol n (d+11) z) :
    Small n (d+15) (fun m => Adds (fun i => k i * v i m) (z m) (fun i => w i m)) := by
  apply pair hn And
  · exact sw 0 (d+10) 0
  · apply pair hn And
    · exact agree hn hf (sw _ (d+7)) sz
    · apply Formula.all hn (show Fintype.card (Fin (Fintype.card J)) ≤ n by rw [Fintype.card_fin]; exact hj)
      intro i
      exact agree hn hf (sw _ (d+6))
        (operate hn hf (fun a b _ => a + k ((Fintype.equivFin J).symm i) * b)
          (sw _ d) (sv _) (sv ((Fintype.equivFin J).symm i)))

end ShortClauses.ExactLine
end
end

-- TestSeats
section
/-
Certify two exact quotas with distinct labels for the retained units.
This avoids any binary counting circuit. The labels also make overlaps
between the different field predicates harmless.
-/

open Finset
namespace ShortClauses.RecordData
variable {S C H J U : Type} [DecidableEq C] (P : RecordData S C H J U)

abbrev Seat := Fin P.high ⊕ Fin P.low

def upperSeat : P.Seat → Prop
  | .inl _ => True
  | .inr _ => False

def fits (f : P.Seat → C) : Prop :=
  Function.Injective f ∧ ∀ i, f i ∈ P.group ↔ P.upperSeat i

/-- A quota choice is precisely the image of a correctly grouped injection. -/
theorem seats (K : Finset C) :
    ((P.group ∩ K).card = P.high ∧ (K \ P.group).card = P.low) ↔
      ∃ f : P.Seat → C, P.fits f ∧ ∀ c, c ∈ K ↔ ∃ i, f i = c := by
  constructor
  · intro h
    let a : Fin P.high ≃ ↥(P.group ∩ K) :=
      (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans h.1)).symm
    let b : Fin P.low ≃ ↥(K \ P.group) :=
      (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans h.2)).symm
    let f : P.Seat → C := Sum.elim (fun i => (a i).val) (fun j => (b j).val)
    have tag : ∀ i, f i ∈ P.group ↔ P.upperSeat i := by
      rintro (i | j)
      · exact iff_true_intro (mem_inter.mp (a i).property).1
      · exact iff_false_intro (mem_sdiff.mp (b j).property).2
    refine ⟨f, ⟨?_, tag⟩, ?_⟩
    · rintro (i|j) (i'|j') h'
      · exact congrArg Sum.inl (a.injective (Subtype.ext h'))
      · have p := (tag (.inl i)).mpr trivial
        rw [h'] at p
        exact False.elim ((tag _).mp p)
      · have p := (tag (.inl i')).mpr trivial
        rw [← h'] at p
        exact False.elim ((tag _).mp p)
      · exact congrArg Sum.inr (b.injective (Subtype.ext h'))
    · intro c
      constructor
      · intro hc
        by_cases hg : c ∈ P.group
        · let z : ↥(P.group ∩ K) := ⟨c,mem_inter.mpr ⟨hg,hc⟩⟩
          exact ⟨Sum.inl (a.symm z), congrArg Subtype.val (a.apply_symm_apply z)⟩
        · let z : ↥(K \ P.group) := ⟨c,mem_sdiff.mpr ⟨hc,hg⟩⟩
          exact ⟨Sum.inr (b.symm z), congrArg Subtype.val (b.apply_symm_apply z)⟩
      · rintro ⟨i|j,rfl⟩
        · exact (mem_inter.mp (a i).property).2
        · exact (mem_sdiff.mp (b j).property).1
  · rintro ⟨f,⟨inj,tag⟩,image⟩
    have high : P.group ∩ K = univ.image (fun i => f (.inl i)) := by
      ext c
      constructor
      · intro h
        obtain ⟨hg, hk⟩ := mem_inter.mp h
        obtain ⟨i|j,rfl⟩ := (image c).mp hk
        · exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
        · exact False.elim ((tag _).mp hg)
      · intro h
        obtain ⟨i,_,rfl⟩ := mem_image.mp h
        exact mem_inter.mpr ⟨(tag _).mpr trivial, (image _).mpr ⟨_,rfl⟩⟩
    have low : K \ P.group = univ.image (fun i => f (.inr i)) := by
      ext c
      constructor
      · intro h
        obtain ⟨hk, hg⟩ := mem_sdiff.mp h
        obtain ⟨i|j,rfl⟩ := (image c).mp hk
        · exact (hg ((tag _).mpr trivial)).elim
        · exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
      · intro h
        obtain ⟨i,_,rfl⟩ := mem_image.mp h
        exact mem_sdiff.mpr ⟨(image _).mpr ⟨_,rfl⟩, (tag _).mp⟩
    have ai : Function.Injective (fun i => f (.inl i)) := inj.comp Sum.inl_injective
    have bi : Function.Injective (fun i => f (.inr i)) := inj.comp Sum.inr_injective
    rw [high, low, card_image_of_injective _ ai, card_image_of_injective _ bi]
    simp

theorem seats_le [Fintype C] (hne : Nonempty (Record P)) :
    Fintype.card P.Seat ≤ Fintype.card C := by
  obtain ⟨w⟩ := hne
  obtain ⟨f, hf, _⟩ := (P.seats w.kept).mp ⟨w.upper, w.lower⟩
  exact Fintype.card_le_of_injective f hf.1

end ShortClauses.RecordData
end

-- TestParse
section
/-
One-hot witnesses for the common word. A single word specifies one
schedule, one job per row and one distinct retained unit per seat.
Read and write are proved independently of all circuit bounds.
-/

open Finset
open scoped Classical
namespace ShortClauses.RecordData
variable {S C H J U : Type} (P : RecordData S C H J U)

abbrev Key := S ⊕ (H × U) ⊕ (P.Seat × C)

def Single {I : Type} (a : I → Prop) : Prop :=
  (∃ i, a i) ∧ ∀ i j, a i → a j → i = j

theorem single_iff {I : Type} {a : I → Prop} :
    Single a ↔ ∃ z, ∀ i, a i ↔ z = i := by
  constructor
  · rintro ⟨⟨z,hz⟩,h⟩
    exact ⟨z,fun i => ⟨h z i hz, fun e => e ▸ hz⟩⟩
  · rintro ⟨z,hz⟩
    exact ⟨⟨z,(hz z).mpr rfl⟩, fun i j hi hj => ((hz i).mp hi).symm.trans ((hz j).mp hj)⟩

def sched (m : P.Key → Bool) (s : S) := m (.inl s) = true
def job (m : P.Key → Bool) (h : H) (u : U) := m (.inr (.inl (h,u))) = true
def sits (m : P.Key → Bool) (i : P.Seat) (c : C) := m (.inr (.inr (i,c))) = true

def chosen (m : P.Key → Bool) (c : C) := ∃ i, P.sits m i c

def marks (m : P.Key → Bool) (c : C) : Prop :=
  ∃ h u, P.job m h u ∧ (P.ownRow c = some h ∧ P.on h u)

def legal (m : P.Key → Bool) : Prop :=
  ((Single (P.sched m) ∧ ∀ h, Single (P.job m h)) ∧
   ((∀ i, Single (P.sits m i)) ∧ ∀ i j c, P.sits m i c → P.sits m j c → i = j)) ∧
  (((∀ i c, P.sits m i c → (c ∈ P.group ↔ P.upperSeat i)) ∧
    (∀ h u, P.job m h u → P.ok h u)) ∧
   ((∀ j, (∃ s c, P.sched m s ∧ (P.chosen m c ∧ P.owner s c j)) ∨
          ∃ h u, P.job m h u ∧ P.touches h u j) ∧
    (∀ h u c, (P.job m h u ∧ (P.on h u ∧ P.ownRow c = some h)) → P.chosen m c)))

def accepts (c : C) (m : P.Key → Bool) := P.legal m ∧ ¬ P.marks m c

variable [DecidableEq C]

/-- Every legal word has one record with precisely the marked senders. -/
theorem read [Fintype C] (m : P.Key → Bool) (valid : P.legal m) :
    ∃ w : Record P, ∀ c, w.active c ↔ P.marks m c := by
  obtain ⟨⟨⟨sch,jobs⟩,⟨seats,inj⟩⟩,⟨⟨tag,ok⟩,⟨cover,intact⟩⟩⟩ := valid
  obtain ⟨s,hs⟩ := single_iff.mp sch
  choose j hj using fun h => single_iff.mp (jobs h)
  choose f hf using fun i => single_iff.mp (seats i)
  let K := univ.filter (P.chosen m)
  have det (c : C) : c ∈ K ↔ P.chosen m c := by simp [K]
  have fit : P.fits f := by
    constructor
    · intro i i' h
      exact inj i i' (f i) ((hf _ _).mpr rfl) ((hf _ _).mpr h.symm)
    · exact fun i => tag i (f i) ((hf _ _).mpr rfl)
  have count := (P.seats K).mpr ⟨f, fit, fun c =>
    (det c).trans (exists_congr fun i => hf i c)⟩
  refine ⟨{
    schedule := s
    kept := K
    job := j
    upper := count.1
    lower := count.2
    valid := fun h => ok h (j h) ((hj _ _).mpr rfl)
    cover := ?_
    intact := fun h on c row => (det c).mpr
      (intact h (j h) c ⟨(hj _ _).mpr rfl,on,row⟩)
  }, ?_⟩
  · intro l
    rcases cover l with ⟨s',c,hs',hc,ho⟩ | ⟨h,u,hu,ht⟩
    · rw [← (hs s').mp hs'] at ho
      exact Or.inl ⟨c,(det c).mpr hc,ho⟩
    · rw [← (hj h u).mp hu] at ht
      exact Or.inr ⟨h,ht⟩
  · intro c
    constructor
    · rintro ⟨h,row,on⟩
      exact ⟨h,j h,(hj _ _).mpr rfl,row,on⟩
    · rintro ⟨h,u,hu,row,on⟩
      rw [← (hj h u).mp hu] at on
      exact ⟨h,row,on⟩

/-- Write a valid record with all its inactive predicates simultaneously true. -/
theorem write (w : Record P) :
    ∃ m : P.Key → Bool, ∀ c, ¬w.active c → P.accepts c m := by
  obtain ⟨f,⟨inj,tag⟩,image⟩ := (P.seats w.kept).mp ⟨w.upper,w.lower⟩
  let m : P.Key → Bool := Sum.elim (fun s => decide (w.schedule = s))
    (Sum.elim (fun p => decide (w.job p.1 = p.2)) (fun p => decide (f p.1 = p.2)))
  have hs (s : S) : P.sched m s ↔ w.schedule = s := decide_eq_true_iff
  have hj (h : H) (u : U) : P.job m h u ↔ w.job h = u := decide_eq_true_iff
  have hf (i : P.Seat) (c : C) : P.sits m i c ↔ f i = c := decide_eq_true_iff
  have keep (c : C) : P.chosen m c ↔ c ∈ w.kept :=
    (exists_congr fun i => hf i c).trans (image c).symm
  have valid : P.legal m := by
    refine ⟨⟨⟨single_iff.mpr ⟨_,hs⟩, fun h => single_iff.mpr ⟨_,hj h⟩⟩,
      ⟨fun i => single_iff.mpr ⟨_,hf i⟩,?_⟩⟩, ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩
    · exact fun i j c hi hj' => inj (((hf i c).mp hi).trans ((hf j c).mp hj').symm)
    · intro i c h
      rw [← (hf i c).mp h]
      exact tag i
    · intro h u hu
      rw [← (hj h u).mp hu]
      exact w.valid h
    · intro l
      rcases w.cover l with ⟨c,hc,ho⟩ | ⟨h,ht⟩
      · exact Or.inl ⟨_,c,(hs _).mpr rfl,(keep c).mpr hc,ho⟩
      · exact Or.inr ⟨h,_,(hj _ _).mpr rfl,ht⟩
    · rintro h u c ⟨hu,on,row⟩
      rw [← (hj h u).mp hu] at on
      exact (keep c).mpr (w.intact h on c row)
  refine ⟨m,fun c off => ⟨valid,?_⟩⟩
  rintro ⟨h,u,hu,row,on⟩
  rw [← (hj h u).mp hu] at on
  exact off ⟨h,row,on⟩

/-- Illegal words are rejected by every sender, so any valid fallback works. -/
theorem recover [Fintype C] (hne : Nonempty (Record P)) (m : P.Key → Bool) :
    ∃ w : Record P, ∀ c, w.active c → ¬P.accepts c m := by
  by_cases h : P.legal m
  · obtain ⟨w, hw⟩ := P.read m h
    exact ⟨w, fun c a b => b.2 ((hw c).mp a)⟩
  · exact hne.elim fun w => ⟨w, fun _ _ b => h b.1⟩

end ShortClauses.RecordData
end

-- TestRecordSize
section
/-
Compile the actual schedule, quota, row and cover predicate. Each bound
is per sender and includes every part of the validity check.
-/

namespace ShortClauses.RecordData
open Formula

variable {S C H J U : Type} [Fintype S] [Fintype C] [Fintype H] [Fintype J] [Fintype U]
  [DecidableEq C] (P : RecordData S C H J U) {n : ℕ}

private theorem oneHot {A I : Type} [Fintype I] {d : ℕ} (hn : 2 ≤ n)
    (hi : Fintype.card I ≤ n) (v : I → A) :
    Small n (d+4) (fun m => Single (fun i => m (v i) = true)) := by
  unfold Single
  apply pair hn And
  · apply Formula.any hn hi
    exact fun i => atom hn (v i)
  · apply Formula.all hn hi
    intro i
    apply Formula.all hn hi
    intro j
    exact pair hn (fun a b => a → b → i = j) (atom hn (v i)) (atom hn (v j))

theorem predicate (hne : Nonempty (Record P)) (hn : 2 ≤ n)
    (s : Fintype.card S ≤ n) (c : Fintype.card C ≤ n) (h : Fintype.card H ≤ n)
    (j : Fintype.card J ≤ n) (u : Fintype.card U ≤ n) (z : C) :
    Small n 11 (P.accepts z) := by
  have t := (P.seats_le hne).trans c
  unfold accepts legal marks
  apply pair hn (fun a b => a ∧ ¬b)
  · apply pair hn And
    · apply pair hn And
      · apply pair hn And
        · exact oneHot (d := 3) hn s Sum.inl
        · apply Formula.all hn h
          intro r
          exact oneHot (A := P.Key) (d := 2) hn u (fun x => .inr (.inl (r,x)))
      · apply pair hn And
        · apply Formula.all hn t
          intro i
          exact oneHot (A := P.Key) (d := 2) hn c (fun x => .inr (.inr (i,x)))
        · apply Formula.all hn t
          intro i
          apply Formula.all hn t
          intro i'
          apply Formula.all hn c
          intro x
          exact pair hn (fun a b => a → b → i = i') (atom (A := P.Key) hn (.inr (.inr (i,x))))
            (atom (A := P.Key) hn (.inr (.inr (i',x))))
    · apply pair hn And
      · apply pair hn And
        · apply Formula.all hn t
          intro i
          apply Formula.all hn c
          intro x
          exact pair hn (fun a b => a → b) (atom (A := P.Key) hn (.inr (.inr (i,x))))
            (fixed hn (x ∈ P.group ↔ P.upperSeat i))
        · apply Formula.all hn h
          intro r
          apply Formula.all hn u
          intro x
          exact pair hn (fun a b => a → b) (atom (A := P.Key) hn (.inr (.inl (r,x)))) (fixed hn (P.ok r x))
      · apply pair hn And
        · apply Formula.all hn j
          intro l
          apply pair hn Or
          · apply Formula.any hn s
            intro a
            apply Formula.any hn c
            intro x
            apply pair hn And
            · exact atom (A := P.Key) hn (.inl a)
            · apply pair hn And
              · unfold chosen
                apply Formula.any hn t
                exact fun i => atom (A := P.Key) hn (.inr (.inr (i,x)))
              · exact fixed hn (P.owner a x l)
          · apply Formula.any hn h
            intro r
            apply Formula.any hn u
            intro x
            exact pair hn And (atom (A := P.Key) hn (.inr (.inl (r,x)))) (fixed hn (P.touches r x l))
        · apply Formula.all hn h
          intro r
          apply Formula.all hn u
          intro x
          apply Formula.all hn c
          intro z'
          apply pair hn (fun a b => a → b)
          · exact pair hn And (atom (A := P.Key) hn (.inr (.inl (r,x))))
              (fixed hn (P.on r x ∧ P.ownRow z' = some r))
          · unfold chosen
            apply Formula.any hn t
            exact fun i => atom (A := P.Key) hn (.inr (.inr (i,z')))
  · apply Formula.any hn h
    intro r
    apply Formula.any hn u
    intro x
    exact pair hn And (atom (A := P.Key) hn (.inr (.inl (r,x))))
      (fixed hn (P.ownRow z = some r ∧ P.on r x))

end ShortClauses.RecordData
end

-- TestRecordAbility
section
/-
Turn the concrete record predicate into bounded circuits for one
common numbered input. Both clause constructions use this theorem.
-/
open scoped Classical
namespace ShortClauses
open MaximumTransversals.Proximity

namespace RecordData
variable {S C H J U : Type} [Fintype S] [Fintype C] [Fintype H] [Fintype J] [Fintype U]
  [DecidableEq C] (P : RecordData S C H J U) {n : ℕ}

omit [Fintype J] in
private theorem length (hne : Nonempty (Record P)) (hn : 2 ≤ n)
    (s : Fintype.card S ≤ n) (c : Fintype.card C ≤ n)
    (h : Fintype.card H ≤ n) (u : Fintype.card U ≤ n) :
    1 ≤ Fintype.card P.Key ∧ Fintype.card P.Key ≤ n^24 := by
  have t := (P.seats_le hne).trans c
  constructor
  · obtain ⟨w⟩ := hne
    exact Fintype.card_pos_iff.mpr ⟨.inl w.schedule⟩
  · simp only [Key, Fintype.card_sum, Fintype.card_prod]
    change Fintype.card (Fin P.high ⊕ Fin P.low) ≤ n at t
    rw [Fintype.card_sum] at t
    have a := Nat.mul_le_mul h u
    have b := Nat.mul_le_mul t c
    calc
      _ ≤ n^2 * 4 := by nlinarith
      _ ≤ n^2 * n^2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ = n^4 := (pow_add n 2 2).symm
      _ ≤ n^24 := Nat.pow_le_pow_right (by omega) (by decide)

/-- Write the bounded circuits on one common numbered input. -/
theorem testable (hne : Nonempty (Record P)) (hn : 2 ≤ n)
    (s : Fintype.card S ≤ n) (c : Fintype.card C ≤ n) (h : Fintype.card H ≤ n)
    (j : Fintype.card J ≤ n) (u : Fintype.card U ≤ n) :
    Testable C (Record P) Record.active (n^24) := by
  obtain ⟨lo,hi⟩ := P.length hne hn s c h u
  let e := Fintype.equivFin P.Key
  let f (z : C) (m : P.Key → Bool) := decide (P.accepts z m)
  refine ⟨_,lo,hi,fun z x => f z (fun a => x (e a)),?_,?_,?_⟩
  · intro z
    have circuit : Circuit P.Key (f z) (n^(2*11+1)) := P.predicate hne hn s c h j u z
    exact (circuit.rename e).weaken (Nat.pow_le_pow_right (by omega) (by decide))
  · intro w
    obtain ⟨m,accept⟩ := P.write w
    refine ⟨fun i => m (e.symm i),fun z off => ?_⟩
    simpa [f] using accept z off
  · intro x
    obtain ⟨w,bad⟩ := P.recover hne (fun a => x (e a))
    exact ⟨w,fun z act => fun ht => bad z act (of_decide_eq_true ht)⟩

end RecordData

end ShortClauses
end
