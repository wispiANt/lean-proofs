module

public import Transversals.Frames
public import Transversals.Permutations
public import Transversals.Scales
public import Transversals.Erasure
public import Mathlib.Data.Fintype.Sum

@[expose] public section

-- CapPlans
section
namespace Slots
open Finset ShortClauses
open scoped Classical

variable {C W S K Y D A X : Type}

abbrev Location (C D A Z : Type) := (C × D × A) ⊕ Z

structure Plan (C W D A Z : Type) (V : C → Prop) (s : C → ℕ) (target L price : ℕ) where
  fit : W → Prop
  kept : W → Finset C
  active : W → C → Prop
  marks : C → Location C D A Z → Prop
  portion : W → C → Finset (Location C D A Z)
  use : ∀ w c, active w c → V c ∧ c ∈ kept w
  total : ∀ w, ∑ c ∈ kept w, s c = target
  assign : ∀ w c z, z ∈ portion w c → active w c ∧ marks c z
  small : ∀ w c, (portion w c).card ≤ price
  cover : ∀ w c, c ∉ kept w → ∀ d a, ∃ i, Sum.inl (c,d,a) ∈ portion w i
  sparse : ∀ w, fit w → ∀ c, c ∈ kept w → ∀ d, ∃ M : Finset A, M.card ≤ L ∧
    ∀ i, active w i → ∀ a, marks i (.inl (c,d,a)) → a ∈ M

structure Budget (p a x gap lim price : ℕ) : Prop where
  pos : 0 < gap
  support : 2 * gap * lim < p
  pay : 8 * gap * (x + 4*price) ≤ p*a

def Balanced [Fintype A] (col : A → Y) : Prop :=
  ∀ y, 100*(univ.filter fun a => col a = y).card ≤ Fintype.card A

structure Inner (C W D A : Type) [Fintype D] (V : C → Prop)
    (s L t M price : ℕ) where
  branch : Bool → C → D → Bool
  plain : ∀ b c, ¬V c → ∀ d, branch b c d = false
  plan : ∀ b : Bool, Plan C W D A Empty V
    (fun c => ∑ d, (s - (branch b c d).toNat)) (t-b.toNat) L price
  remove : ∀ b (E : Finset C), E.card ≤ 3*M → ∃ w, (plan b).fit w ∧ ∀ c ∈ E, c ∉ (plan b).kept w

structure Outer (G : Geo S C K Y) (ty : X → Y) (W D A : Type)
    (V : C → Prop) (s : C → ℕ) (target L price h : ℕ)
    extends Plan C W D A (K × X) V s target L price where
  schedule : W → S
  allowed : ∀ w, fit w → ∀ c, c ∈ kept w → G.allowed (schedule w) c
  coverX : ∀ w k x, (¬ ∃ c ∈ kept w, G.lift (schedule w) (ty x) c = k) →
    ∃ i, Sum.inr (k,x) ∈ portion w i
  remove : ∀ z (E : Finset C), E.card ≤ h →
    ∃ w, fit w ∧ schedule w = z ∧ ∀ c ∈ E, c ∉ kept w

end Slots
end

-- CapGraph
section
namespace Slots
open Finset ShortClauses ShortClauses.Frequencies
open scoped Classical
noncomputable section

variable {C W D A Z Y B : Type} {V : C → Prop} {s : C → ℕ}
    {t L price gap lim x r : ℕ} {col : A → Y} {ty : Z → Y}

abbrev Latent (V : C → Prop) (D : Type) := {c // ¬V c} × D
abbrev Gate (V : C → Prop) (D A : Type) := {c // V c} × D × A × Label
abbrev Output (V : C → Prop) (D A Z : Type) := Gate V D A ⊕ Z

def shade (V : C → Prop) (D : Type) (col : A → Y) (ty : Z → Y) :
    Output V D A Z → Y := Sum.elim (fun x => col x.2.2.1) ty

def origin : Output V D A Z → Location C D A Z
  | .inl (c,d,a,_) => .inl (c.val,d,a)
  | .inr z => .inr z

/-- All old edges coexist. A bundle certificate can use just one layout. -/
structure Board [Fintype D] [Fintype A] (P : Plan C W D A Z V s t L price)
    (col : A → Y) (ty : Z → Y) (r x : ℕ) where
  graph : SimpleGraph Z
  touch : Z → C → D → A → Prop
  proper : ∀ i j, graph.Adj i j → ty i ≠ ty j
  colored : ∀ z c d a, touch z c d a → ty z ≠ col a
  body : C → D → SimpleGraph A
  color : ∀ c d a b, (body c d).Adj a b → col a ≠ col b
  value : C → D → ℕ
  plain : ∀ c, ¬V c → ∀ d, value c d = r
  size : ∀ c d, (body c d).indepNum ≤ value c d
  large : ∀ c d, Fintype.card A ≤ 3*value c d
  subtotal : ∀ c, ∑ d, value c d ≤ s c
  part : W → C → Finset Z
  part_le : ∀ w c, (part w c).card ≤ x
  coverZ : ∀ w z, (∃ c ∈ P.kept w, z ∈ part w c) ∨ ∃ c, .inr z ∈ P.portion w c
  upper : ∀ w c, ∀ I : Finset Z, Safe graph I → ∀ u : D → A → ℕ,
    (∀ d a, u d a ≤ 4) → (∀ d, ∑ a, u d a ≤ value c d) →
    (∀ z ∈ I, ∀ d a, touch z c d a → u d a = 0) →
    (I ∩ part w c).card + ∑ d, ∑ a, u d a ≤ s c

variable [Fintype D] [Fintype A] {P : Plan C W D A Z V s t L price}

namespace Board
variable (F : Board P col ty r x) (q : C → D → Clause B)

def assertsBit (q : C → D → Clause B) (v : Output V D A Z) (b : B) (u : Bool) : Prop :=
  ∃ c d a j, v = .inl (c,d,a,some j) ∧ q c.val d j = (b,u)

def sends (v : Output V D A Z) (i : C) : Prop :=
  ∃ c d a, v = .inl (c,d,a,none) ∧ c.val = i

def old : Output V D A Z → Output V D A Z → Prop
  | .inr z, .inr y => F.graph.Adj z y
  | .inr z, .inl (c,d,a,_) => F.touch z c.val d a
  | .inl _, .inr _ => False
  | .inl (c,d,a,l), .inl (c',d',b,m) =>
      c = c' ∧ d = d' ∧ ((F.body c.val d).Adj a b ∧ l = m ∨ l ≠ m)

def arrow (v u : Output V D A Z) : Prop :=
  F.old v u ∨ (∃ b, assertsBit q v b true ∧ assertsBit q u b false) ∨
    (∃ i, sends v i ∧ P.marks i (origin u))

def build : SimpleGraph (Output V D A Z) where
  Adj v u := shade V D col ty v ≠ shade V D col ty u ∧
    (F.arrow q v u ∨ F.arrow q u v)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def contact (v : Output V D A Z) (p : Latent V D) (a : A) : Prop :=
  shade V D col ty v ≠ col a ∧
    ((∃ z, v = .inr z ∧ F.touch z p.1.val p.2 a) ∨
     (∃ i, sends v i ∧ P.marks i (.inl (p.1.val,p.2,a))))

end Board

end
end Slots
end

-- SlotMapper
section
open Finset ShortClauses
open scoped Classical
noncomputable section
namespace Slots

variable {S C T N I R D A Z : Type} [Fintype C] {k cost price L target : ℕ}

structure Mapper (p : Directory S C T N) (D A Z I : Type)
    [Fintype D] [Fintype A] [Fintype Z] (price : ℕ) where
  tile : Location C D A Z → T
  piece : Location C D A Z → I
  root : C → T
  addr : A ↪ I
  core : ∀ c d a, tile (.inl (c,d,a)) = root c
  place : ∀ c d a, piece (.inl (c,d,a)) = addr a
  fixed : ∀ s c d, p.holder s c (root d) ↔ c = d
  size : ∀ n : N, ∀ i : I, ∃ E : Finset (Location C D A Z), E.card ≤ price ∧
    ∀ z, n ∈ p.tags (tile z) → piece z = i → z ∈ E

namespace Mapper
open Nested

variable [Fintype D] [Fintype A] [Fintype Z] (p : Directory S C T N)
    (b : Roster C R Unit) (g : Quota C) (m : Marking R N I k cost)
    (M : Mapper p D A Z I price)

local notation "W" => Record (p.data b g m)

def portion (w : W) (c : C) : Finset (Location C D A Z) :=
  univ.filter fun z => p.part b g m w c (M.tile z) (M.piece z)

theorem mem (w : W) (c : C) (z : Location C D A Z) :
    z ∈ M.portion p b g m w c ↔ p.part b g m w c (M.tile z) (M.piece z) := by
  simp [portion]

theorem budget (w : W) (c : C) : (M.portion p b g m w c).card ≤ price := by
  rcases p.unique b g m w c with ⟨n,i,withPair⟩|empty
  · obtain ⟨E,sz,cover⟩ := M.size n i
    refine le_trans (card_le_card ?_) sz
    intro z h
    obtain ⟨ok,eq⟩ := withPair _ _ ((M.mem p b g m w c z).mp h)
    exact cover z ok eq
  · have eq : M.portion p b g m w c = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun z h => empty _ _ ((M.mem p b g m w c z).mp h)
    simp [eq]

theorem blocked (w : W) (z : Location C D A Z)
    (unused : ¬∃ c ∈ w.kept, p.holder w.schedule c (M.tile z)) :
    ∃ c, z ∈ M.portion p b g m w c := by
  obtain ⟨c,h⟩ := (p.covered b g m w (M.tile z) (M.piece z)).resolve_left unused
  exact ⟨c,(M.mem p b g m w c z).mpr h⟩

def make (goal : C → ℕ) (tot : ∀ J, g.admissible J → (∑ c ∈ J, goal c) = target)
    (extra : W → Prop) (room : 2*cost ≤ L) :
    Plan C W D A Z b.sender goal target L price where
  fit w := p.light b g m w ∧ extra w
  kept := Record.kept
  active := Record.active
  marks c z := p.mask b m c (M.tile z) (M.piece z)
  portion := M.portion p b g m
  use w _ h := p.intact b g m w h
  total w := tot w.kept (p.totals b g m w)
  assign w c z h := p.assigns b g m w ((M.mem p b g m w c z).mp h)
  small := M.budget p b g m
  cover := by
    intro w c hc d a
    apply M.blocked
    rw [M.core]
    rintro ⟨i,hi,eq⟩
    exact hc ((M.fixed _ i c).mp eq ▸ hi)
  sparse := by
    rintro w ⟨light,_⟩ c hc d
    obtain ⟨E,sz,cover⟩ := light (M.root c) ⟨c,hc,(M.fixed _ c c).mpr rfl⟩
    refine ⟨univ.filter fun a => M.addr a ∈ E,?_,?_⟩
    · refine le_trans ?_ (sz.trans room)
      apply card_le_card_of_injOn M.addr _ M.addr.injective.injOn
      intro a ha
      exact (mem_filter.mp ha).2
    · intro i hi a h
      rw [M.core,M.place] at h
      exact mem_filter.mpr ⟨mem_univ _,cover i hi _ h⟩

end Mapper
end Slots
end
end

-- SlotInner
section
open Finset ShortClauses
open scoped Classical
noncomputable section
namespace Slots

open Nested.Numbers
theorem rise_room {v w : ℕ} (large : 20 ≤ v) (hw : w ≤ 2^v) :
    2*(16*v)*(2*2^(8*v))*w^4*(1000*(16*v)) ≤ 2^(15*v) := by
  calc
    _ ≤ 2*2^v*(2*2^(8*v))*(2^v)^4*(2^10*2^v) := by
      have := scale16 v large
      gcongr; norm_num
    _ ≤ _ := by
      rw [show 2*2^v = 2^(v+1) by rw [pow_succ,Nat.mul_comm],
        show 2*2^(8*v) = 2^(8*v+1) by rw [pow_succ,Nat.mul_comm 2]]
      rw [←pow_mul,←pow_add,←pow_add,←pow_add,←pow_add]
      exact mono (by omega)

open Nested

variable {C D A R : Type} [Fintype C] [Fintype D] [Fintype A] [Fintype R]
variable {s L v e B : ℕ}

def dirIn (C : Type) [Fintype C] : Directory Unit C C C where
  holder _ c t := c = t
  tags t := {t}
  request _ J := univ \ J
  sparse t := by simp
  covers s J t := by simp

def mapIn (C D A : Type) [Fintype C] [Fintype D] [Fintype A] :
    Mapper (dirIn C) D A Empty A (Fintype.card D) where
  tile z := z.elim Prod.fst Empty.elim
  piece z := z.elim (fun p => p.2.2) Empty.elim
  root := id
  addr := Function.Embedding.refl _
  core _ _ _ := rfl
  place _ _ _ := rfl
  fixed _ _ _ := Iff.rfl
  size := by
    intro n i
    refine ⟨univ.image (fun d : D => Sum.inl (n,d,i)),card_image_le.trans (card_univ.le),?_⟩
    rintro (⟨c,d,a⟩|u) h e
    · change n ∈ ({c} : Finset C) at h
      obtain rfl := mem_singleton.mp h
      change a = i at e
      exact mem_image.mpr ⟨d,mem_univ _,by rw [e]⟩
    · exact u.elim

def allowance (v : ℕ) := 2^(8*v-3)
def raisedValue (B v s : ℕ) := (2^(16*v)-2*2^(8*v))*((2^(16*v))^B)*s

theorem coverage {S T N I : Type} [Fintype S] [Fintype T] [Fintype N] [Fintype I]
    {k cost t : ℕ} (p : Directory S C T N) (b : Roster C R Unit) (g : Quota C)
    (m : Marking R N I k cost) (ne : Nonempty (Record (p.data b g m)))
    (ts : 1 ≤ t) (es : 69360 ≤ e)
    (small : Fintype.card S ≤ 2^t) (units : Fintype.card C = 2^t)
    (rows : Fintype.card R ≤ 2^t) (tiles : Fintype.card T ≤ 2^(3*t))
    (names : Fintype.card N ≤ 2^(3*t)) (mesh : Fintype.card I ≤ 2^t) :
    Nonempty (Check C (Record (p.data b g m)) Record.active (toll t) (((2^t)^6)^e)) := by
  have B : 2^t ≤ ((2:ℕ)^t)^6 := by rw [←pow_mul]; exact mono (by omega)
  have a : Fintype.card T * Fintype.card I ≤ ((2:ℕ)^t)^6 :=
    (Nat.mul_le_mul tiles mesh).trans (by rw [←pow_add,←pow_mul]; exact mono (by omega))
  have bnd : Fintype.card N * Fintype.card I + 1 ≤ ((2:ℕ)^t)^6 := by
    have d := Nat.mul_le_mul names mesh
    exact (plus _ _ (d.trans_eq (pow_add _ _ _).symm) (Nat.one_le_pow _ _ (by positivity))).trans
      (by rw [←pow_mul]; exact mono (by omega))
  have check := test_at (τ := t) le_rfl es
  exact check _ _ _ _ _ _ ne ((show 2 ≤ 2^t by simpa using mono ts).trans B)
    (small.trans B) (units.le.trans B) (rows.trans B)
    (by simpa only [Fintype.card_prod] using a) (by simpa only [Fintype.card_option,Fintype.card_prod] using bnd)

end Slots
end
end

-- SharpLimit
section
open Finset
open scoped Classical
noncomputable section
namespace Slots
open Nested.Numbers

variable {B v τ q r : ℕ}

def meshBits (B v : ℕ) := (200*B+100)*v
def capacity (B v τ : ℕ) := 2^(τ-1500*(B+1)*v)
def extraLoss (v τ : ℕ) := 2^(τ-1000*v^2)
def outRows (v τ : ℕ) := 2^(τ-10*v)

structure Limits (B v τ : ℕ) : Prop where
  low : 1 ≤ τ
  span : 2*radius B v + v + 10 ≤ τ
  width : 32 ≤ 2^(meshBits B v)
  fits : meshBits B v ≤ τ
  grant : 2*omissions B v τ < 2^τ
  small : 2*extraLoss v τ ≤ omissions B v τ
  bound : 2*omissions B v τ + 2^v * (2^(τ-radius B v) + 2*omissions B v τ) ≤ capacity B v τ
  medium : capacity B v τ < 2^(3*τ)
  seat : 2*(3*τ)*capacity B v τ*(2^(meshBits B v))^4*(1000*(3*τ)) ≤ outRows v τ
  mark : 2*((3*τ)*(500*(3*τ))) ≤ allowance v

theorem limits (big : 1000000000*(B+1) ≤ v) (many : 10000*v^2 ≤ τ) (upper : τ ≤ 2^v) :
    Limits B v τ := by
  have large : 100 ≤ v := by omega
  have pos : v ≤ v^2 := by nlinarith
  have small := Nat.mul_le_mul_right v big
  have lower : v ≤ (B+1)*v := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have span : 2*radius B v + v + 10 ≤ τ := by unfold radius; nlinarith
  have room : radius B v ≤ v^2 := by unfold radius; nlinarith
  have high : 100*v ≤ radius B v := by unfold radius; nlinarith
  have pay : 1500*(B+1)*v + 4*(meshBits B v) + 50*v ≤ radius B v := by
    unfold meshBits radius
    nlinarith
  have low : 100*v ≤ meshBits B v := Nat.mul_le_mul_right _ (by omega)
  refine ⟨by omega,span,?_,by omega,?_,?_,?_,?_,?_,?_⟩
  · exact mono (a := 5) (by omega)
  · unfold omissions
    rw [Nat.mul_comm,←pow_succ]
    exact strict (by omega)
  · unfold extraLoss omissions
    rw [Nat.mul_comm,←pow_succ]
    exact mono (by omega)
  · let d := τ-radius B v/2
    have le : 1500*(B+1)*v+10*v ≤ radius B v/2 := by
      apply (Nat.le_div_iff_mul_le (by decide)).mpr
      unfold radius
      nlinarith
    have a : 2*omissions B v τ ≤ 2^(d+1) := by
      rw [pow_succ,Nat.mul_comm 2]
      exact le_rfl
    have b := plus _ _ (mono (show τ-radius B v ≤ d+1 by unfold d; omega)) a
    have c := Nat.mul_le_mul_left (2^v) b
    rw [←pow_add] at c
    refine (plus _ _ (a.trans (mono (by omega))) c).trans (mono ?_)
    unfold d
    omega
  · exact strict (by omega)
  · have use : 4*meshBits B v + 20*v ≤ 1500*(B+1)*v := by unfold meshBits; nlinarith
    have h : 1500*(B+1)*v ≤ τ := by omega
    calc
      _ ≤ (2^3*2^v)*capacity B v τ*(2^(meshBits B v))^4*(2^12*2^v) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) (by omega)
      _ ≤ _ := by
        unfold capacity outRows
        rw [←pow_mul,←pow_add,←pow_add,←pow_add,←pow_add,←pow_add]
        exact mono (by omega)
  · calc
      _ ≤ 2^14 * (2^v)^2 := by nlinarith [Nat.pow_le_pow_left upper 2]
      _ ≤ _ := by
        rw [←pow_mul,←pow_add]
        exact mono (by omega)

end Slots
end
end

-- SampleLow
section
/-!
## Fixed-list erasures for abstract slots

Erase whole permanent slots at the current block rate. Exterior
erasures act on individual vertices, once for each physical label.
-/

open MaximumTransversals.Prob MaximumTransversals.Shuffles Finset
open scoped Classical
noncomputable section
namespace Slots

variable {A P X Y : Type} {col : A → Y} {ty : X → Y} {s L k : ℕ}

def tag (ty : X → Y) : P ⊕ X → Option Y
  | .inl _ => none
  | .inr x => some (ty x)

theorem split_shuffle {S C : Type} (π : S → C → group (tag (P := P) ty)) :
    ∃ (f : S → C → Equiv.Perm P) (g : S → C → Equiv.Perm X),
      (∀ s c p, (π s c).val (.inl p) = .inl (f s c p)) ∧
      (∀ s c x, (π s c).val (.inr x) = .inr (g s c x)) ∧
      ∀ s c x, ty (g s c x) = ty x := by
  have first (s) (c) (p) : ∃ q, (π s c).val (.inl p) = .inl q := by
    have eq := (π s c).property (.inl p)
    cases h : (π s c).val (.inl p) with
    | inl q => exact ⟨q,rfl⟩
    | inr x => rw [h] at eq; contradiction
  have second (s) (c) (x) : ∃ y, (π s c).val (.inr x) = .inr y := by
    have eq := (π s c).property (.inr x)
    cases h : (π s c).val (.inr x) with
    | inl q => rw [h] at eq; contradiction
    | inr y => exact ⟨y,rfl⟩
  choose core h using first
  choose ext m using second
  have ci : ∀ s c, Function.Bijective (core s c) := by
    intro s c
    constructor
    · intro p q eq
      exact Sum.inl.inj ((π s c).val.injective (by rw [h,h,eq]))
    · intro p
      obtain ⟨(q|x),e⟩ := (π s c).val.surjective (.inl p)
      · rw [h] at e
        exact ⟨q,Sum.inl.inj e⟩
      · rw [m] at e; contradiction
  have xi : ∀ s c, Function.Bijective (ext s c) := by
    intro s c
    constructor
    · intro x y eq
      exact Sum.inr.inj ((π s c).val.injective (by rw [m,m,eq]))
    · intro x
      obtain ⟨(p|y),e⟩ := (π s c).val.surjective (.inr x)
      · rw [h] at e; contradiction
      · rw [m] at e
        exact ⟨y,Sum.inr.inj e⟩
  refine ⟨fun s c => Equiv.ofBijective _ (ci s c),fun s c => Equiv.ofBijective _ (xi s c),h,m,?_⟩
  · intro s c x
    have eq := (π s c).property (.inr x)
    rw [m] at eq
    exact Option.some.inj eq

def ListSize (v y : ℕ) (P : Type) {X Y : Type}
    [Fintype P] [Fintype X] [DecidableEq Y] (ty : X → Y) : Prop :=
  ∀ j, 2^(y-4*v) ≤ (fibre (tag (P := P) ty) j).card

def exRate (B v₀ i : ℕ) : ℝ := t (2*B) v₀ i

def slotRatio (B v₀ : ℕ) : ℝ := ratio (2*B) v₀

theorem slotRatio_pos (B v₀ : ℕ) : 0 < slotRatio B v₀ := ratio_pos _ _

def rates (p t : ℝ) : Option Y → ℝ
  | none => p
  | some _ => t

def Low [Fintype (P ⊕ X)] [DecidableEq (P ⊕ X)] [DecidableEq Y]
    (ty : X → Y) (pass : Finset (P ⊕ X) → Prop) (p t : ℝ) (e : ℕ) : Prop :=
  chance (fun π => ¬pass (sample (tag ty) (rates p t) π)) ≤ risk e

variable [Fintype A] [Fintype P]

def Frame.Low (F : Frame A Y P X col ty s L k) (B v₀ i v y Z : ℕ) : Prop :=
  ∃ (r : Fintype (P ⊕ X)) (d : DecidableEq (P ⊕ X)) (e : DecidableEq Y),
    @Slots.Low P X Y r d e ty F.success
      (p B v) (exRate B v₀ i) (score y Z)

theorem Frame.low_iff {d : DecidableEq (P ⊕ X)} {e : DecidableEq Y}
    {r : Fintype (P ⊕ X)} {F : Frame A Y P X col ty s L k} {B v₀ i v y Z : ℕ} :
    F.Low B v₀ i v y Z ↔
      @Slots.Low P X Y r d e ty F.success
        (p B v) (exRate B v₀ i) (score y Z) := by
  constructor
  · rintro ⟨r₀,d₀,e₀,h⟩
    cases Subsingleton.elim r₀ r
    cases Subsingleton.elim d₀ d
    cases Subsingleton.elim e₀ e
    exact h
  · exact fun h => ⟨r,d,e,h⟩

end Slots
end
end

-- SamplePresent
section
/-!
## Physical and unit erasure patterns
-/
open Finset ShortClauses
open scoped Classical
noncomputable section
namespace Slots

variable {S C K Y W D A X Z : Type}

abbrev Up (V : C → Prop) (D A Z : Type) :=
  ({c // ¬V c} × D) ⊕ (({c // V c} × D × A × Label) ⊕ Z)

section Check
variable [Fintype A]

def labelLoss (V : C → Prop) (E : Finset (Up V D A Z)) (c : {c // V c})
    (d : D) (l : Label) : Finset A :=
  univ.filter fun a => Sum.inr (Sum.inl (c,d,a,l)) ∈ E

@[simp] theorem mem_labelLoss {V : C → Prop} {E : Finset (Up V D A Z)}
    {c : {c // V c}} {d : D} {l : Label} {a : A} :
    a ∈ labelLoss V E c d l ↔ Sum.inr (Sum.inl (c,d,a,l)) ∈ E :=
  mem_filter.trans (and_iff_right (mem_univ _))

variable [Fintype C] [Fintype D] [Fintype Z]

def promotedLoss (V : C → Prop) (bad : Finset A → Prop) (E : Finset (Up V D A Z)) :
    Finset ((C × D) ⊕ Z) :=
  univ.filter fun j => match j with
    | .inl (c,d) => if h : V c then ∃ l, bad (labelLoss V E ⟨c,h⟩ d l)
                    else Sum.inl (⟨c,h⟩,d) ∈ E
    | .inr z => Sum.inr (Sum.inr z) ∈ E

variable {V : C → Prop} {bad : Finset A → Prop} {E : Finset (Up V D A Z)}

@[simp] theorem mem_promoted_plain (c : {c // ¬V c}) (d : D) :
    Sum.inl (c.val,d) ∈ promotedLoss V bad E ↔ Sum.inl (c,d) ∈ E := by
  simp [promotedLoss,c.property]

@[simp] theorem mem_promoted_sender (c : {c // V c}) (d : D) :
    Sum.inl (c.val,d) ∈ promotedLoss V bad E ↔ ∃ l, bad (labelLoss V E c d l) := by
  simp [promotedLoss,c.property]

@[simp] theorem mem_promoted_wing {z : Z} :
    Sum.inr z ∈ promotedLoss V bad E ↔ Sum.inr (Sum.inr z) ∈ E := by
  simp [promotedLoss]

end Check

section Losses
open MaximumTransversals.Shuffles
variable {G : Geo S C K Y} {V : C → Prop} {s : C → ℕ} {ty : X → Y}
    {t L price h : ℕ} (B : Outer G ty W D A V s t L price h)
    [Fintype D] [Fintype X]

def presented (E : Finset ((C × D) ⊕ (K × X))) (w : W) (c : C) : Finset (D ⊕ X) :=
  univ.filter fun j => match j with
    | .inl d => Sum.inl (c,d) ∈ E
    | .inr x => let z := G.lift (B.schedule w) (ty x) c
                Sum.inr (z,x) ∈ E ∨ ∃ i, B.active w i ∧ B.marks i (.inr (z,x))

variable {B} {E : Finset ((C × D) ⊕ (K × X))} {w : W} {c : C}

@[simp] theorem mem_presented_core {d : D} :
    Sum.inl d ∈ presented B E w c ↔ Sum.inl (c,d) ∈ E := by
  simp [presented]

@[simp] theorem mem_presented_wing {x : X} :
    Sum.inr x ∈ presented B E w c ↔ Sum.inr (G.lift (B.schedule w) (ty x) c,x) ∈ E ∨
      ∃ i, B.active w i ∧ B.marks i (.inr (G.lift (B.schedule w) (ty x) c,x)) := by
  simp [presented]

variable (B)
def Outer.thin [DecidableEq Y] (J : ℕ) : Prop :=
  ∀ w, B.fit w → ∀ c ∈ B.kept w, ∀ y, ((fibre ty y).filter
    fun x => ∃ i, B.active w i ∧ B.marks i (.inr (G.lift (B.schedule w) (ty x) c,x))).card * J ≤
      (fibre ty y).card

end Losses

end Slots
end
end

-- SharpMenu
section
open Finset
open scoped Classical
noncomputable section
namespace Slots

variable {S C K Y W D A X : Type}
    {G : Geo S C K Y} {V : C → Prop} {s : C → ℕ} {ty : X → Y}
    {t L price h : ℕ} (O : Outer G ty W D A V s t L price h)
    [Fintype D] [Fintype X]

def Outer.menu (m : ℕ) : Prop :=
  ∀ E z c, ∃ U : Finset (Finset (D ⊕ X)), U.card ≤ 2^m ∧
    ∀ w, O.fit w → O.schedule w = z → c ∈ O.kept w → presented O E w c ∈ U

end Slots
end
end

-- SlotNames
section
open Finset
open scoped Classical
noncomputable section
namespace Slots

abbrev Tile (C Y K : Type) := C ⊕ Y × K
abbrev Name (C Y L K : Type) := C ⊕ Y × (L ⊕ K)

variable {C S Y K L : Type} [Fintype C] [Fintype Y] [Fintype L]
    {d : ℕ} {G : Geo S C K Y} (P : Packing G L d)

namespace Packing

def labels : Tile C Y K → Finset (Name C Y L K)
  | .inl c => {.inl c}
  | .inr (y,k) => {.inr (y,.inl (P.loc k)), .inr (y,.inr k)}

def tickets (s : S) (D : Finset C) : Finset (Name C Y L K) :=
  D.image Sum.inl ∪ univ.biUnion fun i =>
    ((univ.filter fun y => ¬P.used s i y).image fun y => Sum.inr (i,Sum.inl y)) ∪
    (D.image fun c => Sum.inr (i,Sum.inr (G.lift s i c)))

omit [Fintype C] in
theorem ticket_bound (s : S) (D : Finset C) :
    (P.tickets s D).card ≤ D.card + Fintype.card Y * (Fintype.card L + D.card) := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add card_image_le
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ : Y, (Fintype.card L + D.card) := sum_le_sum fun _ _ =>
      (card_union_le _ _).trans (Nat.add_le_add
        (card_image_le.trans (card_le_univ _)) card_image_le)
    _ = _ := by simp

def directory : Directory S C (Tile C Y K) (Name C Y L K) where
  holder s c t := t.elim (fun d => c = d) (fun a => G.lift s a.1 c = a.2)
  tags := P.labels
  request s J := P.tickets s (univ \ J)
  sparse := by rintro (c|⟨y,k⟩) <;> simp [labels]
  covers := by
    rintro s J (c|⟨y,k⟩)
    · simp [labels,tickets]
    have eq : (¬P.used s y (P.loc k) ∨ ∃ c ∉ J, G.lift s y c = k) ↔
        ¬∃ c ∈ J, G.lift s y c = k := by
      rw [P.image]
      constructor
      · rintro (none|⟨c,hc,e⟩) ⟨i,hi,f⟩
        · exact none ⟨_,f⟩
        · exact hc ((G.inj s y (f.trans e.symm)) ▸ hi)
      · intro no
        by_cases h : ∃ c, G.lift s y c = k
        · obtain ⟨c,f⟩ := h
          exact .inr ⟨c,fun a => no ⟨c,a,f⟩,f⟩
        exact .inl h
    simpa [labels,tickets] using eq

end Packing
end Slots
end
end

-- SampleSplit
section
/-! Split each exterior list by assigning a different pair of coordinates
to every member, then use the first as the piece index. -/

open Finset MaximumTransversals.Shuffles
open scoped Classical
noncomputable section
namespace Slots

variable {X Y : Type} [Fintype X] [DecidableEq Y]

theorem cut (ty : X → Y) {m : ℕ} (hm : 0 < m)
    (wide : ∀ y, m ≤ (fibre ty y).card) :
    ∃ split : X → Fin m, ∀ (y : Y) (F : Finset (Fin m)),
      ((fibre ty y).filter fun x => split x ∈ F).card * m ≤
        (fibre ty y).card * (2 * F.card) := by
  let n (y : Y) := (fibre ty y).card
  let k (y : Y) := n y / m + 1
  have room (y : Y) : Nonempty (↥(fibre ty y) ↪ Fin m × Fin (k y)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe]
    exact (Nat.lt_mul_div_succ _ hm).le
  let f y := Classical.choice (room y)
  let split (x : X) := (f (ty x) ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩).1
  have eq (y : Y) (x : X) (h : x ∈ fibre ty y) : (f y ⟨x,h⟩).1 = split x := by
    obtain rfl := (mem_filter.mp h).2
    rfl
  refine ⟨split,?_⟩
  intro y F
  let E := (fibre ty y).filter fun x => split x ∈ F
  let g : E → ↥(F ×ˢ (univ : Finset (Fin (k y)))) := fun x =>
    ⟨f y ⟨x.1,(mem_filter.mp x.2).1⟩,mem_product.mpr ⟨by
      rw [eq]; exact (mem_filter.mp x.2).2,mem_univ _⟩⟩
  have inj : Function.Injective g := fun x z h =>
    Subtype.ext (congrArg (fun a : ↥(fibre ty y) => a.val) ((f y).injective (congrArg Subtype.val h)))
  have count := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe,Fintype.card_coe,card_product,card_univ,Fintype.card_fin] at count
  apply (Nat.mul_le_mul_right m count).trans
  have bound : k y * m ≤ 2 * n y := by
    rw [show k y = n y / m + 1 from rfl,add_mul,one_mul,two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (wide y)
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left F.card bound).trans
  unfold n
  exact le_of_eq (by ring)

theorem split_lists (ty : X → Y) {B v τ : ℕ} (big : 1 ≤ v) (high : τ ≤ 2^(v/10000))
    (wide : ∀ y, 2^((200*B+100)*v) ≤ (fibre ty y).card) :
    ∃ split : X → Fin (2^((200*B+100)*v)), ∀ (y : Y) (F : Finset (Fin (2^((200*B+100)*v)))),
      F.card ≤ 2*((3*τ)*(500*(3*τ))) →
        ((fibre ty y).filter fun x => split x ∈ F).card * 2^((200*B+4)*v) ≤
          (fibre ty y).card := by
  obtain ⟨split,law⟩ := cut ty (by positivity) wide
  refine ⟨split,fun y F h => ?_⟩
  have bound : 2*F.card ≤ 2^(96*v) := by
    calc
      _ ≤ 2*(2*((3*τ)*(500*(3*τ)))) := Nat.mul_le_mul_left _ h
      _ ≤ 2^15 * τ^2 := by nlinarith
      _ ≤ 2^15 * (2^(v/10000))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high _)
      _ ≤ _ := by
        rw [← pow_mul,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(96*v) by positivity)
  rw [mul_assoc, ← pow_add,show (200*B+4)*v+96*v = (200*B+100)*v by ring]
  exact (law y F).trans (Nat.mul_le_mul_left _ bound)

end Slots
end
end

-- SlotWire
section
open Finset
open scoped Classical
noncomputable section
namespace Slots.Packing

variable {S C K Y L D A X I : Type} [Fintype C] [Fintype Y] [Fintype L]
    [Fintype D] [Fintype A] [Fintype X] [Fintype K] {d : ℕ}
    {G : Geo S C K Y} (P : Packing G L d) (ty : X → Y) (spl : X → I) (addr : A ↪ I)
    (pay : d*Fintype.card X ≤ Fintype.card D)

def wire (pay : d*Fintype.card X ≤ Fintype.card D) (dp : 0 < d) :
    Mapper P.directory D A (K × X) I (Fintype.card D) where
  tile z := z.elim (fun p => .inl p.1) (fun p => .inr (ty p.2,p.1))
  piece z := z.elim (fun p => addr p.2.2) (fun p => spl p.2)
  root := Sum.inl
  addr := addr
  core _ _ _ := rfl
  place _ _ _ := rfl
  fixed _ _ _ := Iff.rfl
  size := by
    rintro (c|⟨y,l|k⟩) i
    · let E := (univ : Finset D) ×ˢ (univ.filter fun a : A => addr a = i)
      have uniq : (univ.filter fun a : A => addr a = i).card ≤ 1 := by
        apply card_le_one.mpr
        exact fun _ ha _ hb => addr.injective ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      refine ⟨E.image (fun z : D × A => Sum.inl (c,z)),card_image_le.trans ?_,?_⟩
      · unfold E
        rw [card_product,card_univ]
        simpa using Nat.mul_le_mul_left (Fintype.card D) uniq
      · rintro (⟨u,j,a⟩|⟨k,x⟩) h eq
        · simp [directory,labels] at h
          subst u
          exact mem_image.mpr ⟨(j,a),mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,eq⟩⟩,rfl⟩
        · simp [directory,labels] at h
    · obtain ⟨F,small,cover⟩ := P.cap l
      refine ⟨(F ×ˢ (univ : Finset X)).image Sum.inr,card_image_le.trans ?_,?_⟩
      · rw [card_product,card_univ]
        exact (Nat.mul_le_mul_right _ small).trans pay
      · rintro (⟨u,j,a⟩|⟨k,x⟩) h eq
        · simp [directory,labels] at h
        · simp [directory,labels] at h
          exact mem_image.mpr ⟨(k,x),mem_product.mpr ⟨cover _ h.2.symm,mem_univ _⟩,rfl⟩
    · refine ⟨univ.image (fun x : X => Sum.inr (k,x)),card_image_le.trans ?_,?_⟩
      · rw [card_univ]
        exact (Nat.le_mul_of_pos_left _ dp).trans pay
      · rintro (⟨u,j,a⟩|⟨i,x⟩) h eq
        · simp [directory,labels] at h
        · simp [directory,labels] at h
          exact mem_image.mpr ⟨x,mem_univ _,by rw [h.2]⟩

end Slots.Packing
end
end

-- SlotRise
section
open Finset ShortClauses
open scoped Classical
noncomputable section
namespace Slots
open Nested Numbers

variable {C D A R : Type} [Fintype C] [Fintype D] [Fintype A] [Fintype R]
variable {s L v e B : ℕ}

theorem roster (C R : Type) [Fintype C] [Fintype R] (le : Fintype.card R ≤ Fintype.card C) :
    ∃ b : Roster C R Unit, (univ.filter b.sender).card = Fintype.card R := by
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (α := R × Unit) (β := C) (by simpa using le)
  exact ⟨⟨i⟩,by rw [Roster.count]; simp⟩

theorem inside (large : 20 ≤ v) (es : 69360 ≤ e)
    (sp : 0 < s) (lp : 10000000*v^2 ≤ L)
    (wide : 32 ≤ Fintype.card A) (small : Fintype.card A ≤ 2^v)
    (units : Fintype.card C = 2^(16*v)) (cores : Fintype.card D = (2^(16*v))^B)
    (rows : Fintype.card R = 2^(15*v)) :
    ∃ (W : Type) (V : C → Prop)
      (P : Inner C W D A V s L (raisedValue B v s) (allowance v) (Fintype.card D)),
      (univ.filter V).card = 2^(15*v) ∧
      ∀ j, Nonempty (Check C W (P.plan j).active (toll (16*v)) (((2^(16*v))^6)^e)) := by
  let _ : Nonempty D := Fintype.card_pos_iff.mp (by rw [cores]; positivity)
  let H := 2^(8*v)
  have hp : 0 < H := by unfold H; positivity
  have two : 2*H = 2^(8*v+1) := by unfold H; rw [pow_succ,Nat.mul_comm 2]
  have grant : 2*H < Fintype.card C := by rw [units,two]; exact strict (by omega)
  have many : H+1 ≤ Fintype.card R := by
    refine le_trans (show H+1 ≤ 2*H by omega) ?_
    rw [rows,two]
    exact mono (by omega)
  have few : Fintype.card R ≤ Fintype.card C := by rw [rows,units]; exact mono (by omega)
  obtain ⟨b,count⟩ := roster C R few
  obtain ⟨I,inside,size⟩ := exists_subset_card_eq (many.trans_eq count.symm)
  let g : Quota C := ⟨I,H,by omega,by omega⟩
  have high : g.high = 1 := by simp [Quota.high,g,size]
  have first : ∀ c ∈ g.group, b.sender c := fun _ h => (mem_filter.mp (inside h)).2
  obtain ⟨m⟩ := have_marking R C A (16*v) (2*H) (by omega) (by omega)
    (by omega) units.le wide (by rw [rows]; exact rise_room large small)
  let p := dirIn C
  let M := mapIn C D A
  have room : 2*(16*v*(500*(16*v))) ≤ L := by nlinarith
  let W := Record (p.data b g m)
  have rem (E : Finset C) (h : E.card ≤ 3*allowance v) :
      ∃ w : W, p.light b g m w ∧ ∀ c ∈ E, c ∉ w.kept := by
    have le : 3*allowance v ≤ H := by
      have ha : H = 2^(8*v-3)*2^3 := by unfold H; rw [←pow_add,Nat.sub_add_cancel (by omega)]
      unfold allowance
      omega
    obtain ⟨J,gJ,avoid⟩ := g.pad E (h.trans le)
    have ok : (p.request () J).card ≤ 2*H := by
      change (univ \ J).card ≤ 2*g.h
      rw [card_sdiff_of_subset (subset_univ _),card_univ]
      have := g.size gJ
      omega
    obtain ⟨w,_,eq,light⟩ := p.provide b g m () J gJ le_rfl ok
    exact ⟨w,light,eq.symm ▸ avoid⟩
  let P : Inner C W D A b.sender s L (raisedValue B v s) (allowance v) (Fintype.card D) := {
    branch := g.branch
    plain := fun j c h d => g.regular _ first j c d h
    plan := fun j => M.make p b g m _ (by
      intro J a
      rw [g.raised high s sp j J a,units,cores]
      rfl) (fun _ => True) room
    remove := by
      intro j E h
      obtain ⟨w,light,avoid⟩ := rem E h
      exact ⟨w,⟨light,trivial⟩,avoid⟩
  }
  obtain ⟨w,_⟩ := rem ∅ (by simp)
  have bound : Fintype.card C ≤ 2^(3*(16*v)) := units.le.trans (mono (by omega))
  exact ⟨W,b.sender,P,count.trans rows,fun _ => coverage p b g m ⟨w⟩ (by omega) es
    (by rw [Fintype.card_unit]; exact Nat.one_le_pow _ _ (by decide)) units (few.trans_eq units) bound bound (small.trans (mono (by omega)))⟩

end Slots
end
end

-- SharpOutside
section
open Finset ShortClauses
open scoped Classical
noncomputable section
namespace Slots
open Nested Numbers MaximumTransversals.Shuffles

variable {S C K Y L D A X I R : Type} [Fintype S] [Fintype C] [Fintype Y] [Fintype L]
    [Fintype D] [Fintype A] [Fintype X] [Fintype K] [Fintype I] [DecidableEq I] [Fintype R]
    [DecidableEq Y] [Nonempty S] {d : ℕ} {G : Geo S C K Y} (P : Packing G L d) (ty : X → Y)
    (spl : X → I) (addr : A ↪ I) (b : Roster C R Unit) (g : Quota C)
    {t e k cost M h J target : ℕ} (m : Marking R (Name C Y L K) I k cost)

include P addr m in
theorem outside (s : C → ℕ) (tot : ∀ F, g.admissible F → (∑ c ∈ F, s c) = target)
    (pay : d*Fintype.card X ≤ Fintype.card D) (dp : 0 < d)
    (fits : 2*cost ≤ M) (small : 2*h ≤ g.h)
    (few : ∀ z, 4*(univ.filter fun c => ¬G.allowed z c).card ≤ g.h)
    (requests : 2*g.h + Fintype.card Y * (Fintype.card L + 2*g.h) ≤ k)
    (split : ∀ y, ∀ F : Finset I, F.card ≤ 2*cost →
        ((fibre ty y).filter fun x => spl x ∈ F).card * J ≤ (fibre ty y).card)
    (ts : 1 ≤ t) (es : 69360 ≤ e)
    (sch : Fintype.card S ≤ 2^t) (units : Fintype.card C = 2^t)
    (rows : Fintype.card R ≤ 2^t) (tiles : Fintype.card (Tile C Y K) ≤ 2^(3*t))
    (names : Fintype.card (Name C Y L K) ≤ 2^(3*t)) (mesh : Fintype.card I ≤ 2^t) :
    ∃ (W : Type) (O : Outer G ty W D A b.sender s target M (Fintype.card D) h),
      O.menu (Fintype.card Y * Fintype.card I) ∧ O.thin J ∧ Nonempty (Check C W O.active (toll t) (((2^t)^6)^e)) := by
  let p := P.directory
  let H := P.wire ty spl addr pay dp
  let W := Record (p.data b g m)
  let extra (w : W) := ∀ c ∈ w.kept, G.allowed w.schedule c
  let a := H.make p b g m s tot extra fits
  have rem (z : S) (E : Finset C) (hE : E.card ≤ h) :
      ∃ w, a.fit w ∧ w.schedule = z ∧ ∀ c ∈ E, c ∉ a.kept w := by
    let B := univ.filter fun c => ¬G.allowed z c
    have le : (E ∪ B).card ≤ g.h := by
      have : 4*B.card ≤ g.h := few z
      exact (card_union_le _ _).trans (by omega)
    obtain ⟨F,ok,avoid⟩ := g.pad _ le
    have size : (p.request z F).card ≤ k := by
      refine (P.ticket_bound z (univ \ F)).trans ?_
      rw [card_sdiff_of_subset (subset_univ _),card_univ,
        show Fintype.card C - F.card = 2*g.h by have := g.size ok; omega]
      exact requests
    obtain ⟨w,zw,kw,light⟩ := p.provide b g m z F ok (by omega) size
    refine ⟨w,⟨light,?_⟩,zw,?_⟩
    · unfold extra
      rw [zw,kw]
      exact fun c hc => Classical.byContradiction fun h => avoid c
        (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)) hc
    · change ∀ c ∈ E, c ∉ w.kept
      rw [kw]
      exact fun c hc => avoid c (mem_union_left _ hc)
  let O : Outer G ty W D A b.sender s target M (Fintype.card D) h := {
    toPlan := a
    schedule := Record.schedule
    allowed := fun _ h => h.2
    coverX := fun w k x unused => H.blocked p b g m w (.inr (k,x)) unused
    remove := rem
  }
  obtain ⟨w,_⟩ := rem (Classical.arbitrary _) ∅ (by simp)
  refine ⟨W,O,?_,?_,coverage p b g m ⟨w⟩ ts es sch units rows tiles names mesh⟩
  · intro E z c
    let choose (F : Finset (Y × I)) : Finset (D ⊕ X) := univ.filter fun j =>
      match j with
      | .inl r => Sum.inl (c,r) ∈ E
      | .inr x => Sum.inr (G.lift z (ty x) c,x) ∈ E ∨ (ty x,spl x) ∈ F
    refine ⟨univ.image choose,card_image_le.trans ?_,?_⟩
    · rw [card_univ,Fintype.card_finset,Fintype.card_prod]
    intro u _ eq _
    let F : Finset (Y × I) := univ.filter fun r =>
      ∃ i, O.active u i ∧ p.mask b m i (.inr (r.1,G.lift z r.1 c)) r.2
    refine mem_image.mpr ⟨F,mem_univ _,?_⟩
    ext j
    cases j with
    | inl r => simp [choose]
    | inr x =>
      simp only [choose,mem_filter,mem_univ,true_and,F,mem_presented_wing,eq]
      rfl
  intro u fit c hc y
  let z := G.lift u.schedule y c
  obtain ⟨F,sz,cov⟩ := fit.1 (.inr (y,z)) ⟨c,hc,rfl⟩
  have hs : ((fibre ty y).filter fun x => ∃ i, O.active u i ∧
        O.marks i (.inr (G.lift (O.schedule u) (ty x) c,x))) ⊆
        ((fibre ty y).filter fun x => spl x ∈ F) := by
    intro x hx
    simp only [mem_filter] at hx ⊢
    obtain ⟨mem,i,act,hit⟩ := hx
    have eq : ty x = y := (mem_filter.mp mem).2
    refine ⟨mem,cov i act _ ?_⟩
    unfold z
    rw [←eq]
    exact hit
  have res := le_trans (Nat.mul_le_mul_right J (card_le_card hs)) (split y F sz)
  convert res using 1
  congr 2
  ext
  simp only [mem_filter]

end Slots
end
end

-- SharpBoth
section
open Finset ShortClauses
open scoped Classical
noncomputable section
namespace Slots
open Nested Numbers MaximumTransversals.Shuffles

variable {S C K Y L D A X R : Type} [Fintype S] [Fintype C] [Fintype Y] [Fintype L]
    [Fintype D] [Fintype A] [Fintype X] [Fintype K] [Fintype R]
    [DecidableEq Y] [Nonempty S] {G : Geo S C K Y}
    {B v τ e : ℕ}

omit [DecidableEq Y] in
theorem out_names (span : 2*radius B v + v + 10 ≤ τ)
    (q : Fintype.card Y ≤ 2^v) (units : Fintype.card C = 2^τ)
    (places : Fintype.card L = 2^(τ-radius B v))
    (endpoints : Fintype.card K = 2^(τ+2*radius B v)) :
    Fintype.card (Tile C Y K) ≤ 2^(3*τ) ∧ Fintype.card (Name C Y L K) ≤ 2^(3*τ) := by
  simp only [Tile,Name,Fintype.card_sum,Fintype.card_prod,units,places,endpoints]
  have low : 2^(τ-radius B v) ≤ (2:ℕ)^(τ+2*radius B v) := mono (by omega)
  have both := plus _ _ low (le_refl _)
  have prod := Nat.mul_le_mul q both
  rw [←pow_add] at prod
  have sm := plus _ _ (mono (show τ ≤ v + (τ+2*radius B v+1) by omega)) prod
  have h := sm.trans (mono (show v+(τ+2*radius B v+1)+1 ≤ 3*τ by omega))
  exact ⟨le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) _) h,h⟩

theorem both (P : Packing G L (2^(3*radius B v))) (ty : X → Y) (k : ℕ)
    (big : 1000000000*(B+1) ≤ v) (many : 10000*v^2 ≤ τ) (upper : τ ≤ 2^(v/10000))
    (es : 69360 ≤ e) (q : Fintype.card Y ≤ 2^v) (a : Fintype.card A ≤ 2^(20*(B+1)*v))
    (wide : ∀ y, 2^((200*B+100)*v) ≤ (fibre ty y).card)
    (pay : 2^(3*radius B v) * Fintype.card X ≤ Fintype.card D)
    (sch : Fintype.card S ≤ 2^τ) (units : Fintype.card C = 2^τ)
    (places : Fintype.card L = 2^(τ-radius B v))
    (endpoints : Fintype.card K = 2^(τ+2*radius B v))
    (rows : Fintype.card R = outRows v τ)
    (few : ∀ z, 4*(univ.filter fun c => ¬G.allowed z c).card ≤ omissions B v τ) :
    ∃ V : C → Prop, (univ.filter V).card = outRows v τ ∧
      ∀ j : Bool, ∃ (W : Type) (which : C → Bool)
        (O : Outer G ty W D A V (fun c => kid B v τ k + (which c).toNat)
          (k+j.toNat) (allowance v) (Fintype.card D) (extraLoss v τ)),
        O.menu (2^((200*B+101)*v)) ∧ O.thin (2^((200*B+4)*v)) ∧
          Nonempty (Check C W O.active (toll τ) (((2^τ)^6)^e)) := by
  have l := limits big many (upper.trans (mono (by omega)))
  obtain ⟨tiles,names⟩ := out_names l.span q units places endpoints
  have bound : Fintype.card R ≤ 2^τ := rows.le.trans (mono (by omega))
  obtain ⟨b,count⟩ := roster C R (bound.trans_eq units.symm)
  obtain ⟨g,eq,total⟩ := Quota.split C (omissions B v τ) k (l.grant.trans_eq units.symm)
  let I := Fin (2^(meshBits B v))
  have card : Fintype.card I = 2^(meshBits B v) := Fintype.card_fin _
  obtain ⟨m⟩ := have_marking R (Name C Y L K) I (3*τ) (capacity B v τ)
    (by have := l.low; omega) (by unfold capacity; positivity) l.medium names (l.width.trans_eq card.symm)
    (by rw [rows,card]; exact l.seat)
  obtain ⟨sp,split⟩ := split_lists ty (by omega) upper wide
  obtain ⟨addr⟩ := Function.Embedding.nonempty_of_card_le (α := A) (β := I)
    (a.trans ((mono (by unfold meshBits; nlinarith)).trans_eq card.symm))
  refine ⟨b.sender,count.trans rows,?_⟩
  intro j
  let which (c : C) := decide (c ∈ (g j).group)
  have sum (F : Finset C) (ok : (g j).admissible F) :
      (∑ c ∈ F, (kid B v τ k + (which c).toNat)) = k+j.toNat := by
    simpa only [units,kid,which] using total j F ok
  have req : 2*(g j).h + Fintype.card Y * (Fintype.card L + 2*(g j).h) ≤ capacity B v τ := by
    rw [eq,places]
    exact (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_right _ q)).trans l.bound
  obtain ⟨W,O,menu,thin,test⟩ := outside (J := 2^((200*B+4)*v)) P ty sp addr b (g j) m _ sum pay (by positivity)
    l.mark (by rw [eq]; exact l.small) (by rw [eq]; exact few) req split l.low es sch units
    bound tiles names (card.le.trans (mono l.fits))
  have cap : Fintype.card Y * Fintype.card I ≤ 2^((200*B+101)*v) := by
    rw [card]
    refine (Nat.mul_le_mul_right _ q).trans ?_
    rw [←pow_add]
    exact mono (by unfold meshBits; nlinarith)
  refine ⟨W,which,O,?_,thin,test⟩
  intro E z c
  obtain ⟨U,sz,cov⟩ := menu E z c
  exact ⟨U,sz.trans (mono cap),cov⟩

end Slots
end
end
