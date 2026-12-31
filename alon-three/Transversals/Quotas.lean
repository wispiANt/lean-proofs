module

public import Transversals.Clauses
public import Transversals.Allocation
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Card

@[expose] public section

-- Rows
section
/-
Quota arithmetic and disjoint rows shared by the two assemblies.
The two targets needed at each scale are consecutive integers.
-/

namespace Nested
open Finset ShortClauses
open scoped Classical
noncomputable section

variable {C R X : Type}

structure Quota (C : Type) [Fintype C] where
  group : Finset C
  h : ℕ
  first : h ≤ group.card
  other : group.card+h ≤ Fintype.card C

namespace Quota
variable [Fintype C] (g : Quota C)

def high := g.group.card - g.h
def low := Fintype.card C - g.group.card - g.h
def admissible (A : Finset C) : Prop :=
  (g.group ∩ A).card = g.high ∧ (A \ g.group).card = g.low

theorem size {A : Finset C} (ha : g.admissible A) :
    A.card + 2*g.h = Fintype.card C := by
  obtain ⟨hl,hr⟩ := ha
  have h := card_inter_add_card_sdiff A g.group
  rw [inter_comm,hl,hr] at h
  have hs := g.first
  have ht := g.other
  unfold high low at h
  omega

theorem pad (D : Finset C) (hD : D.card ≤ g.h) :
    ∃ A : Finset C, g.admissible A ∧ ∀ x ∈ D, x ∉ A := by
  have l : g.high ≤ (g.group \ D).card := by
    unfold high
    exact (Nat.sub_le_sub_left hD _).trans (le_card_sdiff ..)
  have r : g.low ≤ ((univ \ g.group) \ D).card := by
    refine le_trans ?_ (le_card_sdiff ..)
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    exact Nat.sub_le_sub_left hD _
  obtain ⟨I,si,hi⟩ := exists_subset_card_eq l
  obtain ⟨J,sj,hj⟩ := exists_subset_card_eq r
  have eqi : g.group ∩ (I ∪ J) = I := by
    ext x
    simp only [mem_inter,mem_union]
    exact ⟨fun ⟨a,b⟩ => b.resolve_right (fun k => (mem_sdiff.mp (mem_sdiff.mp (sj k)).1).2 a),
      fun k => ⟨(mem_sdiff.mp (si k)).1,.inl k⟩⟩
  have eqj : (I ∪ J) \ g.group = J := by
    ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun ⟨a,b⟩ => a.resolve_left (fun k => b (mem_sdiff.mp (si k)).1),
      fun k => ⟨.inr k,(mem_sdiff.mp (mem_sdiff.mp (sj k)).1).2⟩⟩
  refine ⟨I ∪ J,⟨?_,?_⟩,?_⟩
  · rw [eqi,hi]
  · rw [eqj,hj]
  · intro x hx h
    rcases mem_union.mp h with z|z
    · exact (mem_sdiff.mp (si z)).2 hx
    · exact (mem_sdiff.mp (sj z)).2 hx

end Quota

/-- All senders are in disjoint rows, one sender of each type per row. -/
structure Roster (C R X : Type) where
  e : R × X ↪ C

namespace Roster
variable (b : Roster C R X)

def atUnit (c : C) := Function.partialInv b.e c
def row (c : C) : Option R := (b.atUnit c).map Prod.fst
def sender (c : C) : Prop := ∃ r, b.row c = some r

theorem entry (r : R) (x : X) : b.atUnit (b.e (r,x)) = some (r,x) :=
  Function.partialInv_left b.e.injective _

theorem of_entry {c : C} {p : R × X} (hp : b.atUnit c = some p) :
    b.e p = c := (b.e.injective.isPartialInv _ _).mp hp

theorem owner (r : R) (x : X) : b.row (b.e (r,x)) = some r := by
  simp [row,entry]

theorem of_owner {c : C} {r : R} (h : b.row c = some r) : ∃ x, b.e (r,x) = c := by
  unfold row at h
  obtain ⟨⟨r',x⟩,hp,eq⟩ := Option.map_eq_some_iff.mp h
  change r' = r at eq
  subst r'
  exact ⟨x,b.of_entry hp⟩

def kind [Nonempty X] (c : C) : X :=
  ((b.atUnit c).map Prod.snd).getD (Classical.arbitrary X)

theorem type_at [Nonempty X] (r : R) (x : X) : b.kind (b.e (r,x)) = x := by
  simp [kind,entry]

theorem count [Fintype C] [Fintype R] [Fintype X] :
    (univ.filter b.sender).card = Fintype.card R * Fintype.card X := by
  have eq : univ.filter b.sender = univ.image b.e := by
    ext c
    simp only [mem_filter,mem_univ,true_and,sender,mem_image]
    constructor
    · rintro ⟨r,hr⟩
      obtain ⟨x,hx⟩ := b.of_owner hr
      exact ⟨(r,x),hx⟩
    · rintro ⟨⟨r,x⟩,rfl⟩
      exact ⟨r,b.owner _ _⟩
  rw [eq,card_image_of_injective _ b.e.injective,card_univ,Fintype.card_prod]

def lost [Fintype C] (A : Finset C) : Finset R :=
  (univ \ A).biUnion fun c => (b.row c).toFinset

theorem intact [Fintype C] {A : Finset C} {r : R} (hr : r ∉ b.lost A)
    {c : C} (hc : b.row c = some r) : c ∈ A := by
  by_contra x
  exact hr (mem_biUnion.mpr ⟨c,mem_sdiff.mpr ⟨mem_univ _,x⟩,by simp [hc]⟩)

theorem loss [Fintype C] {g : Quota C} {A : Finset C} (ha : g.admissible A) :
    (b.lost A).card ≤ 2*g.h := by
  refine le_trans card_biUnion_le ?_
  calc
    _ ≤ ∑ _c ∈ univ \ A, 1 := by
      apply sum_le_sum
      intro c _
      cases b.row c <;> simp
    _ = 2*g.h := by
      simp only [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset (subset_univ _),card_univ]
      have := g.size ha
      omega

end Roster
end
end Nested
end

-- PlaceRows
section
/-
Matching requested pieces to the general rows. Only the existence
of one good record per set of omissions needs this matching.
-/

open Finset
open scoped Classical
noncomputable section
namespace Nested

open MaximumTransversals.Peeling
variable {R N P : Type}

structure Marking (R N P : Type) (k cost : ℕ) where
  mark : R → N → Finset P
  assign : ∀ L : Finset R, L.card ≤ k → ∀ X : Finset N, X.card ≤ k →
    ∃ job : R → Option (N × P),
      (∀ r z, job r = some z → z.2 ∈ mark r z.1 ∧ r ∉ L) ∧
      (∀ n ∈ X, ∀ p : P, ∃ r, job r = some (n,p)) ∧
      (∀ n ∉ X, ∃ E : Finset P, E.card ≤ cost ∧ ∀ r z, job r = some z → mark r n ⊆ E)

theorem have_marking (R N P : Type) [Fintype R] [Fintype N] [Fintype P]
    (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (cap : k < 2 ^ m)
    (names : Fintype.card N ≤ 2 ^ m) (wide : 32 ≤ Fintype.card P)
    (room : 2*m*k*(Fintype.card P)^4*(1000*m) ≤ Fintype.card R) :
    Nonempty (Marking R N P k (m*(500*m))) := by
  obtain ⟨M,ok⟩ := sparse_allocation R N P m k hm hk cap names wide room
  refine ⟨M,?_⟩
  intro L l X x
  obtain ⟨U,hu,⟨owner,ho,one⟩,few⟩ := ok L l X x
  let addr : (↥X × P) → R := fun z => owner z.1.val z.2
  have inj : Function.Injective addr := by
    rintro ⟨⟨a,ha⟩,i⟩ ⟨⟨b,hb⟩,j⟩ h
    obtain ⟨rfl,rfl⟩ := one a ha i b hb j h
    rfl
  let job (r : R) := (Function.partialInv addr r).map (fun p => (p.1.val,p.2))
  have sure {r : R} {z : N × P} (h : job r = some z) : r ∈ U ∧ z.2 ∈ M r z.1 := by
    unfold job at h
    obtain ⟨⟨n,p⟩,he,rfl⟩ := Option.map_eq_some_iff.mp h
    have := (inj.isPartialInv _ _).mp he
    subst r
    exact ho n.val n.property p
  refine ⟨job,fun _ _ h => ⟨(sure h).2,(mem_sdiff.mp (hu (sure h).1)).2⟩,?_,?_⟩
  · intro n hn p
    have eq := Function.partialInv_left inj (⟨n,hn⟩,p)
    exact ⟨addr (⟨n,hn⟩,p),by unfold job; rw [eq]; rfl⟩
  · intro n hn
    exact ⟨_,few _ hn,fun r _ hr _ ha => mem_biUnion.mpr ⟨r,(sure hr).1,ha⟩⟩

end Nested
end
end

-- SlotQuotas
section
/-
Only a pair of successive targets is needed on either leg. Inside a
block one altered unit is retained. On descent the two parent versions
may have different quota groups but share all physical counts.
-/

open Finset ShortClauses
open scoped Classical
noncomputable section

namespace Nested.Quota
variable {C D : Type} [Fintype C] (g : Quota C)

theorem weighted {A : Finset C} (h : g.admissible A) (s : C → ℕ)
    (u v : ℕ) (upper : ∀ c ∈ g.group, s c = u) (lower : ∀ c ∉ g.group, s c = v) :
    (∑ c ∈ A, s c) = g.high*u + g.low*v := by
  have eq : A = (g.group ∩ A) ∪ (A \ g.group) := by ext; simp; tauto
  have dis : Disjoint (g.group ∩ A) (A \ g.group) := by
    exact disjoint_left.mpr fun _ x y => (mem_sdiff.mp y).2 (mem_inter.mp x).1
  conv_lhs => rw [eq,sum_union dis]
  rw [sum_congr rfl (fun c q => upper c (mem_inter.mp q).1),
    sum_congr (s₁ := A \ g.group) rfl (fun c q => lower c (mem_sdiff.mp q).2),
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,h.1,h.2]

theorem lengths : g.high + g.low = Fintype.card C - 2*g.h := by
  have := g.first
  have := g.other
  unfold high low
  omega

/-- Remainder split, including the case that all child values must be
the larger one for the parent's second version. -/
theorem split (C : Type) [Fintype C] (h k : ℕ) (room : 2*h < Fintype.card C) :
    ∃ choice : Bool → Quota C, (∀ b, (choice b).h = h) ∧
      ∀ j : Bool, ∀ A, (choice j).admissible A →
        (∑ c ∈ A, (k / (Fintype.card C - 2*h) + (decide (c ∈ (choice j).group)).toNat)) =
        k + j.toNat := by
  let d := Fintype.card C - 2*h
  have hd : 0 < d := Nat.sub_pos_of_lt room
  have small := Nat.mod_lt k hd
  have pick (j : Bool) : ∃ t : Quota C, t.h = h ∧ t.high = k%d + j.toNat := by
    have vv : j.toNat ≤ 1 := by cases j <;> decide
    have bound : h + (k%d + j.toNat) ≤ (univ : Finset C).card := by
      rw [card_univ]
      unfold d at *
      omega
    obtain ⟨I,_,eq⟩ := exists_subset_card_eq bound
    have fit : I.card+h ≤ Fintype.card C := by unfold d at *; omega
    exact ⟨⟨I,h,by omega,fit⟩,rfl,by simp [high,eq]⟩
  choose choice hh high using pick
  refine ⟨choice,hh,?_⟩
  intro j J hJ
  rw [(choice j).weighted hJ _ (k/d+1) (k/d) (fun c h => by simp [d,h])
    (fun c h => by simp [d,h])]
  have l : (choice j).high + (choice j).low = d := by rw [lengths,hh]
  calc
    _ = ((choice j).high+(choice j).low) * (k/d) + (choice j).high := by ring
    _ = k + j.toNat := by rw [l,high,← Nat.add_assoc,Nat.div_add_mod]

def branch [Nonempty D] (j : Bool) (c : C) (d : D) : Bool :=
  if c ∈ g.group ∧ d = Classical.arbitrary D then j else false

theorem regular [Nonempty D] (sender : C → Prop) (h : ∀ c ∈ g.group, sender c) :
    ∀ j c (d : D), ¬sender c → g.branch j c d = false := by
  intro j c d hc
  simp [branch,mt (h c) hc]

theorem raised [Fintype D] [Nonempty D] (one : g.high = 1) (s : ℕ) (large : 0 < s)
    (j : Bool) (A : Finset C) (h : g.admissible A) :
    (∑ c ∈ A, ∑ d : D, (s - (g.branch j c d).toNat)) =
      (Fintype.card C - 2*g.h) * Fintype.card D * s - j.toNat := by
  let T := Fintype.card D*s
  have lower (c : C) (hc : c ∉ g.group) :
      (∑ d : D, (s - (g.branch j c d).toNat)) = T := by
    simp [branch,hc,T]
  have upper (c : C) (hc : c ∈ g.group) :
      (∑ d : D, (s - (g.branch j c d).toNat)) = T - j.toNat := by
    have le (d : D) (_ : d ∈ univ) : (g.branch j c d).toNat ≤ s := by
      cases g.branch j c d <;> simp; omega
    rw [sum_tsub_distrib _ le]
    have eq (d : D) : (g.branch j c d).toNat = if d = Classical.arbitrary D then j.toNat else 0 := by
      unfold branch
      by_cases e : d = Classical.arbitrary D <;> simp [e,hc]
    simp only [eq,sum_ite_eq',mem_univ,↓reduceIte,sum_const,smul_eq_mul,card_univ,T]
  rw [g.weighted h _ _ _ upper lower,←g.lengths,one,Nat.mul_assoc,Nat.add_mul,one_mul,one_mul]
  have ht : 0 < T := Nat.mul_pos Fintype.card_pos large
  have v : j.toNat ≤ 1 := by cases j <;> decide
  unfold T at *
  omega

end Nested.Quota
end
end
