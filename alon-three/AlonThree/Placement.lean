module

public import AlonThree.Frame
public import Transversals.Placement

@[expose] public section

/-!
# Three-color shared placements

Specialize the Bucić–Codex shifted bins (Transversals.Placement) at the
parameters in `geometry`. The separation arguments below concern the union
of all schedules, with arbitrary color-preserving permutations of the child.
-/

namespace AlonThree.Placement

open Finset Nested.Induced
open scoped Classical

/-- The three-color geometry. An index belongs to the image
exactly when its entire group does, by the packing's image field. -/
theorem geometry (B v τ : ℕ) (big : 2^22 * (5*B+5) ≤ v)
    (low : v^4 ≤ τ) (high : τ ≤ 2^v) :
    let r := 20000 * (B+1) * v
    ∃ (C K L : Type) (_ : Fintype C) (_ : Fintype K) (_ : Fintype L)
      (G : Slots.Geo (Fin (2^(τ/v^4))) C K (Fin 3)) (P : Slots.Packing G L (2^(3*r))),
      Fintype.card C = 2^τ ∧ Fintype.card K = 2^(τ+2*r) ∧ Fintype.card L = 2^(τ-r) ∧
      (∀ l, Fintype.card {k // P.loc k = l} = 2^(3*r)) ∧
      ∀ s, (univ.filter fun c => ¬G.allowed s c).card ≤ 3 * 2^(τ-r) := by
  let r := 20000 * (B+1) * v
  have hv : 2 ≤ v := by norm_num at big; omega
  have hr : v ≤ r := Nat.le_mul_of_pos_left _ (by positivity)
  have fits : r ≤ τ := by
    have h : 20000 * (B+1) ≤ v := by norm_num at big; omega
    exact (Nat.mul_le_mul_right v h).trans
      ((show v*v ≤ v^4 by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide)).trans low)
  have cols : Fintype.card (Fin 3) ≤ 2^r := by
    rw [Fintype.card_fin]
    exact (show 3 ≤ 2^2 by decide).trans (Nat.pow_le_pow_right (by decide) (hv.trans hr))
  have hb : 2^22 * (5*B+4+1) ≤ v := big
  have make := coloured (Y := Fin 3) hb low high
  rw [show 4000 * (5*B+4+1) * v = r by dsimp [r]; ring] at make
  obtain ⟨X, fX, F, size⟩ := make cols
  obtain ⟨units, outer, _⟩ := counts (F.plan 0) 0 size fits
  refine ⟨_, _, _, inferInstance, inferInstance, fX, _, Slots.makePacking F,
    units, outer, size, ?_, ?_⟩
  · intro l
    let e : {k : Exterior X (Fin (2^r)) r // k.1.1 = l} ≃ Fin (2^r) × Word r :=
      { toFun := fun k => (k.1.1.2, k.1.2)
        invFun := fun z => ⟨((l,z.1),z.2), rfl⟩
        left_inv := by rintro ⟨⟨⟨x,z⟩,w⟩, h⟩; change x = l at h; subst x; rfl
        right_inv := by intro z; rfl }
    change Fintype.card {k : Exterior X (Fin (2^r)) r // k.1.1 = l} = 2^(3*r)
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Plan.card_word,
      show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_add, show r + 2*r = 3*r by omega]
  · intro s
    have h := F.inactive s size
    rw [Fintype.card_fin] at h
    exact h

variable {S C K X P V : Type}

/-- The within-list permutations of one child frame for all schedules. -/
structure Layout (S C K X P : Type) where
  geo : Slots.Geo S C K (Fin 3)
  color : X → Fin 3
  perm : S → C → Equiv.Perm X
  preserve : ∀ s c x, color (perm s c x) = color x
  slot : S → C → Equiv.Perm P

namespace Layout
variable (A : Layout S C K X P)

def put (s : S) (c : C) (x : X) : K × X :=
  (A.geo.lift s (A.color x) c, A.perm s c x)

theorem same_color {s t : S} {c d : C} {x y : X}
    (e : A.put t c x = A.put s d y) : A.color x = A.color y := by
  simpa [put, A.preserve] using congrArg (fun z => A.color z.2) e

theorem same_copy {s : S} {c d : C} {x y : X}
    (e : A.put s c x = A.put s d y) : c = d ∧ x = y := by
  have h := congrArg Prod.fst e
  change A.geo.lift s (A.color x) c = A.geo.lift s (A.color y) d at h
  rw [A.same_color e] at h
  obtain rfl := A.geo.inj s _ h
  exact ⟨rfl, (A.perm s c).injective (congrArg Prod.snd e)⟩

/-- No competing schedule can touch a retained unit from the selected lists. -/
theorem no_foreign_contact {s t : S} {c d : C} {x y : X}
    (ht : s ≠ t) (ok : A.geo.allowed s c) : A.put t c x ≠ A.put s d y := by
  intro e
  apply A.geo.clash s t c d (A.color x) ht _ ok
  simpa only [put, A.same_color e] using congrArg Prod.fst e

/-- No edge of a competing copy can have both endpoints in the selected
lists. The two installed endpoints may even use different schedules. -/
theorem no_foreign_edge {s t u : S} {c d e : C} {x y a b : X}
    (ht : s ≠ t) (hu : s ≠ u) (diff : A.color x ≠ A.color y)
    (hx : A.put t c x = A.put s d a) (hy : A.put u c y = A.put s e b) : False := by
  apply diff
  apply A.geo.same s t u c d e _ _ ht hu
  · simpa only [put, A.same_color hx] using congrArg Prod.fst hx
  · simpa only [put, A.same_color hy] using congrArg Prod.fst hy

variable (F : Frame X P V)

/-- Union over all schedules. A slot permutation never changes a site
coordinate inside a slot. -/
def shared : Frame (K × X) (C × P) V where
  exterior := {
    Adj := fun z w => ∃ t c x y, F.exterior.Adj x y ∧ A.put t c x = z ∧ A.put t c y = w
    symm := by
      constructor
      rintro z w ⟨t,c,x,y,h,eqx,eqy⟩
      exact ⟨t,c,y,x,h.symm,eqy,eqx⟩
    loopless := by
      constructor
      rintro z ⟨t,c,x,y,h,eqx,eqy⟩
      exact h.ne (A.same_copy (eqx.trans eqy.symm)).2 }
  contact z p v := ∃ t x q, F.contact x q v ∧ A.put t p.1 x = z ∧ A.slot t p.1 q = p.2

theorem proper (h : ∀ ⦃x y⦄, F.exterior.Adj x y → A.color x ≠ A.color y)
    {z w} (edge : (A.shared F).exterior.Adj z w) : A.color z.2 ≠ A.color w.2 := by
  obtain ⟨t,c,x,y,hxy,rfl,rfl⟩ := edge
  simpa only [put, A.preserve] using h hxy

theorem proper_contact (col : V → Fin 3)
    (h : ∀ x p v, F.contact x p v → A.color x ≠ col v)
    {z p v} (edge : (A.shared F).contact z p v) : A.color z.2 ≠ col v := by
  obtain ⟨t,x,q,hx,rfl,_⟩ := edge
  simpa only [put, A.preserve] using h x q v hx

/-- Among the images of one schedule, only edges of the original copies occur. -/
theorem adj_iff (h : ∀ ⦃x y⦄, F.exterior.Adj x y → A.color x ≠ A.color y)
    (s : S) (c d : C) (x y : X) :
    (A.shared F).exterior.Adj (A.put s c x) (A.put s d y) ↔ c = d ∧ F.exterior.Adj x y := by
  constructor
  · rintro ⟨t,e,a,b,hab,hx,hy⟩
    by_cases ht : s = t
    · subst t
      obtain ⟨rfl,rfl⟩ := A.same_copy hx
      obtain ⟨rfl,rfl⟩ := A.same_copy hy
      exact ⟨rfl,hab⟩
    exact (A.no_foreign_edge ht ht (h hab) hx hy).elim
  · rintro ⟨rfl,hxy⟩
    exact ⟨s,c,x,y,hxy,rfl,rfl⟩

/-- Into an allowed unit only the original contacts occur. -/
theorem contact_iff (s : S) (c d : C) (x : X) (p : P) (v : V) (ok : A.geo.allowed s d) :
    (A.shared F).contact (A.put s c x) (d,A.slot s d p) v ↔ c = d ∧ F.contact x p v := by
  constructor
  · rintro ⟨t,a,q,ha,hx,hq⟩
    by_cases ht : s = t
    · subst t
      obtain ⟨rfl,rfl⟩ := A.same_copy hx
      obtain rfl := (A.slot s d).injective hq
      exact ⟨rfl,ha⟩
    exact (A.no_foreign_contact ht ok hx).elim
  · rintro ⟨rfl,hx⟩
    exact ⟨s,x,p,hx,rfl,rfl⟩

/-- The selected exterior, using empty sets for omitted units. -/
def selected (s : S) (I : C → Finset X) : Set (K × X) :=
  {z | ∃ c x, x ∈ I c ∧ A.put s c x = z}

theorem selected_indep (h : ∀ ⦃x y⦄, F.exterior.Adj x y → A.color x ≠ A.color y)
    (s : S) (I : C → Finset X) (hi : ∀ c, F.exterior.IsIndepSet (I c)) :
    (A.shared F).exterior.IsIndepSet (A.selected s I) := by
  rintro _ ⟨c,x,hx,rfl⟩ _ ⟨d,y,hy,rfl⟩ _ edge
  obtain ⟨rfl,hxy⟩ := (A.adj_iff F h s c d x y).mp edge
  exact hi c hx hy hxy.ne hxy

theorem selected_contact (s : S) (I : C → Finset X) (d : C) (p : P)
    (ok : A.geo.allowed s d) (B : Finset V)
    (h : ∀ x ∈ I d, ∀ v, F.contact x p v → v ∈ B) :
    ∀ z ∈ A.selected s I, ∀ v, (A.shared F).contact z (d,A.slot s d p) v → v ∈ B := by
  rintro _ ⟨c,x,hx,rfl⟩ v edge
  obtain ⟨rfl,hxv⟩ := (A.contact_iff F s c d x p v ok).mp edge
  exact h x hx v hxv

/-- The old bound required by the graph operation holds for every copy,
even an exceptional one. No disjointness or independence within slots is needed. -/
theorem copy_cap [Fintype X] [Fintype P] {a k : ℕ} (bound : F.Cap a k)
    (s : S) (c : C) (I : Finset (K × X)) (U : C × P → Finset V)
    (hi : (A.shared F).exterior.IsIndepSet I) (hu : ∀ p, (U p).card ≤ a)
    (hc : ∀ z ∈ I, ∀ p, ∀ v ∈ U p, ¬ (A.shared F).contact z p v) :
    (I.filter fun z => ∃ x, A.put s c x = z).card + ∑ p, (U (c,p)).card ≤ k := by
  let J := univ.filter fun x => A.put s c x ∈ I
  have mem (x) : x ∈ J ↔ A.put s c x ∈ I := by simp [J]
  have eq : (I.filter fun z => ∃ x, A.put s c x = z).card = J.card := by
    symm
    apply card_bij (fun x _ => A.put s c x)
    · exact fun x hx => mem_filter.mpr ⟨(mem x).mp hx, x, rfl⟩
    · exact fun _ _ _ _ e => (A.same_copy e).2
    · intro z hz
      obtain ⟨hzi,x,rfl⟩ := mem_filter.mp hz
      exact ⟨x,(mem x).mpr hzi,rfl⟩
  rw [eq, ← Equiv.sum_comp (A.slot s c) (fun p => (U (c,p)).card)]
  apply bound J (fun p => U (c,A.slot s c p)) _ (fun _ => hu _) _
  · intro x hx y hy ne edge
    apply hi ((mem x).mp hx) ((mem y).mp hy) (fun e => ne (A.same_copy e).2)
    exact ⟨s,c,x,y,edge,rfl,rfl⟩
  · intro x hx p v hv edge
    exact hc _ ((mem x).mp hx) _ v hv ⟨s,x,p,edge,rfl,rfl⟩

end Layout
end AlonThree.Placement
