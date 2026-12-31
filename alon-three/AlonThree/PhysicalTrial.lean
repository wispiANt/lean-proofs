module

public import AlonThree.Terminal
public import AlonThree.Spoiled
public import AlonThree.DescentBoard
public import AlonThree.OpenFrame
public import Mathlib.Data.Sigma.Basic

@[expose] public section

/-! # Independent physical losses before choosing the schedules

Each list draws a packet of independent experiments. A list observes
only its own coordinates of the packet. The unused experiments allow a
single, uniform outcome type across all lists.
-/
namespace AlonThree.Descent
open Finset Amplify Rise
noncomputable section
open scoped Classical

variable {V Y Q X K C W : Type} {p q : ℝ}
    [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y] [Fintype Q] [DecidableEq Q]
    [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K] [Fintype C] [DecidableEq C]
    {G : SimpleGraph V} {s L loss : ℕ}

structure Physical (B : Block V G s L loss) (inner : Frame Y Q W)
    (e : Frame.Site Y Q W ≃ V) (S : Finset C) (D : ℕ) (K X : Type)
    [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]
    (s₀ L₀ : ℕ) (p q : ℝ) where
  trial : MixedTrial (Frame.Site (Outside (K × X) S D V) (Slot S D) Y) (Slot S D × Q) p q
  Zbad : trial.Ω → Finset (K × X)
  Pbad : trial.Ω → Finset (C × Fin D)
  hz : ∀ i z, Sum.inl (Sum.inl z) ∈ trial.sites i → z ∈ Zbad i
  good : ∀ i c (h : c ∈ S) j, (c,j) ∉ Pbad i → ¬ B.bad
    (univ.filter fun v => Sum.inl (Sum.inr (⟨(c,j,v),h⟩ : Outer S D V)) ∈ trial.sites i)
  reserve : ∀ i (a : Slot S D), a.val ∉ Pbad i →
    inner.Reserved e s₀ L₀ s (2*L) (trial.sites i) (trial.slots i) a

namespace Physical

def prepend (t : Trial V p) (u : MixedTrial Y Q p q) : MixedTrial (V ⊕ Y) Q p q where
  Ω := t.Ω × u.Ω
  w w := t.w w.1 * u.w w.2
  nonneg w := mul_nonneg (t.nonneg _) (u.nonneg _)
  total := by simp [Fintype.sum_prod_type, ← mul_sum, u.total,t.total]
  sites w := (t.erased w.1).disjSum (u.sites w.2)
  slots w := u.slots w.2
  cover := by
    intro E F
    let A := univ.filter fun i => E.toLeft ⊆ t.erased i
    let B := univ.filter fun j => E.toRight ⊆ u.sites j ∧ F ⊆ u.slots j
    have eq : (univ.filter fun w : t.Ω × u.Ω =>
        E ⊆ (t.erased w.1).disjSum (u.sites w.2) ∧ F ⊆ u.slots w.2) = A ×ˢ B := by
      ext w
      simp [A,B,subset_disjSum,and_assoc]
    rw [eq,sum_product]
    simp_rw [← mul_sum]
    rw [← sum_mul,show ∑ i ∈ A, t.w i = _ from t.cover E.toLeft,
      show ∑ i ∈ B, u.w i = _ from u.cover E.toRight F,
      ← mul_assoc,← pow_add,card_toLeft_add_card_toRight]

def cut (E : Finset (C × V)) (c : C) := univ.filter fun v => (c,v) ∈ E

theorem count (E : Finset (C × V)) : ∑ c, (cut E c).card = E.card := by
  rw [card_eq_sum_card_fiberwise (show (E : Set (C × V)).MapsTo Prod.fst
    (univ : Finset C) from fun _ _ => mem_univ _)]
  refine sum_congr rfl fun i _ => ?_
  apply card_bij (fun x _ => (i,x))
  · exact fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).2,rfl⟩
  · exact fun _ _ _ _ h => congrArg Prod.snd h
  · rintro ⟨a,v⟩ h
    obtain ⟨hv,rfl⟩ := mem_filter.mp h
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩

def independent (C : Type) [Fintype C] [DecidableEq C] (r : MixedTrial Y Q p q) :
    MixedTrial (C × Y) (C × Q) p q where
  Ω := C → r.Ω
  w := weight fun _ => r.w
  nonneg := weight_nonneg fun _ => r.nonneg
  total := weight_total fun _ => r.total
  sites w := univ.filter fun z => z.2 ∈ r.sites (w z.1)
  slots w := univ.filter fun z => z.2 ∈ r.slots (w z.1)
  cover := by
    intro E F
    let A := fun i => univ.filter fun a => cut E i ⊆ r.sites a ∧ cut F i ⊆ r.slots a
    have eq : (univ.filter fun w : C → r.Ω =>
        E ⊆ univ.filter (fun z => z.2 ∈ r.sites (w z.1)) ∧
        F ⊆ univ.filter (fun z => z.2 ∈ r.slots (w z.1))) = rect A := by
      ext w
      simp [A,cut,subset_iff, Prod.forall,forall_and]
    rw [eq,rect_mass]
    simp only [A,r.cover,prod_mul_distrib,prod_pow_eq_pow_sum,count]

def restrict (r : MixedTrial Y Q p q) (f : V ↪ Y) (g : X ↪ Q) : MixedTrial V X p q where
  Ω := r.Ω
  w := r.w
  nonneg := r.nonneg
  total := r.total
  sites i := univ.filter fun v => f v ∈ r.sites i
  slots i := univ.filter fun x => g x ∈ r.slots i
  cover := by
    intro E F
    simpa [subset_iff] using r.cover (E.map f) (F.map g)

omit [Fintype Y] [Fintype Q] in
theorem mem_site (r : MixedTrial Y Q p q) (f : V ↪ Y) (g : X ↪ Q) (i : r.Ω) (a : V) :
    a ∈ (restrict r f g).sites i ↔ f a ∈ r.sites i := by simp [restrict]

theorem mem_coord (C : Type) [Fintype C] [DecidableEq C] (r : MixedTrial Y Q p q)
    (i : C → r.Ω) (a : C × Y) :
    a ∈ (independent C r).sites i ↔ a.2 ∈ r.sites (i a.1) := by simp [independent]

variable (S : Finset C) (D : ℕ) (col : X → Fin 3)

def siteMap (K Y V : Type) : Frame.Site (Outside (K × X) S D V) (Slot S D) Y ↪
    ListIndex C K × (X ⊕ ((Fin D × V) ⊕ (Fin D × Y))) where
  toFun
    | .inl (.inl (j,x)) => (.inr (col x,j),.inl x)
    | .inl (.inr z) => (.inl z.val.1,.inr (.inl z.val.2))
    | .inr ⟨a,y⟩ => (.inl a.val.1,.inr (.inr (a.val.2,y)))
  inj' := by
    rintro ((⟨j,x⟩|⟨⟨c,d,v⟩,h⟩)|⟨⟨⟨c,d⟩,h⟩,y⟩)
      ((⟨j',x'⟩|⟨⟨c',d',v'⟩,h'⟩)|⟨⟨⟨c',d'⟩,h'⟩,y'⟩) <;> simp_all

def slotMap (K Q : Type) : Slot S D × Q ↪ ListIndex C K × Fin D × Q where
  toFun z := (.inl z.1.val.1,z.1.val.2,z.2)
  inj' := by
    rintro ⟨⟨⟨c,d⟩,h⟩,x⟩ ⟨⟨⟨c',d'⟩,h'⟩,x'⟩
    simp [and_assoc]

variable (hp : 0 ≤ p) (hp' : p ≤ 1) (t : Trial V p) (u : MixedTrial Y Q p q)

def packet (Z : Type) [Fintype Z] [DecidableEq Z] :=
  prepend (V := Z) (Trial.bernoulli Z hp hp')
    (prepend (Trial.product (Fin D) t) (Terminal.product D u))

def draw (K : Type) [Fintype K] [DecidableEq K] :=
  restrict (independent (ListIndex C K) (packet D hp hp' t u X))
    (siteMap S D col K Y V) (slotMap S D K Q)


variable (B : Block V G s L loss) (inner : Frame Y Q W)
    (e : Frame.Site Y Q W ≃ V) {s₀ L₀ : ℕ}
    (A : Finset t.Ω) (R : Finset u.Ω)
    (safe : ∀ i ∉ A, ¬ B.bad (t.erased i))
    (safe' : ∀ i ∉ R, ∀ J : Finset V, J.card ≤ 2*L →
      ∃ (Ey : Finset Y) (Dq : Finset Q), inner.Success s₀ L₀ s Ey Dq ∧
        (∀ y, y ∈ u.sites i ∨ e (.inl y) ∈ J → y ∈ Ey) ∧
        ∀ a, a ∈ u.slots i ∨ (∃ v, e (.inr ⟨a,v⟩) ∈ J) → a ∈ Dq)

abbrev Sample (X : Type) := (X → Bool) × (Fin D → t.Ω) × (Fin D → u.Ω)

def erased (w : ListIndex C K → Sample D t u X) :=
  univ.filter fun z : K × X => (w (.inr (col z.2,z.1))).1 z.2 = true

def hits (c : C) (w : Sample D t u X) (i : Fin D) : Prop :=
  if c ∈ S then w.2.1 i ∈ A else w.2.2 i ∈ R

def failed (w : ListIndex C K → Sample D t u X) :=
  univ.filter fun z : C × Fin D => hits S D t u A R z.1 (w (.inl z.1)) z.2

include safe safe' in
def build (K : Type) [Fintype K] [DecidableEq K] : Physical B inner e S D K X s₀ L₀ p q where
  trial := draw S D col hp hp' t u K
  Zbad := erased D col t u
  Pbad := failed S D t u A R
  hz := by
    intro i z h
    unfold draw at h
    erw [mem_site,mem_coord] at h
    exact mem_filter.mpr ⟨mem_univ _,(Trial.mem_bernoulli hp hp' _ _).mp
      (inl_mem_disjSum.mp h)⟩
  good := by
    intro i c h j hj
    change ListIndex C K → Sample D t u X at i
    have ok : (i (.inl c)).2.1 j ∉ A :=
      fun hm => hj (mem_filter.mpr ⟨mem_univ _,by simpa [hits,h] using hm⟩)
    exact fun bad => safe _ ok (B.increasing (by
      intro v hv
      have hmem := (mem_filter.mp hv).2
      unfold draw at hmem
      erw [mem_site,mem_coord] at hmem
      exact (Trial.mem_product t _ j v).mp (inl_mem_disjSum.mp (inr_mem_disjSum.mp hmem))) bad)

  reserve := by
    intro i a ha J hJ
    change ListIndex C K → Sample D t u X at i
    have ok : (i (.inl a.val.1)).2.2 a.val.2 ∉ R :=
      fun hm => ha (mem_filter.mpr ⟨mem_univ _,by simpa [hits,a.property] using hm⟩)
    obtain ⟨Ey,Dq,success,hy,hq⟩ := safe' _ ok J hJ
    refine ⟨Ey,Dq,success,fun y h => hy y (h.imp_left ?_),fun j h => hq j (h.imp_left ?_)⟩
    · intro hy'
      unfold draw at hy'
      erw [mem_site,mem_coord] at hy'
      exact (mem_filter.mp (inr_mem_disjSum.mp (inr_mem_disjSum.mp hy'))).2
    · intro hq'
      exact (mem_filter.mp (mem_filter.mp (mem_filter.mp hq').2).2).2

end Physical
end
end AlonThree.Descent
