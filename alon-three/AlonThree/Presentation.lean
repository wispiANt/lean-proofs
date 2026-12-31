module

public import AlonThree.Menu
public import AlonThree.Promote
public import AlonThree.OpenFrame
public import AlonThree.SharedSuccess
public import AlonThree.DirectoryTester

@[expose] public section
namespace AlonThree.Descent
open scoped Classical
open Finset Slots Nested ShortClauses
noncomputable section
variable {S K C X V J I R : Type} [Fintype C] [Fintype K] [Fintype X] [Fintype V]
    [Fintype J] {s L loss D d k cost : ℕ} {G : SimpleGraph V}
    (B : Block V G s L loss) (a : Placement.Layout S C K X (Fin D))
    (child : Frame X (Fin D) V)
    (hc : ∀ ⦃u v⦄, child.exterior.Adj u v → a.color u ≠ a.color v)
    (ht : ∀ u p v, child.contact u p v → a.color u ≠ B.color v)
    (P : Packing a.geo J d) (spl : X → I) (addr : V ↪ I)
    (b : Roster C R Unit) (m : Marking R (Name C (Fin 3) J K) I k cost)

variable (g : Quota C)
local notation "W" => Record (P.directory.data b g m)
local notation "M" => physicalMask a P spl addr b m

variable [Fintype I] {t : ℕ}

def failing (cost s L t : ℕ) (E : Finset (K × X)) (lost : Finset (C × Fin D)) (σ : S) :=
  univ.filter fun c => ∃ f ∈ menu I cost,
    ¬ child.Success s L t (presented a spl E σ c f) (selectedLoss a lost σ c)

include hc in
theorem from_lists (E : Finset (K × X)) (lost : Finset (C × Fin D)) (σ : S)
    (few : (univ.filter fun c => ¬a.geo.allowed σ c).card +
      (failing a child spl cost s L t E lost σ).card ≤ g.h)
    (groups : Fintype.card J ≤ 2*g.h) (room : 8*(2*g.h) ≤ k) :
    ∃ w : W, P.directory.light b g m w ∧
      (a.shared child).Success s L ((Fintype.card C - 2*g.h)*t)
        (enlarged a P spl addr b m g w E) (lostPlus a P b m g w lost) := by
  obtain ⟨w,hs,hdis,ok,light⟩ := available_good a P b m g σ _ few groups room
  refine ⟨w,light,?_⟩
  have card : w.kept.card = Fintype.card C - 2*g.h := by
    have := g.size (P.directory.totals b g m w)
    omega
  rw [← card]
  apply a.shared_success child hc _ _ σ _ ok
  intro c live
  obtain ⟨f,hf,sub⟩ := presentation a P spl addr b m g w light E c live
  have good : child.Success s L t (presented a spl E σ c f) (selectedLoss a lost σ c) := by
    by_contra h
    exact disjoint_left.mp hdis live (mem_filter.mpr ⟨mem_univ _, f,hf,h⟩)
  rw [hs] at sub
  apply good.shrink sub
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp (mem_filter.mp hi).2).2).resolve_right
    (fun hn => hn live)⟩

open Rise
variable (T : Tester C (Record (P.directory.data b g m)) Record.active D loss (Fintype.card X))
local notation "Y" => Outside (K × X) (send b) D V
local notation "U" => Slot (send b) D
def partialFrame : Frame Y U V := frame B (a.shared child) (fun z => a.color z.2)
      (fun _ _ h => a.proper child hc h)
      (fun _ _ _ h => a.proper_contact child B.color ht h)
      (send b) M T

local notation "F" => partialFrame B a child hc ht P spl addr b m g T
theorem named_success (E : Finset Y) (lost : Finset U)
    (Zbad : Finset (K × X)) (Pbad : Finset (C × Fin D))
    (hz : ∀ z, Sum.inl z ∈ E → z ∈ Zbad)
    (hslot : ∀ p ∈ lost, p.val ∈ Pbad)
    (good : ∀ c (h : c ∈ send b) i, (c,i) ∉ Pbad → ¬ B.bad
      (univ.filter fun v => Sum.inr (⟨(c,i,v),h⟩ : Outer (send b) D V) ∈ E))
    (σ : S)
    (few : (univ.filter fun c => ¬a.geo.allowed σ c).card +
      (failing a child spl cost s L t Zbad Pbad σ).card ≤ g.h)
    (groups : Fintype.card J ≤ 2*g.h) (room : 8*(2*g.h) ≤ k)
    (small : 2*cost ≤ L) :
    (F).Success s (2*L) ((Fintype.card C - 2*g.h)*t) E lost := by
  obtain ⟨w,light,suc⟩ := from_lists a child hc P spl addr b m g Zbad Pbad σ few groups room
  apply promote_success _ _ _ _ _ _ _ _ w E lost _ _ suc
  · intro z h
    exact ⟨fun he => h (mem_filter.mpr ⟨mem_univ _,.inl (hz z he)⟩),
      fun u hu hm => h (mem_filter.mpr ⟨mem_univ _,.inr ⟨u,hu,hm⟩⟩)⟩
  · exact fun p hp => mem_filter.mpr ⟨mem_univ _,.inl (hslot p hp)⟩
  · intro c h i hi hbad
    apply good c h i (fun h' => hi (mem_filter.mpr ⟨mem_univ _,.inl h'⟩))
    refine B.increasing ?_ hbad
    intro v hv
    simpa only [mem_filter] using hv
  · intro c i hi
    have live : c ∈ w.kept := by
      by_contra hn
      exact hi (mem_filter.mpr ⟨mem_univ _,.inr hn⟩)
    obtain ⟨N,bound,avoid⟩ := protected_block a P spl addr b m g w light c live i
    exact ⟨N,bound.trans small,avoid⟩

variable {X₀ P₀ V₀ : Type} [Fintype X₀] [Fintype P₀] [Fintype V₀]
    (inner : Frame X₀ P₀ V₀) (e : Frame.Site X₀ P₀ V₀ ≃ V) {s₀ L₀ : ℕ}

omit [Fintype I] [Fintype V₀] in
theorem opened_cap (pay : d * Fintype.card X ≤ D) (dp : 0 < d)
    (bound : child.Cap s t) (hk : D*s ≤ t) (inside : inner.Cap s₀ s) :
    ((F).openSlots inner e).Cap s₀ ((Fintype.card C - 2*g.h)*t) :=
  Frame.open_cap _ _ _ (named_cap B a child hc ht P spl addr b m g pay dp T bound hk) inside

omit [Fintype X₀] [Fintype V₀] in
/-- Failure of the opened frame forces many unsuccessful presentations
on every schedule. The lost units already include any physical losses. -/
theorem obstruction (E : Finset (Frame.Site Y U X₀)) (lost : Finset (U × P₀))
    (Zbad : Finset (K × X)) (Pbad : Finset (C × Fin D))
    (hz : ∀ z, Sum.inl (Sum.inl z) ∈ E → z ∈ Zbad)
    (good : ∀ c (h : c ∈ send b) i, (c,i) ∉ Pbad → ¬ B.bad
      (univ.filter fun v => Sum.inl (Sum.inr (⟨(c,i,v),h⟩ : Outer (send b) D V)) ∈ E))
    (reserve : ∀ p : U, p.val ∉ Pbad → inner.Reserved e s₀ L₀ s (2*L) E lost p)
    (groups : Fintype.card J ≤ 2*g.h) (room : 8*(2*g.h) ≤ k)
    (small : 2*cost ≤ L) {h : ℕ}
    (budget : ∀ σ, (univ.filter fun c => ¬a.geo.allowed σ c).card + h ≤ g.h+1)
    (fail : ¬ ((F).openSlots inner e).Success s₀ L₀ ((Fintype.card C - 2*g.h)*t) E lost) :
    ∀ σ, h ≤ (failing a child spl cost s L t Zbad Pbad σ).card := by
  intro σ
  by_contra! few
  have := budget σ
  let ex := univ.filter fun z : Y => Sum.inl z ∈ E
  let out := univ.filter fun p : U => p.val ∈ Pbad
  apply fail
  apply Frame.open_success _ _ _ (Ex := ex) (lost := out)
  · apply named_success B a child hc ht P spl addr b m g T ex out Zbad Pbad _ _ _ σ
      (by omega) groups room small
    · exact fun z hz' => hz _ (mem_filter.mp hz').2
    · exact fun p hp => (mem_filter.mp hp).2
    · intro c hc' i hi hbad
      apply good c hc' i hi
      refine B.increasing ?_ hbad
      intro v hv
      simpa [ex] using hv
  · exact fun x hx => mem_filter.mpr ⟨mem_univ _,hx⟩
  · exact fun p hp => reserve p (fun h' => hp (mem_filter.mpr ⟨mem_univ _,h'⟩))

end
end AlonThree.Descent
