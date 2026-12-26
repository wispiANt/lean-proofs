module
public import KSUforward
public import KSUrectBase

@[expose] public section
namespace URect
open Finset KS KSLocal U
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {E : V → V → Prop} {P : Finset V} {t R B L : ℕ}
variable (a : Clock E P)

def closed (t : ℕ) (I : Finset V) :=
  (∀ v ∈ I, t < a.rank v) ∧ ∀ v ∈ I, ∀ w, t < a.rank w → a.dep v w → w ∈ I

open scoped Classical in
def cone (t : ℕ) (v : V) : Finset V :=
  univ.filter fun x => ∀ I, closed a t I → v ∈ I → x ∈ I

theorem mem_cone {x v : V} :
    x ∈ cone a t v ↔ ∀ I, closed a t I → v ∈ I → x ∈ I := by
  classical simp [cone]

theorem cone_self (t : ℕ) (v : V) : v ∈ cone a t v :=
  (mem_cone a).mpr (fun _ _ h => h)

theorem cone_closed {v : V} (hv : t < a.rank v) : closed a t (cone a t v) := by
  classical
  constructor
  · intro x hx
    let I := univ.filter fun z => t < a.rank z
    have h : closed a t I := ⟨fun _ hz => (mem_filter.mp hz).2,
      fun _ _ _ hz _ => mem_filter.mpr ⟨mem_univ _,hz⟩⟩
    exact h.1 _ ((mem_cone a).mp hx I h (mem_filter.mpr ⟨mem_univ _,hv⟩))
  · intro x hx y ty dep
    exact (mem_cone a).mpr (fun I h mem => h.2 _ ((mem_cone a).mp hx I h mem) _ ty dep)

theorem cone_prev {v x : V} (hv : t < a.rank v) (hx : x ∈ cone a t v) (ne : x ≠ v) :
    ∃ y ∈ cone a t v, a.dep y x := by
  by_contra! h
  have c := cone_closed a hv
  have e : closed a t ((cone a t v).erase x) := by
    refine ⟨fun _ hy => c.1 _ (mem_of_mem_erase hy),?_⟩
    intro y hy w tw d
    have yc := mem_of_mem_erase hy
    exact mem_erase.mpr ⟨by rintro rfl; exact h y yc d,c.2 y yc w tw d⟩
  exact notMem_erase _ _ ((mem_cone a).mp hx _ e (mem_erase.mpr ⟨ne.symm,cone_self _ _ _⟩))

theorem cone_inside {v : V} (hv : t < a.rank v) {X : Finset V}
    (cl : ∀ i ∈ cone a t v, ∀ j ∈ cone a t v, a.dep i j → (i ∈ X ↔ j ∈ X))
    (hit : ∃ y ∈ cone a t v, y ∈ X) : cone a t v ⊆ X := by
  have c := cone_closed a hv
  have c' : closed a t (cone a t v \ X) := by
    refine ⟨fun _ hy => c.1 _ (mem_sdiff.mp hy).1,?_⟩
    intro i hi j tj d
    obtain ⟨ic,ix⟩ := mem_sdiff.mp hi
    have jc := c.2 _ ic _ tj d
    exact mem_sdiff.mpr ⟨jc,mt (cl i ic j jc d).mpr ix⟩
  obtain ⟨y,yc,yx⟩ := hit
  have vx : v ∈ X := by
    by_contra h
    exact (mem_sdiff.mp ((mem_cone a).mp yc _ c'
      (mem_sdiff.mpr ⟨cone_self _ _ _,h⟩))).2 yx
  have ci : closed a t (cone a t v ∩ X) := by
    refine ⟨fun _ hy => c.1 _ (mem_inter.mp hy).1,?_⟩
    intro i hi j tj d
    obtain ⟨ic,ix⟩ := mem_inter.mp hi
    have jc := c.2 _ ic _ tj d
    exact mem_inter.mpr ⟨jc,(cl i ic j jc d).mp ix⟩
  exact fun _ hi => (mem_inter.mp ((mem_cone a).mp hi _ ci
    (mem_inter.mpr ⟨cone_self _ _ _,vx⟩))).2

theorem cone_large {v : V} (hv : t+R ≤ a.rank v) :
    R ≤ (cone a t v).card := by
  induction R generalizing v with
  | zero => omega
  | succ r ih =>
    have tv : t < a.rank v := by omega
    have c := cone_closed a tv
    by_cases z : r = 0
    · subst r
      exact card_pos.mpr ⟨v,cone_self _ _ _⟩
    obtain ⟨w,d,h⟩ := a.predecessor (v := v) (by omega)
    have wc := c.2 v (cone_self _ _ _) _ (by omega) d
    let I := (cone a t v).filter fun x => a.rank x < a.rank v
    have ci : closed a t I := by
      refine ⟨fun _ hi => c.1 _ (mem_filter.mp hi).1,?_⟩
      intro i hi j tj e
      obtain ⟨ic,l⟩ := mem_filter.mp hi
      have g := (a.step i (Nat.zero_lt_of_lt (c.1 _ ic))).2.2.2 j e.1 e.2.1 e.2.2
      exact mem_filter.mpr ⟨c.2 _ ic _ tj e,g.2.trans l⟩
    have sub : cone a t w ⊆ (cone a t v).erase v := by
      intro x hx
      obtain ⟨xc,xl⟩ := mem_filter.mp ((mem_cone a).mp hx _ ci
        (mem_filter.mpr ⟨wc,by omega⟩))
      exact mem_erase.mpr ⟨by rintro rfl; omega,xc⟩
    have h' := (ih (v := w) (by omega)).trans (card_le_card sub)
    have := card_erase_add_one (cone_self a t v)
    omega

theorem cone_touch {v : V} {I : Finset V} (hr : 0 < R)
    (hv : t+R ≤ a.rank v) (small : (cone a t v \ I).card < R) :
    ∃ i ∈ I, near E (2*R) v i := by
  by_contra! far
  let D := (cone a t v \ I)
  have tt : t < a.rank v := by omega
  have c := cone_closed a tt
  have many (r : ℕ) (le : r < R) :
      ∃ x ∈ D, a.rank x + r = a.rank v ∧ near E (2*r) v x := by
    induction r with
    | zero =>
      exact ⟨v,mem_sdiff.mpr ⟨cone_self _ _ _,fun vi => far _ vi (near_refl _ _ _)⟩,
        rfl,near_refl _ _ _⟩
    | succ r ih =>
      obtain ⟨x,hx,eq,n⟩ := ih (by omega)
      obtain ⟨y,d,h⟩ := a.predecessor (v := x) (by omega)
      have g := (a.step x (by omega)).1
      have m : near E (2*r+2) v y :=
        near_append (near_append n (.inr (.inr g))) (.inr (.inl d.2.2))
      have yi : y ∉ I := by
        intro h
        apply far y h
        exact (show ∀ b, 2*r+2 ≤ b → near E b v y from by
          intro b hb
          induction hb with
          | refl => exact m
          | step _ ih => exact near_more ih) _ (by omega)
      rw [Nat.mul_succ]
      exact ⟨y,mem_sdiff.mpr ⟨c.2 _ (mem_sdiff.mp hx).1 _ (by omega) d,yi⟩,by omega,m⟩
  have sub : range R ⊆ D.image (fun x => a.rank v - a.rank x) := by
    intro r hr
    obtain ⟨x,hx,eq,_⟩ := many r (mem_range.mp hr)
    exact mem_image.mpr ⟨x,hx,by omega⟩
  exact small.not_ge (by simpa only [card_range] using (card_le_card sub).trans card_image_le)

end
end URect
