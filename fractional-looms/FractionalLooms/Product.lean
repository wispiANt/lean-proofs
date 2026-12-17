module
public import FractionalLooms.Defs

@[expose] public section
namespace Loom
open Finset
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def row (s : Finset (X × Y)) (x : X) : Finset Y := univ.filter fun y => (x,y) ∈ s
omit [Fintype X] in
@[simp] theorem mem_row {s : Finset (X × Y)} {x : X} {y : Y} :
    y ∈ row s x ↔ (x,y) ∈ s := by simp [row]

def assemble (a : Finset X) (f : X → Finset Y) : Finset (X × Y) :=
  univ.filter fun z => z.1 ∈ a ∧ z.2 ∈ f z.1

@[simp] theorem mem_assemble {a : Finset X} {f : X → Finset Y} {x : X} {y : Y} :
    (x,y) ∈ assemble a f ↔ x ∈ a ∧ y ∈ f x := by simp [assemble]

theorem row_sum {R : Type} [AddCommMonoid R] (s : Finset (X × Y)) (w : X × Y → R) :
    ∑ x, ∑ y ∈ row s x, w (x,y) = ∑ z ∈ s, w z := by
  have h : s = univ.filter (fun z => z ∈ s) := by ext; simp
  conv => rhs; rw [h, sum_filter, Fintype.sum_prod_type]
  simp only [row,sum_filter]

theorem row_card (s : Finset (X × Y)) : ∑ x, (row s x).card = s.card := by
  simpa using row_sum s (fun _ => (1 : ℕ))

theorem assemble_sum {R : Type} [AddCommMonoid R] (a : Finset X) (f : X → Finset Y)
    (w : X × Y → R) :
    ∑ z ∈ assemble a f, w z = ∑ x ∈ a, ∑ y ∈ f x, w (x,y) := by
  rw [← row_sum, ← univ_inter a, ← sum_ite_mem]
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ a
  · simp [show row (assemble a f) x = f x by ext; simp [hx],hx]
  · simp [show row (assemble a f) x = ∅ by ext; simp [hx],hx]

theorem assemble_card (a : Finset X) (f : X → Finset Y) :
    (assemble a f).card = ∑ x ∈ a, (f x).card := by
  simpa using assemble_sum a f (fun _ => (1 : ℕ))

def substFamily (F : Family X) (G : Family Y) : Family (X × Y) :=
  {s | ∃ a ∈ F, ∃ f : X → Finset Y, (∀ x ∈ a, f x ∈ G) ∧ s = assemble a f}

open scoped Classical in
noncomputable def active (G : Family Y) (s : Finset (X × Y)) :=
  univ.filter fun x => Hits G (row s x)

@[simp] theorem mem_active {G : Family Y} {s : Finset (X × Y)} {x : X} :
    x ∈ active G s ↔ Hits G (row s x) := by classical simp [active]

variable {F H : Family X} {G I : Family Y} {a c : ℕ}

theorem subst_hits (s : Finset (X × Y)) :
    Hits (substFamily F G) s ↔ Hits F (active G s) := by
  classical
  constructor
  · intro h e he
    by_contra hn
    have pick : ∀ x, ∃ u : Finset Y, x ∈ e → u ∈ G ∧ ∀ y ∈ u, (x,y) ∉ s := by
      intro x
      by_cases hx : x ∈ e
      · have hh : ¬Hits G (row s x) := fun hg => hn ⟨x,hx,mem_active.mpr hg⟩
        unfold Hits at hh
        simp only [not_forall,not_exists,not_and,mem_row] at hh
        obtain ⟨u,hu,hv⟩ := hh
        exact ⟨u,fun _ => ⟨hu,hv⟩⟩
      · exact ⟨∅,fun h' => (hx h').elim⟩
    choose f hf using pick
    obtain ⟨⟨x,y⟩,hz,hs⟩ := h _ ⟨e,he,f,fun x hx => (hf x hx).1,rfl⟩
    obtain ⟨hx,hy⟩ := mem_assemble.mp hz
    exact (hf x hx).2 y hy hs
  · rintro h _ ⟨e,he,f,hf,rfl⟩
    obtain ⟨x,hx,hu⟩ := h _ he
    obtain ⟨y,hy,hs⟩ := mem_active.mp hu _ (hf x hx)
    exact ⟨(x,y),mem_assemble.mpr ⟨hx,hy⟩,mem_row.mp hs⟩

theorem subst_support (h : Support F) (g : Support G) : Support (substFamily F G) := by
  rintro ⟨x,y⟩
  obtain ⟨e,he,hx⟩ := h x
  obtain ⟨u,hu,hy⟩ := g y
  exact ⟨_,⟨e,he,fun _ => u,fun _ _ => hu,rfl⟩,mem_assemble.mpr ⟨hx,hy⟩⟩

theorem charge (g : Side G I c) (s : Finset (X × Y)) :
    (active G s).card * c ≤ s.card := by
  rw [← row_card]
  calc
    _ = ∑ x ∈ active G s, c := by simp
    _ ≤ ∑ x ∈ active G s, (row s x).card :=
      sum_le_sum fun _ hx => g.lower _ (mem_active.mp hx)
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

theorem product_side (h : Side F H a) (g : Side G I c) (hc : 0 < c) :
    Side (substFamily F G) (substFamily H I) (a*c) := by
  refine ⟨subst_support h.support g.support, ?_, ?_⟩
  · intro s hs
    exact (Nat.mul_le_mul_right c (h.lower _ ((subst_hits s).mp hs))).trans (charge g s)
  intro s
  constructor
  · rintro ⟨e,he,f,hf,rfl⟩
    obtain ⟨hh,ha⟩ := (h.closed _).mp he
    constructor
    · apply (subst_hits _).mpr
      intro u hu
      obtain ⟨x,hx,hxe⟩ := hh _ hu
      refine ⟨x,hx,mem_active.mpr ?_⟩
      rw [show row (assemble e f) x = f x by ext; simp [hxe]]
      exact ((g.closed _).mp (hf x hxe)).1
    · rw [assemble_card]
      calc
        _ = ∑ _x ∈ e, c := sum_congr rfl fun x hx => ((g.closed _).mp (hf x hx)).2
        _ = _ := by simp [ha]
  · rintro ⟨hs,he⟩
    have ht := (subst_hits s).mp hs
    have hp : (active G s).card = a := by
      apply le_antisymm _ (h.lower _ ht)
      exact Nat.le_of_mul_le_mul_right ((charge g s).trans he.le) hc
    have sub : assemble (active G s) (row s) ⊆ s := by
      rintro ⟨x,y⟩ hz
      exact mem_row.mp (mem_assemble.mp hz).2
    have lo : ∀ x ∈ active G s, c ≤ (row s x).card :=
      fun _ hx => g.lower _ (mem_active.mp hx)
    have eql : (∑ _x ∈ active G s, c) = (assemble (active G s) (row s)).card := by
      apply le_antisymm
      · rw [assemble_card]; exact sum_le_sum lo
      · exact (card_le_card sub).trans (by simp [hp,he])
    refine ⟨_,(h.closed _).mpr ⟨ht,hp⟩,row s,?_,?_⟩
    · rw [assemble_card] at eql
      exact fun x hx => (g.closed _).mpr ⟨mem_active.mp hx,
        ((sum_eq_sum_iff_of_le lo).mp eql x hx).symm⟩
    · exact (eq_of_subset_of_card_le sub (by rw [← eql]; simp [he,hp])).symm

theorem product_loom (h : IsLoom F H a) (g : IsLoom G I c) :
    IsLoom (substFamily F G) (substFamily H I) (a*c) := by
  refine ⟨Nat.mul_pos h.positive g.positive,product_side h.left g.left g.positive,
    product_side h.right g.right g.positive,?_⟩
  rintro _ ⟨e,he,f,hf,rfl⟩ _ ⟨u,hu,k,hk,rfl⟩
  rw [show assemble e f ∩ assemble u k = assemble (e ∩ u) (fun x => f x ∩ k x) by
    ext ⟨x,y⟩; simp only [mem_inter,mem_assemble]; tauto, assemble_card]
  calc
    _ = ∑ _x ∈ e ∩ u, 1 := sum_congr rfl fun x hx =>
      g.orthogonal _ (hf x (mem_inter.mp hx).1) _ (hk x (mem_inter.mp hx).2)
    _ = 1 := by simp [h.orthogonal e he u hu]

theorem hits_union {V : Type} {D E : Family V} {s : Finset V} :
    Hits (D ∪ E) s ↔ Hits D s ∧ Hits E s := by
  constructor
  · exact fun h => ⟨fun e he => h e (.inl he), fun e he => h e (.inr he)⟩
  · rintro ⟨hd,he⟩ e (h|h)
    · exact hd _ h
    · exact he _ h

omit [Fintype X] in
theorem joint_attain (h : IsLoom F H a) {e u : Finset X} (he : e ∈ F) (hu : u ∈ H) :
    ∃ s, Hits (F ∪ H) s ∧ s.card = 2*a-1 := by
  obtain ⟨hh,h₁⟩ := (h.right.closed e).mp he
  obtain ⟨hf,h₂⟩ := (h.left.closed u).mp hu
  refine ⟨e ∪ u,hits_union.mpr ⟨?_,?_⟩,?_⟩
  · intro t ht
    obtain ⟨x,hx,hxu⟩ := hf _ ht
    exact ⟨x,hx,mem_union_right _ hxu⟩
  · intro t ht
    obtain ⟨x,hx,hxe⟩ := hh _ ht
    exact ⟨x,hx,mem_union_left _ hxe⟩
  · have := card_union_add_card_inter e u
    have := h.orthogonal e he u hu
    omega

theorem joint_product (h : IsLoom F H a) (g : IsLoom G I c)
    (hj : Minimum (F ∪ H) (2*a-1)) (gj : Minimum (G ∪ I) (2*c-1))
    (s : Finset (X × Y)) (hs : Hits (substFamily F G ∪ substFamily H I) s) :
    2*(a*c)-1 ≤ s.card := by
  obtain ⟨hf,hh⟩ := hits_union.mp hs
  have hp := (subst_hits s).mp hf
  have hq := (subst_hits s).mp hh
  let p := active G s
  let q := active I s
  have hu : Hits (F ∪ H) (p ∪ q) := by
    apply hits_union.mpr
    constructor
    · intro e he
      obtain ⟨x,hx,hp'⟩ := hp e he
      exact ⟨x,hx,mem_union_left _ hp'⟩
    · intro e he
      obtain ⟨x,hx,hq'⟩ := hq e he
      exact ⟨x,hx,mem_union_right _ hq'⟩
  have hc := g.positive
  have ha := h.positive
  have cost : ∀ x : X, (if x ∈ p then c-1 else 0) + (if x ∈ q then c-1 else 0) +
      (if x ∈ p ∪ q then 1 else 0) ≤ (row s x).card := by
    intro x
    by_cases hx : x ∈ p
    · have h₁ := mem_active.mp hx
      by_cases hy : x ∈ q
      · have h₂ := mem_active.mp hy
        have := gj.2 _ (hits_union.mpr ⟨h₁,h₂⟩)
        simp [hx,hy]; omega
      · have := g.left.lower _ h₁
        simp [hx,hy]; omega
    · by_cases hy : x ∈ q
      · have := g.right.lower _ (mem_active.mp hy)
        simp [hx,hy]; omega
      · simp [hx,hy]
  have b := sum_le_sum (s := univ) (fun i _ => cost i)
  simp only [sum_add_distrib,sum_ite_mem,univ_inter,sum_const,smul_eq_mul,mul_one,row_card] at b
  have h₁ : a*(c-1) ≤ p.card*(c-1) := Nat.mul_le_mul_right _ (h.left.lower _ hp)
  have h₂ : a*(c-1) ≤ q.card*(c-1) := Nat.mul_le_mul_right _ (h.right.lower _ hq)
  have h₃ := hj.2 _ hu
  have eq : a*c = a*(c-1) + a := by rw [← Nat.mul_succ, show (c-1).succ = c by omega]
  omega

end Loom
