module

public import EH26.LaterCompare

/-! A synchronous binary split needs a likelihood bound only
when two marked children remain. -/

@[expose] public section
noncomputable section
namespace EH26.Later
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process Laws
open scoped Classical
variable {X : Type}

variable {D : Rat} {P : X → Prop} {xs ys : List X}
    {ts us : List (Test X)} {t : Test X}

theorem branch (hd : 0 ≤ D) (br : t.branch = true)
    (safe : ∀ x ∈ xs, P x → (ys.length:Rat) ≤ D*xs.length)
    (rest : ∀ x ∈ xs, P x → Bound D P (pool [t] xs x) (pool [t] ys x) ts us) :
    Bound D P xs ys (t::ts) (t::us) := by
  intro zs n nd k hx hy a b z
  obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos n)
  by_cases e : ∀ y ∈ zs, t.take x = t.take y
  · apply Rat.le_trans (unary z ts a (hx m) m e nd).1
    have h := rest _ (hx m) (k _ m) zs n nd k
      (fun y h => List.mem_filter.mpr ⟨hx h,by simp [Process.agrees,e _ h]⟩)
      (fun y h => List.mem_filter.mpr ⟨hy h,by simp [Process.agrees,e _ h]⟩)
      (pool_pos _ (hx m)) (pool_pos _ (hy m)) z
    exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_left
      (unary z us b (hy m) m e nd).2 (Rat.pow_nonneg hd))
  obtain ⟨y,g,o⟩ : ∃ y ∈ zs, t.take x ≠ t.take y :=
    (Classical.not_forall.mp e).imp fun _ q =>
      Classical.byContradiction fun v => q fun f => Classical.byContradiction fun u => v ⟨f,u⟩
  have w : (∃ i ∈ zs, t.take i = true) ∧ (∃ j ∈ zs, t.take j = false) := by
    cases v : t.take x with
    | false => exact ⟨⟨y,g,by grind⟩,⟨x,m,v⟩⟩
    | true => exact ⟨⟨x,m,v⟩,⟨y,g,by grind⟩⟩
  obtain ⟨⟨i,hi,l⟩,⟨j,hj,r⟩⟩ := w
  have l₁ := rest _ (hx hi) (k _ hi)
  have r₁ := rest _ (hx hj) (k _ hj)
  have left (u : List X) : pool [t] u i = L t u := by simp [pool,Process.agrees,l,L]
  have right (u : List X) : pool [t] u j = R t u := by simp [pool,Process.agrees,r,R]
  simp only [left] at l₁
  simp only [right] at r₁
  have la (u : List X) (m : i ∈ u) : 0 < (L t u).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨m,l⟩)
  have ra (u : List X) (m : j ∈ u) : 0 < (R t u).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨m,by simp [r]⟩)
  have sub {A B : List X} (p : X → Bool) (h : A ⊆ B) : A.filter p ⊆ B.filter p :=
    fun v hv => List.mem_filter.mpr ⟨h (List.mem_filter.mp hv).1,(List.mem_filter.mp hv).2⟩
  have f := l₁ _ (la _ hi) (nd.filter _) (fun v h => k _ (List.mem_filter.mp h).1)
    (sub _ hx) (sub _ hy)
    (la _ (hx hi)) (la _ (hy hi)) z
  have g' := r₁ _ (ra _ hj) (nd.filter _) (fun v h => k _ (List.mem_filter.mp h).1)
    (sub _ hx) (sub _ hy)
    (ra _ (hx hj)) (ra _ (hy hj)) z
  apply combine (Rat.natCast_pos.mpr a) hd (safe _ (hx m) (k _ m))
    (fork z ts a br (la _ (hx hi)) (ra _ (hx hj)) (la _ hi) (ra _ hj) nd).1
    (fork z us b br (la _ (hy hi)) (ra _ (hy hj)) (la _ hi) (ra _ hj) nd).2
    f g' (wnn ..) (wnn ..) (wnn ..) (la _ hi) (ra _ hj)
  apply Rat.natCast_inj.mp
  rw [Rat.natCast_add,lengths]

end EH26.Later
