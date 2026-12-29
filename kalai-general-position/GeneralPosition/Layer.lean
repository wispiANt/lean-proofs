module

public import GeneralPosition.Attach
public import GeneralPosition.Defeat

@[expose] public section

open Finset Classical
namespace Cascade.Failure
open Binary
noncomputable section
variable {d r k q l m n : ℕ} {f : Failure d r k} {J I : Finset (Fin r)}
    {Y Z : Finset (Point d)} {L M : Family d r} {i : Fin r}
    {u v b : Point d} {F G : Resources d r}

def avoid (q l : ℕ) := 4*2^q-4*2^l

def Robust (f : Failure d r k) (J : Finset (Fin r)) (Y : Finset (Point d)) (L : Family d r)
    (q l : ℕ) (u : Point d) (obj : Resources d r) :=
  ∀ F : Resources d r, F.card ≤ avoid q l → Disjoint obj F →
    ∃ G, f.Ticket J Y L u G ∧ G.card+1 ≤ 2*2^l ∧ Disjoint G F

structure Layer (f : Failure d r k) (J : Finset (Fin r)) (Y : Finset (Point d))
    (q l n m : ℕ) : Prop where
  exists_set : ∃ L : Family d r, ∃ B : Finset (Point d), ∃ obj : Point d → Resources d r, f.Lists J Y L ∧ B.card = n*m ∧
    (∀ u ∈ B, (obj u).Nonempty ∧ (obj u).card ≤ 3 ∧ f.Robust J Y L q l u (obj u)) ∧
    ∀ z, (B.filter fun u => z ∈ obj u).card ≤ 9*m

theorem avoid_step (hl : 1 ≤ l) (hq : l+1 ≤ q) :
    avoid q (l+1) + 2*2^l + 3 ≤ avoid q l := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hq
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  unfold avoid
  rw [pow_succ] at h ⊢
  omega

theorem Robust.two {A B : Resources d r}
    (ha : f.Robust J Y L q l u A) (hb : f.Robust J Y L q l v B)
    (hl : 1 ≤ l) (hq : l+1 ≤ q) (hs : B.card ≤ 3) (hf : F.card ≤ avoid q (l+1))
    (h1 : Disjoint A F) (h2 : Disjoint B F) (h3 : Disjoint A B) :
    ∃ G H, f.Ticket J Y L u G ∧ f.Ticket J Y L v H ∧ Disjoint G H ∧
      (insert (Sum.inl i) (G ∪ H)).card+1 ≤ 2*2^(l+1) ∧ Disjoint (G ∪ H) F := by
  have ht := avoid_step hl hq
  obtain ⟨G,hg,hgc,hgf⟩ := ha (F ∪ B) ((card_union_le _ _).trans (by omega))
    (disjoint_union_right.mpr ⟨h1,h3⟩)
  obtain ⟨hgf,hgb⟩ := disjoint_union_right.mp hgf
  obtain ⟨H,hh,hhc,hhf⟩ := hb (F ∪ G) ((card_union_le _ _).trans (by omega))
    (disjoint_union_right.mpr ⟨h2,hgb.symm⟩)
  obtain ⟨hhf,hhg⟩ := disjoint_union_right.mp hhf
  refine ⟨G,H,hg,hh,hhg.symm,?_,disjoint_union_left.mpr ⟨hgf,hhf⟩⟩
  rw [pow_succ]
  have := card_insert_le (Sum.inl i) (G ∪ H)
  have := card_union_le G H
  omega

end
end Cascade.Failure
