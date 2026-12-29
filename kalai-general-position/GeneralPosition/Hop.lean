module

public import GeneralPosition.Layer

@[expose] public section

open Finset Classical
namespace Cascade.Failure
open Binary
noncomputable section
variable {d r k c q l m n : ℕ} {f : Failure d r k} {J I : Finset (Fin r)}
    {Y Z : Finset (Point d)} {L M : Family d r} {i : Fin r}
    {u v b : Point d} {F G : Resources d r}

def winners (f : Failure d r k) (I : Finset (Fin r)) (Z : Finset (Point d))
    (M : Family d r) (q l : ℕ) (i : Fin r) :=
  (M i).filter fun y => f.Robust I Z M q l y {Sum.inl i}

theorem hop (hl : f.Lists J Y L) (hi : i ∉ J)
    (hM : ∀ j ∈ J, M j = L j) (hZ : J ⊆ I) (hi' : i ∈ I)
    (hs : spare J Y L ⊆ spare I Z M) (hd : Disjoint (M i) Y)
    (hport : Port f.X f.x c (M i) (f.strict J Y))
    (h7 : 7 ≤ c) (hD : 0 < transverse f.X f.x) (h1 : 1 ≤ l) (hq : l+1 ≤ q)
    {B : Finset (Point d)} {obj : Point d → Resources d r}
    (hb : ∀ u ∈ B, (obj u).Nonempty ∧ (obj u).card ≤ 3 ∧ f.Robust J Y L q l u (obj u))
    (hm : ∀ z, (B.filter fun u => z ∈ obj u).card ≤ 9*m)
    (he : (8*(5*transverse f.X f.x*2^q))^2*(9*m) ≤ c*B.card^2) :
    c*B.card ≤ 16*(f.winners I Z M q (l+1) i).card^2 := by
  have hsub : B ⊆ f.strict J Y := by
    intro y hy
    obtain ⟨G,hG,_⟩ := (hb y hy).2.2 ∅ (by simp) (by simp)
    exact hG.strict hl
  obtain ⟨s,T,drop,hc,hT,h,hp⟩ := hport
  have hh := h.restrict hsub
  apply (Nat.mul_le_mul_right B.card (show c ≤ s+1 by omega)).trans
  refine hh.survive (by omega) hD
    (he.trans (Nat.mul_le_mul_right _ (show c ≤ s+1 by omega))) (f.winners I Z M q (l+1) i) obj
    (fun y hy => (hb y hy).1) (fun y hy => (hb y hy).2.1) ?_ ?_
  · intro v
    convert hm v using 3
  intro b hb'
  simp only [mem_sdiff] at hb'
  obtain ⟨ht,hn⟩ := hb'
  have hnr : ¬ f.Robust I Z M q (l+1) b {Sum.inl i} :=
    fun h => hn (mem_filter.mpr ⟨hT ht,h⟩)
  unfold Robust at hnr
  push Not at hnr
  obtain ⟨F,hf,hdis,hbad⟩ := hnr
  refine ⟨F,?_,?_⟩
  · have := avoid_step h1 hq
    unfold avoid at *
    omega
  intro u hu hdu v hv hdv huv huF hvF huv'
  obtain ⟨G,H,hg,hH,hgh,hsize,hgood⟩ := Robust.two (i := i) (hb u hu).2.2
    (hb v hv).2.2 h1 hq (hb v hv).2.1 hf huF hvF huv'
  obtain ⟨W,hw,hw',S,hS⟩ := hp u (hsub hu) v (hsub hv) huv b hdu hdv
  have hticket := Ticket.attach hl hi hM hZ hi' hs hd hg hH hgh hw (hT ht) hw' hS
  exact hbad _ hticket hsize (by
    rw [← singleton_union]
    exact disjoint_union_left.mpr ⟨hdis,hgood⟩)

end
end Cascade.Failure
