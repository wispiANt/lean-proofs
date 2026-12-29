module

public import GeneralPosition.Load
public import GeneralPosition.FrameLayer

@[expose] public section

open Finset Classical
namespace Cascade.Failure
open Binary
noncomputable section
variable {d r k c q m : ℕ} {f : Failure d r k} {J I : Finset (Fin r)}
    {Y Z : Finset (Point d)} {L M : Family d r} {i : Fin r}

theorem prepare_one (hl : f.Lists (J \ I) Z L) (hi : i ∈ I) (hI : I ⊆ J)
    (hM : ∀ j ∈ J \ I, M j = L j) (hs : spare (J \ I) Z L ⊆ spare J Y M)
    (hd : Disjoint (M i) Z) (hport : Port f.X f.x c (M i) (f.strict (J \ I) Z))
    (h7 : 7 ≤ c) {U : Finset (Point d)} (hu : U ⊆ spare (J \ I) Z L)
    (hsize : 5*transverse f.X f.x ≤ 3*c*U.card)
    (hm : 16*m^2 ≤ transverse f.X f.x) {B : Finset (Point d)}
    (hb : (M i ∩ B).card < m) :
    ∃ y ∈ M i, y ∉ B ∧ ∃ u ∈ U, ∃ v ∈ U,
      f.Ticket J Y M y (insert (Sum.inl i) ({Sum.inr u} ∪ {Sum.inr v})) := by
  have hsub := hu.trans hl.spare_strict
  obtain ⟨s,T,drop,hc,hT,h,hp⟩ := hport
  have hrep := (h.restrict hsub).repeated (h7.trans hc)
    (hsize.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)))
  have hcount : m ≤ (repeats U T drop).card := by
    by_contra! hlt
    exact (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hlt (by decide : (2:ℕ) ≠ 0))
      (by decide : 0 < 16)).not_ge (hm.trans hrep)
  obtain ⟨y,hy,hyb⟩ := exists_mem_notMem_of_card_lt_card (hb.trans_le hcount)
  have hyi := hT (mem_filter.mp hy).1
  obtain ⟨u,hU,v,hV,hn,hdu,hdv⟩ := repeat_pair hy
  obtain ⟨W,hw,hb',S,hE⟩ := hp u (hsub hU) v (hsub hV) hn y hdu hdv
  exact ⟨y,hyi,fun h => hyb (mem_inter.mpr ⟨hyi,h⟩),u,hU,v,hV,Ticket.attach hl
    (fun h => (mem_sdiff.mp h).2 hi) hM sdiff_subset (hI hi) hs hd
    (hl.ticket (hu hU)) (hl.ticket (hu hV)) (by simp [hn]) hw hyi hb' hE⟩

theorem Cut.prepare (h : f.Cut J Y I Z c) (hl : f.Lists (J \ I) Z L)
    (h7 : 7 ≤ c) (hu : 2*transverse f.X f.x ≤ c*(spare (J \ I) Z L).card)
    (ht : c*I.card ≤ transverse f.X f.x)
    (hm : 16*m^2 ≤ transverse f.X f.x) (hpos : 0 < m) (q : ℕ) :
    f.Layer J Y q 1 I.card m := by
  obtain ⟨M,hM,hsub,hs,hh⟩ := h.extend L hl
  let P := fun n : ℕ => ∃ B : Finset (Point d), ∃ obj : Point d → Resources d r,
    B.card = n ∧
    (∀ y ∈ B, (obj y).Nonempty ∧ (obj y).card ≤ 3 ∧ f.Ticket J Y M y (obj y) ∧
      ∀ i, Sum.inl i ∈ obj y → y ∈ M i) ∧
    ∀ z, (B.filter fun y => z ∈ obj y).card ≤ 9*m
  suffices P (I.card*m) by
    obtain ⟨B,obj,hB,hobj,hm⟩ := this
    refine ⟨M,B,obj,hM,hB,?_,hm⟩
    intro y hy
    obtain ⟨hn,hc,ht,_⟩ := hobj y hy
    exact ⟨hn,hc,fun F _ hd => ⟨obj y,ht,by omega,hd⟩⟩
  suffices ∀ n, n ≤ I.card*m → P n from this _ le_rfl
  intro n
  induction n with
  | zero => exact fun _ => ⟨∅,fun _ => ∅,by simp⟩
  | succ n ih =>
    intro hn
    obtain ⟨B,obj,hB,hobj,hload⟩ := ih (by omega)
    let U := (spare (J \ I) Z L).filter fun u =>
      (B.filter fun y => Sum.inr u ∈ obj y).card < 9*m
    have he : 5*transverse f.X f.x ≤ 3*c*U.card := by
      unfold U
      convert unspent (t := I.card) (m := m) B obj (fun y hy => (hobj y hy).2.1) (by omega) (spare (J \ I) Z L) hu ht hpos using 7
    obtain ⟨i,hi,hi'⟩ := room B M (hM.shrink h.sub).sep (by omega : B.card < I.card*m)
    obtain ⟨y,hyi,hy,u,hU,v,hV,hy'⟩ := prepare_one (U := U) (B := B) hl hi h.sub hsub hs
      (hh i hi).1 (hh i hi).2 h7 (by unfold U; exact filter_subset ..) he hm hi'
    let A : Resources d r := insert (Sum.inl i) ({Sum.inr u} ∪ {Sum.inr v})
    have ha : A.card ≤ 3 := by
      apply (card_insert_le ..).trans
      have h := card_union_le ({Sum.inr u} : Resources d r) {Sum.inr v}
      rw [card_singleton,card_singleton] at h
      exact Nat.add_le_add_right h 1
    refine ⟨insert y B,Function.update obj y A,by rw [card_insert_of_notMem hy,hB],?_,?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · rw [Function.update_self]
        refine ⟨insert_nonempty ..,ha,hy',?_⟩
        intro j hj
        simp [A] at hj
        exact hj.symm ▸ hyi
      rw [Function.update_of_ne (show z ≠ y from fun h => hy (h ▸ hz))]
      exact hobj z hz
    intro z
    apply added hy (hload z)
    intro hz
    rcases mem_insert.mp hz with rfl|hz
    · have hs : B.filter (fun b => Sum.inl i ∈ obj b) ⊆ M i ∩ B := by
        intro b hb
        obtain ⟨hb,h⟩ := mem_filter.mp hb
        exact mem_inter.mpr ⟨(hobj b hb).2.2.2 _ h,hb⟩
      exact (card_le_card hs).trans_lt (by omega)
    rcases mem_union.mp hz with hz|hz
    · rw [mem_singleton.mp hz]
      exact (mem_filter.mp hU).2
    rw [mem_singleton.mp hz]
    exact (mem_filter.mp hV).2

end
end Cascade.Failure
