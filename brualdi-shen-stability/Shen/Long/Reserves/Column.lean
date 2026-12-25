module

public import Shen.Long.Reserves.Families

@[expose] public section
namespace BrualdiShen.Long.Reserves
open Finset

variable {k n : ℕ} {A : Board (2*k) n}

theorem side_card (h : Balanced A) (x : Fin (2*k)) (v : Fin n) :
    (side A x v).card = k := by
  have he : (2 : ℤ) * (side A x v).card - (2*k : ℕ) = A x v * ∑ i, A i v := by
    have hu : ((side A x v).card : ℤ) = ∑ i, if A i v = A x v then (1 : ℤ) else 0 := by
      rw [← sum_filter]; simp [side]
    rw [hu, mul_sum, show ((2*k : ℕ) : ℤ) = ∑ _i : Fin (2*k), (1 : ℤ) by simp,
      ← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    rcases h.signs i v with a|a <;> rcases h.signs x v with b|b <;> simp [a,b]
  rw [h.cols,mul_zero] at he
  omega

variable {U : Type} [Fintype U] [DecidableEq U] (S : Finset U)

def mate (e : S ≃ ↥(Sᶜ)) (i : U) : U :=
  if h : i ∈ S then e ⟨i,h⟩ else e.symm ⟨i,mem_compl.mpr h⟩

theorem mate_left (e : S ≃ ↥(Sᶜ)) (i : S) : mate S e i = (e i).val := by
  simp [mate,i.property]

theorem mate_right (e : S ≃ ↥(Sᶜ)) (i : ↥(Sᶜ)) : mate S e i = (e.symm i).val := by
  simp [mate,mem_compl.mp i.property]

theorem mate_inv (e : S ≃ ↥(Sᶜ)) : Function.Involutive (mate S e) := by
  intro i
  by_cases hi : i ∈ S
  · rw [mate_left S e ⟨i,hi⟩,mate_right,Equiv.symm_apply_apply]
  · rw [mate_right S e ⟨i,mem_compl.mpr hi⟩,mate_left,Equiv.apply_symm_apply]

theorem mate_mem (e : S ≃ ↥(Sᶜ)) (i : U) : mate S e i ∈ S ↔ i ∉ S := by
  by_cases hi : i ∈ S
  · rw [mate_left S e ⟨i,hi⟩]
    simp [hi, mem_compl.mp (e ⟨i,hi⟩).property]
  · rw [mate_right S e ⟨i,mem_compl.mpr hi⟩]
    simp [hi,(e.symm ⟨i,mem_compl.mpr hi⟩).property]

theorem mate_count {a b : S} {c d : ↥(Sᶜ)} (F : Family k a b c d) (i j : U)
    (h : (i ∈ S ↔ j ∉ S)) :
    (∑ t, (if mate S (F.run t) i = j then 1 else 0 : ℕ)) * k = factors k := by
  by_cases hi : i ∈ S
  · have hj := mem_compl.mpr (h.mp hi)
    simpa only [← Subtype.val_inj,mate_left S _ ⟨i,hi⟩] using
      F.marginal ⟨i,hi⟩ ⟨j,hj⟩
  have hj : j ∈ S := by by_contra hn; exact hi (h.mpr hn)
  have eq (t) : mate S (F.run t) i = j ↔ F.run t ⟨j,hj⟩ = ⟨i,mem_compl.mpr hi⟩ := by
    rw [mate_right S _ ⟨i,mem_compl.mpr hi⟩,← Equiv.eq_symm_apply,eq_comm]
    exact ⟨fun he => Subtype.ext he,fun he => congrArg Subtype.val he⟩
  simp_rw [eq]
  exact F.marginal _ _

structure Column (G : Groups A) (v : Fin n) where
  run : Fin (factors k) → Fin (2*k) → Fin (2*k)
  inv : ∀ t, Function.Involutive (run t)
  flip : ∀ t i, A (run t i) v = -A i v
  marginal : ∀ i j, A i v ≠ A j v →
    (∑ t, (if run t i = j then 1 else 0 : ℕ)) * k = factors k
  straight : Fin (factors k)
  crossed : Fin (factors k)
  distinct : straight ≠ crossed
  config : ∀ p ∈ crossings A G.x G.y G.ref, v ∈ G.group p →
    run straight G.x = G.y ∧ run straight p.1 = p.2 ∧
    run crossed G.x = p.2 ∧ run crossed p.1 = G.y

theorem column (h : Balanced A) (hk : 2 ≤ k) (G : Groups A) (v : Fin n) :
    Nonempty (Column G v) := by
  let X := side A G.x v
  have hx : X.card = k := side_card h _ _
  have hy : Xᶜ.card = k := by rw [card_compl,hx,Fintype.card_fin]; omega
  have sel : ∃ a : X, ∃ b : X, ∃ c : ↥(Xᶜ), ∃ d : ↥(Xᶜ), a ≠ b ∧ c ≠ d ∧
      ∀ p ∈ crossings A G.x G.y G.ref, v ∈ G.group p →
        a.val = G.x ∧ b.val = p.1 ∧ c.val = G.y ∧ d.val = p.2 := by
    by_cases hv : ∃ p ∈ crossings A G.x G.y G.ref, v ∈ G.group p
    · obtain ⟨p,hp,hv⟩ := hv
      obtain ⟨hm,hi,hj⟩ := mem_filter.mp ((G.valid p hp).1 hv)
      have hn := (mem_filter.mp hm).2
      have ha : G.x ∈ X := by simp [X,side]
      have hb : p.1 ∈ X := by simp [X,side,hi]
      have hc : G.y ∈ Xᶜ := by simp [X,side,Ne.symm hn]
      have hd : p.2 ∈ Xᶜ := by simp [X,side,hj,Ne.symm hn]
      obtain ⟨hl,hr⟩ := mem_product.mp hp
      refine ⟨⟨_,ha⟩,⟨_,hb⟩,⟨_,hc⟩,⟨_,hd⟩,
        fun he => (mem_erase.mp hl).1 (congrArg Subtype.val he.symm),
        fun he => (mem_erase.mp hr).1 (congrArg Subtype.val he.symm),?_⟩
      intro q hq hw
      have he : p = q := by
        by_contra hne
        exact disjoint_left.mp (G.disjoint p hp q hq hne) hv hw
      subst q
      exact ⟨rfl,rfl,rfl,rfl⟩
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < X.card by omega)
    obtain ⟨c,hc,d,hd,hcd⟩ := one_lt_card.mp (show 1 < Xᶜ.card by omega)
    exact ⟨⟨_,ha⟩,⟨_,hb⟩,⟨_,hc⟩,⟨_,hd⟩,fun e => hab (congrArg Subtype.val e),
      fun e => hcd (congrArg Subtype.val e),fun p hp hw => (hv ⟨p,hp,hw⟩).elim⟩
  obtain ⟨a,b,c,d,hab,hcd,hs⟩ := sel
  obtain ⟨F⟩ := family hk ((Fintype.card_coe X).trans hx) ((Fintype.card_coe Xᶜ).trans hy) hab hcd
  refine ⟨⟨fun t => mate X (F.run t),fun t => mate_inv _ _,?_,?_,F.straight,F.crossed,F.distinct,?_⟩⟩
  · intro t i
    have hm := mate_mem X (F.run t) i
    have mem (z) : z ∈ X ↔ A z v = A G.x v := by simp [X,side]
    rw [mem,mem] at hm
    rcases h.signs i v with hi|hi <;> rcases h.signs (mate X (F.run t) i) v with hj|hj <;> rcases h.signs G.x v with hq|hq <;> omega
  · intro i j hn
    apply mate_count X F
    simp only [X,side,mem_filter,mem_univ,true_and]
    rcases h.signs i v with hi|hi <;> rcases h.signs j v with hj|hj <;>
      rcases h.signs G.x v with hx|hx <;> omega
  intro p hp hv
  obtain ⟨ha,hb,hc,hd⟩ := hs p hp hv
  rw [← ha,← hb,← hc,← hd]
  simp [mate_left,F.fst,F.snd,F.fst',F.snd']

end BrualdiShen.Long.Reserves
