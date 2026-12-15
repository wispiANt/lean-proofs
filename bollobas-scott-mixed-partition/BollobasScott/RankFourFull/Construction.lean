module

public import BollobasScott.RankFourFull.EdgeMass

@[expose] public section

namespace BollobasScott.RankFour.Full
noncomputable section
open Finset Reserve Hub
attribute [local instance] Block.fin
set_option maxHeartbeats 3200000
variable {V : Type} [DecidableEq V]

variable [Fintype V] {F M : Hypergraph V} {A D U : Finset V}

/-- A successful search produces a single block law for both colors. -/
theorem BlockPacking.realize_pos (pack : BlockPacking A U M) (avoid : Disjoint A D)
    (s : State V) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (lo : red F M A U s t ≤ target 2 F)
    (hi : red F M A U (reverse s) (-t) ≤ target 2 F) : PairLaw F D := by
  obtain ⟨a,b,c⟩ := shift_bounds ht
  obtain ⟨P,real,neg,marg,wit⟩ := pack ((1-slow t)/2) ((1-fast t)/2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨R,ind,size,eq⟩ := real code code_inj
  refine ⟨R,s,ind,fun B hB => ⟨(size B hB).1,avoid.mono_left (size B hB).2⟩,?_⟩
  suffices ∀ i, avg R s (load F (code i)) ≤ target 2 F by
    intro i
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl|rfl
    · exact this true
    · exact this false
  intro i
  let z := if i then t else -t
  let w := if i then s else reverse s
  have hz : |z| ≤ 1 := by cases i <;> simp [z,abs_of_nonneg ht.1,ht.2]
  have cap : red F M A U w z ≤ target 2 F := by cases i; exact hi; exact lo
  have single (v) : mass P i {v} =
      if v ∈ U then (1-fast z)/2 else (1-slow z)/2 := by
    rw [marg]
    by_cases m : v ∈ U <;> cases i <;> simp [z,m,prob,slow_neg,fast_neg] <;> ring
  rw [avg_load]
  refine le_trans (sum_le_sum fun e _ => ?_) cap
  rw [eq,solid_hub]
  have m : mass P i (e ∩ A) ≤ 1/(2:ℝ)^(e ∩ A).card * factors M A U e z := by
    unfold factors
    split
    next mark =>
      obtain ⟨x,hx,y,hy,xy,g⟩ := wit e mark
      refine marked_mass neg i hz single ⟨x,hx,y,hy,xy,?_⟩
      rw [g]
      cases i <;> simp [z,slow_neg,max_eq_left a,max_eq_right (neg_nonpos.mpr a)]
      ring
    exact ordinary_mass neg i single _
  apply le_trans (mul_le_mul_of_nonneg_right m
    (mul_nonneg (by positivity) (hub_nonneg _ _)))
  rw [Nat.cast_ofNat,← card_sdiff_add_card_inter e A,pow_add]
  unfold w
  exact le_of_eq (by ring)

theorem BlockPacking.realize (pack : BlockPacking A U M) (avoid : Disjoint A D)
    (s : State V) {t : ℝ} (ht : |t| ≤ 1)
    (lo : red F M A U s t ≤ target 2 F)
    (hi : red F M A U (reverse s) (-t) ≤ target 2 F) : PairLaw F D := by
  rcases le_total 0 t with h|h
  · exact pack.realize_pos avoid s ⟨h,(abs_le.mp ht).2⟩ lo hi
  exact pack.realize_pos avoid (reverse s) (t := -t)
    ⟨neg_nonneg.mpr h,by linarith [(abs_le.mp ht).1]⟩ hi
    (by simpa only [reverse_twice,neg_neg] using lo)

/-- All combinatorial data used by the price estimates. -/
structure Layout (F M : Hypergraph V) (A U : Finset V) : Prop where
  sub : M ⊆ F
  rank : ∀ e ∈ F, e.card ≤ 4
  ord : ∀ e ∈ F, 1 ≤ (e ∩ A).card
  endpoints : (A \ U).card ≤ 2*M.card
  two : ∀ e ∈ M, 2 ≤ (e ∩ A).card
  sep : ∀ e ∈ F \ M, ((e ∩ A) ∩ U).card ≤ 1

structure Failure (F M : Hypergraph V) (A U : Finset V) (x : State V → ℝ) : Prop
    extends Layout F M A U where
  interior : ∀ s, |x s| < 1
  crossing : ∀ s, red F M A U s (x s) = red F M A U (reverse s) (-x s)
  strict : ∀ s, target 2 F < red F M A U s (x s)
  odd : ∀ s, x (reverse s) = -x s
  nz : ∃ s, tilt (x s) ≠ 0
  mono : ∀ i s, 0 ≤ deriv i (fun t => tilt (x t)) s

theorem failure_of_no_law (hr : ∀ e ∈ F, e.card ≤ 4)
    (out : ∀ e ∈ F, ¬ e ⊆ D) (bad : ¬ PairLaw F D) :
    ∃ M U x, Failure F M (univ \ D) U x := by
  let A := univ \ D
  obtain ⟨U,hu,M,hm,count,sep,pack⟩ := block_packing F A
  have ord (e) (he : e ∈ F) : 1 ≤ (e ∩ A).card := by
    obtain ⟨v,hv,hn⟩ := not_subset.mp (out e he)
    exact card_pos.mpr ⟨v,mem_inter.mpr ⟨hv,mem_sdiff.mpr ⟨mem_univ _,hn⟩⟩⟩
  have fail (s) (t) (ht : |t| ≤ 1) (lo : red F M A U s t ≤ target 2 F) :
      target 2 F < red F M A U (reverse s) (-t) :=
    lt_of_not_ge fun hi => bad (pack.realize disjoint_sdiff_self_left s ht lo hi)
  obtain ⟨x,hx,eq,strict,odd,_,nz,_,mono⟩ :=
    failed_crossing _ _ (red_ct F M A U) (red_endpoint M U ord)
      (red_inc F M A U) (red_fair F M A U) fail
  refine ⟨M,U,x,⟨⟨hm,hr,ord,?_,?_,?_⟩,hx,eq,strict,odd,nz,mono⟩⟩
  · change (A \ U).card ≤ _
    rw [card_sdiff_of_subset hu]
    omega
  · intro e he
    obtain ⟨_,_,_,_,pair⟩ := pack 0 0 le_rfl (by norm_num) le_rfl le_rfl
    obtain ⟨v,hv,w,hw,ne,_⟩ := pair e he
    exact one_lt_card.mpr ⟨v,hv,w,hw,ne⟩
  · intro e he
    exact (card_le_card (inter_subset_inter
      (inter_subset_left : e ∩ A ⊆ e) (Subset.refl U))).trans (sep e he)

end
end BollobasScott.RankFour.Full
