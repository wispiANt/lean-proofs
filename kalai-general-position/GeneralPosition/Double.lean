module

public import GeneralPosition.Average

@[expose] public section

open Matrix Set
namespace Cascade.Generic
noncomputable section
variable {I B L : Type} [Fintype I] [DecidableEq I] [DecidableEq B]
  [Fintype B] [Fintype L] [DecidableEq L] (J : Finset I) (block : I → B)

def sample (v : L ↪ ↥(Jᶜ)) (p : Params I L) : Matrix L L ℝ :=
  Matrix.of fun i j => p.2 i (v j).val

theorem sample_dense (h : ∀ b, Fintype.card {i // block i = b} ≤ Jᶜ.card)
    (v : L ↪ ↥(Jᶜ)) :
    Dense {p : Params I L | Complete J block p ∧ (sample J v p).det ≠ 0} := by
  classical
  let T := {l : I → L // InjOn l ↑J} × {a : ↥J → B // admissible J block a}
  let V := fun t : Option T => fun p : Params I L =>
    t.elim (sample J v p).det (fun s => (matrix J block s.1.val p s.2.val).det)
  have hp (t : Option T) : LinePoly (V t) := by
    cases t with
    | some s => exact polynomial J block _ _
    | none =>
      apply LinePoly.det (sample J v)
      intro i j x y
      exact ⟨Polynomial.C (x.2 i (v j).val) + Polynomial.X * Polynomial.C (y.2 i (v j).val),
        fun t => by simp [sample]; ring⟩
  have hn (t : Option T) : ∃ p, V t p ≠ 0 := by
    cases t with
    | some s =>
      obtain ⟨σ,hσ⟩ := slots_of_size J block _ s.2.property
      exact completion J block _ s.1.property (fun b => room_of_size J block b (h b)) _ σ hσ
    | none =>
      let p : Params I L := (0,fun i j => if (v i).val = j then 1 else 0)
      have he : sample J v p = 1 := by
        ext i j
        simp [sample,p,Matrix.one_apply]
      exact ⟨p,show (sample J v p).det ≠ 0 by rw [he,det_one]; exact one_ne_zero⟩
  apply (LinePoly.simultaneous V hp hn).mono
  intro p hp
  exact ⟨fun lab hl a ha => hp (some (⟨lab,hl⟩,⟨a,ha⟩)),hp none⟩

end
end Cascade.Generic

namespace Cascade.Failure
open Generic
noncomputable section
variable {d r k : ℕ} (f : Failure d r k)

theorem double : 2 * transverse f.X f.x ≤ ∑ i, rowRank (f.A i) := by
  classical
  let _ := f.finite.fintype
  let _ : Nonempty (Fin r) := ⟨⟨0,by have := f.hr; omega⟩⟩
  by_contra! h
  obtain ⟨J,hJ,hn⟩ := f.frame_exists
  let e : f.V ≃ₗ[ℝ] (↥(Jᶜ) → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [f.vdim,Module.finrank_pi,Fintype.card_coe,hJ])
  have hL : Fintype.card ↥f.U ≤ Fintype.card ↥(Jᶜ) := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Fintype.card_coe,hJ,f.count]
    have := f.excess
    omega
  let v := Function.Embedding.nonempty_of_card_le hL |>.some
  have hd := sample_dense J Sigma.fst (fun i => by
    rw [f.fibre_count,hJ]; exact (f.rank_lt i).le) v
  obtain ⟨q,hq⟩ := decode_onto e f.data
  have ht := (decode_continuous e).continuousAt (x := q)
  rw [ContinuousAt,hq] at ht
  obtain ⟨p,hm,hc,hs⟩ := mem_closure_iff_nhds.mp (hd q) _ (ht f.stable_no_motion)
  obtain ⟨W,hw,he⟩ := joint_balance e p hm hc
  let M := sample J v p
  let u := M⁻¹ *ᵥ (fun _ => 1)
  have hu : M *ᵥ u = fun _ => 1 := by
    unfold u
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs),one_mulVec]
  let φ : f.V →ₗ[ℝ] ℝ := ∑ j, u j • (LinearMap.proj (v j)).comp e.toLinearMap
  have hφ (l : ↥f.U) : φ ((decode e p).2 l) = 1 := by
    rw [← show (M *ᵥ u) l = 1 from congrFun hu l]
    change φ (e.symm _) = ∑ j, p.2 l (v j).val * u j
    simp [φ,LinearMap.sum_apply,mul_comm]
  have hz := congrArg φ he
  simp only [map_sum,map_smul,hφ,smul_eq_mul,mul_one,map_zero] at hz
  let l : Order J ↥f.U := Fintype.equivOfCardEq (by
    rw [Fintype.card_option,Fintype.card_coe,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,hn])
  exact (Finset.sum_pos (fun i _ => hw i) ⟨l,Finset.mem_univ _⟩).ne' hz

end
end Cascade.Failure

theorem Cascade.Failure.at_least_four {d r k : ℕ} (f : Cascade.Failure d r k) : 4 ≤ r := by
  have h := f.at_least_three
  by_contra! hn
  have he : r = 3 := by omega
  subst r
  have hs := f.double
  rw [Fin.sum_univ_three] at hs
  have hp := f.pair (show (0:Fin 3) ≠ 1 by decide)
  have ht := f.rank_lt 2
  omega
