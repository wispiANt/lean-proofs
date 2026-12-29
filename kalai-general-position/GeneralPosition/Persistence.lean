module

public import GeneralPosition.Circuit
public import GeneralPosition.Freeze

@[expose] public section

open Filter Topology Module
namespace Cascade.Failure
open Generic Degree
noncomputable section
variable {d r k : ℕ} (f : Failure d r k)

def vectors (q : Data f.V ↥f.U f.E) (b : Fin r) (u : ↥f.U) := q.1 b (q.2 u)

theorem uniform_labels (b : Fin r) (S : Finset ↥f.U) :
    UniformRow (f.vectors f.data b) S := by
  intro T _ ht
  let L := (T : Set ↥f.U).image Subtype.val
  have hn : L.ncard ≤ rowRank (f.A b) := by
    apply le_trans Set.ncard_image_le
    rw [Set.ncard_coe_finset,← (f.pack.supp b).rank]
    exact ht
  have hi := f.label_independent b L (by rintro _ ⟨u,_,rfl⟩; exact u.property) hn
  let g : ↥T → ↥L := fun j => ⟨j.val.val,j.val,j.property,rfl⟩
  exact hi.comp g fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun u : ↥L => u.val) h))

def positiveDep (b : Fin r) (S : Finset ↥f.U)
    (q : Data f.V ↥f.U f.E) (w : ↥S → ℝ) :=
  (∀ j, 0 ≤ w j) ∧ ∑ j, w j • f.vectors q b j.val = 0

theorem persist (b : Fin r) (S : Finset ↥f.U)
    (hs : S.card ≤ rowRank (f.A b) + 1) :
    ∀ᶠ q in 𝓝 f.data, ∀ w, f.positiveDep b S q w → w ≠ 0 →
      Circuit (f.vectors f.data b) S := by
  classical
  by_cases hc : Circuit (f.vectors f.data b) S
  · exact Eventually.of_forall fun _ _ _ _ => hc
  have hz : ∀ w, f.positiveDep b S f.data w → w = 0 := by
    intro w hw
    by_contra hn
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
    let c := fun u => if h : u ∈ S then w ⟨u,h⟩ else 0
    have hp (u) (hu : u ∈ S) : 0 ≤ c u := by simpa [c,hu] using hw.1 ⟨u,hu⟩
    have he : ∑ u ∈ S, c u • f.vectors f.data b u = 0 := by
      rw [← Finset.sum_coe_sort]
      simpa [c] using hw.2
    obtain ⟨A,ha,_,hA⟩ := (f.uniform_labels b S).extract hp he j.property
      (by simpa [c] using (hw.1 j).lt_of_ne (Ne.symm hj))
    have heq := Finset.eq_of_subset_of_card_le ha
      (by rw [hA.1,(f.pack.supp b).rank]; exact hs)
    exact hc (heq ▸ hA)
  have hclosed : IsClosed {z : Data f.V ↥f.U f.E × (↥S → ℝ) |
      f.positiveDep b S z.1 z.2} := by
    unfold positiveDep vectors
    rw [Set.ofPred_and]
    apply IsClosed.inter
    · exact isClosed_le (f := fun _ => (0 : ↥S → ℝ)) continuous_const continuous_snd
    apply isClosed_eq _ continuous_const
    apply continuous_finsetSum
    intro j _
    fun_prop
  have h := stable_homogeneous (f.positiveDep b S) hclosed (by
    intro q w hw t ht
    refine ⟨fun j => mul_nonneg ht.le (hw.1 j), ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,← Finset.smul_sum,hw.2,smul_zero]) hz
  exact h.mono fun _ hq w hw hn => (hn (hq w hw)).elim

def Persists (q : Data f.V ↥f.U f.E) : Prop :=
  ∀ b S, S.card ≤ rowRank (f.A b) + 1 →
    ∀ w, f.positiveDep b S q w → w ≠ 0 → Circuit (f.vectors f.data b) S

theorem persists_near : ∀ᶠ q in 𝓝 f.data, f.Persists q := by
  let _ := f.finite.fintype
  apply eventually_all.mpr
  intro b
  apply eventually_all.mpr
  intro S
  by_cases hs : S.card ≤ rowRank (f.A b) + 1
  · exact (f.persist b S hs).mono (fun _ h _ => h)
  exact Eventually.of_forall fun _ h => (hs h).elim

variable {f} {J : Finset f.Slot} (l : Order J ↥f.U) (a : ↥J → Fin r) (b : Fin r)

def assigned : Finset ↥f.U :=
  (Finset.univ.filter fun j => a j = b).map
    ⟨fun j => l (some j),fun _ _ h => Option.some.inj (l.injective h)⟩

theorem deleted_not_assigned : l none ∉ assigned l a b := by
  intro h
  obtain ⟨j,_,he⟩ := Finset.mem_map.mp h
  have : some j = none := l.injective he
  contradiction

theorem assigned_le (ha : admissible J Sigma.fst a) :
    (assigned l a b).card ≤ rowRank (f.A b) := by
  rw [assigned,Finset.card_map,← Fintype.card_subtype]
  exact (ha b).trans_eq (f.fibre_count b)

theorem original_circuit {q : Data f.V ↥f.U f.E} (hp : f.Persists q)
    (ha : admissible J Sigma.fst a) (w : f.Slot → ℝ) (hw : ∀ j ∈ J, 0 ≤ w j)
    (he : f.vectors q b (l none) +
      ∑ j : ↥J, (if a j = b then w j.val else 0) • f.vectors q b (l (some j)) = 0) :
    Circuit (f.vectors f.data b) (insert (l none) (assigned l a b)) := by
  classical
  let S := insert (l none) (assigned l a b)
  let c : ↥f.U → ℝ := fun u => (l.symm u).elim 1 (fun j => w j.val)
  have h0 : c (l none) = 1 := by simp [c]
  have hs : S.card ≤ rowRank (f.A b) + 1 := by
    rw [Finset.card_insert_of_notMem (deleted_not_assigned l a b)]
    exact Nat.succ_le_succ (assigned_le l a b ha)
  apply hp b S hs (fun u => c u.val)
  · constructor
    · intro j
      change 0 ≤ c j.val
      unfold c
      cases l.symm j.val with
      | none => exact zero_le_one
      | some t => exact hw _ t.property
    rw [Finset.sum_coe_sort S (fun u => c u • f.vectors q b u),
      Finset.sum_insert (deleted_not_assigned l a b),h0,one_smul,assigned,
      Finset.sum_map,Finset.sum_filter]
    refine Eq.trans (congrArg (_ + ·) (Finset.sum_congr rfl ?_)) he
    intro j _
    change (if a j = b then c (l (some j)) • f.vectors q b (l (some j)) else 0) = _
    simp [c,ite_smul]
  · intro hz
    have ht : c (l none) = 0 := congrFun hz ⟨l none,Finset.mem_insert_self ..⟩
    exact one_ne_zero (h0.symm.trans ht)

open Matrix

theorem supported {e : f.V ≃ₗ[ℝ] (↥(Jᶜ) → ℝ)} {p : Params f.Slot ↥f.U}
    (h : f.NoMotion (decode e p)) (hp : f.Persists (decode e p))
    {y : f.Slot → ℝ} (hn : contribution Sigma.fst p y b l a ≠ 0) :
    Circuit (f.vectors f.data b) (insert (l none) (assigned l a b)) ∧
      (assigned l a b).card = rowRank (f.A b) := by
  classical
  let M := minor Sigma.fst p l a
  let z := -offer J Sigma.fst p (l none) b
  let w := M⁻¹ *ᵥ z
  have ht : near J M z y := by
    by_contra ha
    exact hn (ite_eq_right ha)
  have hd : M.det ≠ 0 := by
    intro hz
    apply hn
    change localTerm J M z y = 0
    simp [localTerm,hz]
  have hw : ∀ j ∈ J, 0 ≤ w j :=
    fun j hj => (ht j hj).elim le_of_lt (fun h => h.1.ge)
  have hz : M *ᵥ w = z := by
    unfold w
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]
  have hA := original_circuit l a b hp (necessary Sigma.fst p hd) w hw
    (deleted_weights e p l (labels l) (labels_apply l) a b w h hw hz)
  have hs := hA.1
  rw [Finset.card_insert_of_notMem (deleted_not_assigned l a b),(f.pack.supp b).rank] at hs
  exact ⟨hA,Nat.succ.inj hs⟩

theorem expansion [Fintype ↥f.U] (hJ : Jᶜ.card = transverse f.X f.x) :
    ∃ (s : Order J ↥f.U → Signs J (Fin r)) (p : Params f.Slot ↥f.U),
      (∀ l, 0 < frozen Sigma.fst l (s l) p) ∧
      (∀ q : Params f.Slot ↥f.U, ∀ i ∈ Jᶜ,
        ∑ l, frozen Sigma.fst l (s l) q * q.2 (l none) i = 0) ∧
      ∀ l b, ∃ u : Signs J (Fin r),
        (∀ q : Params f.Slot ↥f.U, frozen Sigma.fst l (s l) q = frozen Sigma.fst l u q) ∧
        ∀ a, u a ≠ none →
          Circuit (f.vectors f.data b) (insert (l none) (assigned l a b)) ∧
          (assigned l a b).card = rowRank (f.A b) := by
  classical
  let _ : Nonempty (Fin r) := ⟨⟨0,by have := f.hr; omega⟩⟩
  let e : f.V ≃ₗ[ℝ] (↥(Jᶜ) → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [f.vdim,Module.finrank_pi,Fintype.card_coe,hJ])
  obtain ⟨q,hq⟩ := decode_onto e f.data
  have ht := (decode_continuous e).continuousAt (x := q)
  rw [ContinuousAt,hq] at ht
  obtain ⟨p,⟨hm,hp⟩,hd⟩ := mem_closure_iff_nhds.mp
    (dense_detect (J := J) Sigma.fst q) _ (ht (inter_mem f.stable_no_motion f.persists_near))
  have hc := Detect.complete Sigma.fst hd (fun i => by
    rw [f.fibre_count,hJ]; exact (f.rank_lt i).le)
  obtain ⟨s,y,hs,he,hu⟩ := frozen_balance e p hm hc hd
  refine ⟨s,p,hs,he,fun l b => ?_⟩
  obtain ⟨u,heq,ha⟩ := hu l b
  exact ⟨u,heq,fun a h => supported l a b hm hp (ha a h)⟩

end
end Cascade.Failure
