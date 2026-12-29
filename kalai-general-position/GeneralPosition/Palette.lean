module

public import GeneralPosition.Colours
public import GeneralPosition.Persistence

@[expose] public section

open Matrix
namespace Cascade.Failure
open Generic
noncomputable section
variable {d r k : ℕ} {f : Failure d r k} {J : Finset f.Slot}
  (g : ↥(Jᶜ) ↪ f.Slot) (p : Params f.Slot ↥f.U)
  (c : ↥f.U → ↥(Jᶜ)) (b : Fin r)

theorem assigned_owner (hg : ∀ i : f.Slot, i.1 = b → ∃ k, g k = i)
    (he : ∀ u i, evalRow J p u (g i) = if i = c u then 1 else 0)
    (l : Order J ↥f.U) (a : ↥J → Fin r) (hd : (minor Sigma.fst p l a).det ≠ 0) :
    ∀ u ∈ assigned l a b, (g (c u)).1 = b := by
  intro u hu
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hu
  change (g (c (l (some j)))).1 = b
  have ha := (Finset.mem_filter.mp hj).2
  by_contra hn
  apply hd
  apply det_eq_zero_of_column_eq_zero j.val
  intro i
  by_cases hi : i.1 = b
  · obtain ⟨k,rfl⟩ := hg i hi
    have hne : k ≠ c (l (some j)) := by rintro rfl; contradiction
    have hz := (he (l (some j)) k).trans (ite_eq_right hne)
    simpa [minor,matrix,Degree.assign,offer,ha,hi,evalRow] using hz
  simp [minor,matrix,Degree.assign,offer,ha,hi]

def Serves (f : Failure d r k) (owner : ↥f.U → Fin r) (t u : ↥f.U) (b : Fin r) :=
  ∃ A : Finset ↥f.U, u ∉ A ∧ Circuit (f.vectors f.data b) (insert u A) ∧
    ∀ v ∈ A, v ≠ t ∧ owner v = b

theorem serves_of_total [Fintype ↥f.U] (S : Order J ↥f.U → Signs J (Fin r))
    (hs : ∀ l, ∃ s : Signs J (Fin r),
      (∀ q : Params f.Slot ↥f.U, frozen Sigma.fst l (S l) q = frozen Sigma.fst l s q) ∧
      ∀ a, s a ≠ none → Circuit (f.vectors f.data b) (insert (l none) (assigned l a b)) ∧
          (assigned l a b).card = rowRank (f.A b))
    (hg : ∀ i : f.Slot, i.1 = b → ∃ k, g k = i)
    (t u : ↥f.U) (k : ↥(Jᶜ)) (hk : u = t ∨ (g k).1 ≠ b)
    (he : ∀ v i, evalRow J p v (g i) = if i = Function.update c t k v then 1 else 0)
    (hn : total Sigma.fst S u p ≠ 0) :
    f.Serves (fun v => (g (c v)).1) t u b := by
  obtain ⟨l,hl,hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hu := (Finset.mem_filter.mp hl).2
  obtain ⟨s,hs',ha⟩ := hs l
  rw [hs'] at hw
  obtain ⟨a,_,hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  have hc := (ha a (fun hz => hd (by simp [hz,factor]))).1
  have ho := assigned_owner g p _ b hg he l a (right_ne_zero_of_mul hd)
  have hn' := deleted_not_assigned l a b
  rw [hu] at hc hn'
  refine ⟨_,hn',hc,fun v hv => ?_⟩
  have ht : v ≠ t := by
    rintro rfl
    rcases hk with rfl|hk
    · exact hn' hv
    exact hk (by simpa using ho v hv)
  exact ⟨ht,by simpa [ht] using ho v hv⟩

variable (f)

def slots (R : Finset (Fin r)) : Finset f.Slot :=
  Finset.univ.filter fun s => s.1 ∈ R

theorem slots_card (R : Finset (Fin r)) :
    (f.slots R).card = ∑ i ∈ R, rowRank (f.A i) := by
  have h := Finset.sum_fiberwise_of_maps_to (s := f.slots R) (t := R) (g := Sigma.fst)
    (fun _ hs => (Finset.mem_filter.mp hs).2) (fun _ => 1 : f.Slot → ℕ)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← f.fibre_count i,Fintype.card_subtype]
  congr 1
  ext s
  simp only [slots,Finset.mem_filter,Finset.mem_univ,true_and]
  exact and_iff_right_of_imp (fun he => he.symm ▸ hi)

theorem palette [Fintype ↥f.U] (R : Finset (Fin r))
    (hr : ∑ i ∈ R, rowRank (f.A i) ≤ transverse f.X f.x) (t : ↥f.U) :
    ∃ owner : ↥f.U → Fin r, (∀ b ∈ R, f.Serves owner t t b) ∧
      ∀ D ⊆ R, ∃ T : Finset ↥f.U, t ∉ T ∧
        transverse f.X f.x ≤ T.card + ∑ i ∈ D, rowRank (f.A i) ∧
        ∀ u ∈ T, owner u ∉ D ∧ ∀ b ∈ D, f.Serves owner t u b := by
  classical
  obtain ⟨J,hJ,hn⟩ := f.frame_exists
  obtain ⟨G,hG,_,hsize⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (f.slots R)) ((f.slots_card R).trans_le hr)
    (by rw [← hJ]; exact Finset.card_le_univ _ |>.trans_eq Finset.card_univ.symm)
  let e : ↥(Jᶜ) ≃ ↥G := Fintype.equivOfCardEq (by simp only [Fintype.card_coe,hJ,hsize])
  let g : ↥(Jᶜ) ↪ f.Slot := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hg (b) (hb : b ∈ R) (i : f.Slot) (hi : i.1 = b) : ∃ k, g k = i := by
    have him : i ∈ G := hG (by simp [slots,hi,hb])
    exact ⟨e.symm ⟨i,him⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,him⟩)⟩
  obtain ⟨S,p,hp,he,hs⟩ := expansion (f := f) hJ
  let l : Order J ↥f.U := Fintype.equivOfCardEq (by
    rw [Fintype.card_option,Fintype.card_coe,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,hn])
  have ht : 0 < total Sigma.fst S t p := by
    apply Finset.sum_pos (fun i _ => hp i)
    exact ⟨l.trans (Equiv.swap (l none) t),by simp⟩
  have : Nonempty ↥(Jᶜ) := by
    have h := f.transverse_ge_two
    obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < Jᶜ.card by omega)
    exact ⟨⟨k,hk⟩⟩
  obtain ⟨c,hc⟩ := coloured Sigma.fst S t g ⟨p,ht.ne'⟩ he
  choose q hq hv u hu hcol hw using hc
  let owner := fun v => (g (c v)).1
  refine ⟨owner,fun b hb => ?_,fun D hD => ?_⟩
  · let k := Classical.arbitrary ↥(Jᶜ)
    exact serves_of_total g (q k) c b S (fun l => hs l b) (hg b hb) t t k
      (Or.inl rfl) (hv k) (hq k)
  let K := Finset.univ.filter fun k => (g k).1 ∉ D
  have hi : Function.Injective u := Function.LeftInverse.injective hcol
  refine ⟨K.image u,by simp [hu],?_,?_⟩
  · rw [Finset.card_image_of_injective _ hi,← f.slots_card D,← hJ]
    have hn := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun k => (g k).1 ∈ D)
    rw [Finset.card_univ,Fintype.card_coe] at hn
    have hl : (Finset.univ.filter fun k => (g k).1 ∈ D).card ≤ (f.slots D).card :=
      Finset.card_le_card_of_injOn g (fun k hk => by
        simp only [slots,Finset.mem_coe,Finset.mem_filter,Finset.mem_univ] at hk ⊢; exact hk) g.injective.injOn
    unfold K
    omega
  intro v hv'
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hv'
  have hnot := (Finset.mem_filter.mp hk).2
  refine ⟨by simpa [owner,hcol] using hnot,fun b hb => ?_⟩
  exact serves_of_total g (q k) c b S (fun l => hs l b) (hg b (hD hb)) t (u k) k
    (Or.inr (fun h => hnot (h.symm ▸ hb))) (hv k) (hw k)

end
end Cascade.Failure
