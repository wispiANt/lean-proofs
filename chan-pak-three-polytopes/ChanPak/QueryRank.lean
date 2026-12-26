module

public import ChanPak.Presentation
public import ChanPak.Counting3DM

import all PaperLib.Computability.CountingComplexity.CountingProblems

@[expose] public section


/-! Reading a unary order and ranking the edges in a 3DM adjacency bitmap. -/
open Computability PaperLib.Computability
namespace ChanPak.Counting
namespace Rank
noncomputable section
def cube (k : ℕ) := k*k*k
def width (k : ℕ) := k+1+cube k

theorem width_strict : StrictMono width := by
  intro a b h
  exact Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_right h 1)
    (Nat.mul_le_mul (Nat.mul_le_mul h.le h.le) h.le)

def idx {k : ℕ} (e : Triple k) := (e.1.val*k+e.2.1.val)*k+e.2.2.val

theorem idx_spec {k : ℕ} (e : Triple k) :
    idx e < cube k ∧ idx e / (k*k) % k = e.1.val ∧
    idx e / k % k = e.2.1.val ∧ idx e % k = e.2.2.val := by
  obtain ⟨x,y,z⟩ := e
  have hk := Nat.zero_lt_of_lt x.isLt
  have hxy : x.val*k + y.val < k*k := by
    have h := Nat.mul_le_mul_right k x.isLt
    rw [Nat.succ_mul] at h
    omega
  have hdiv : (x.val*k + y.val)*k + z.val < k*k*k := by
    have h := Nat.mul_le_mul_right k hxy
    rw [Nat.succ_mul] at h
    omega
  have he : idx (x,y,z) / k = x.val*k+y.val := by
    change ((x.val*k+y.val)*k+z.val) / k = _
    rw [Nat.mul_comm _ k, Nat.mul_add_div hk, Nat.div_eq_of_lt z.isLt, Nat.add_zero]
  refine ⟨hdiv,?_,?_,?_⟩
  · rw [← Nat.div_div_eq_div_mul,he,Nat.mul_comm _ k,Nat.mul_add_div hk,
        Nat.div_eq_of_lt y.isLt,Nat.add_zero,Nat.mod_eq_of_lt x.isLt]
  · rw [he,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt y.isLt]
  · simp [idx,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt z.isLt]

theorem inj {k : ℕ} : Function.Injective (idx (k := k)) := by
  intro a b h
  obtain ⟨_,ha,hb,hc⟩ := idx_spec a
  rw [h] at ha hb hc
  obtain ⟨_,hd,he,hf⟩ := idx_spec b
  exact Prod.ext (Fin.ext (ha.symm.trans hd)) (Prod.ext (Fin.ext (hb.symm.trans he))
    (Fin.ext (hc.symm.trans hf)))

def bit (H : ThreeDMHypergraph) (i : ℕ) :=
  (encodeThreeDMHypergraph H).getD (H.k+1+i) false

theorem bit_idx (H : ThreeDMHypergraph) (e : Triple H.k) :
    bit H (idx e) = decide (e ∈ H.edges) := by
  have hk := Nat.zero_lt_of_lt e.1.isLt
  obtain ⟨hlt,hx,hy,hz⟩ := idx_spec e
  have ht : (encodeUnaryToken H.k).length = H.k+1 := by simp [encodeUnaryToken]
  unfold cube at hlt
  unfold bit
  rw [encodeThreeDMHypergraph_def, List.getD_eq_getElem _ _ (by simp only [List.length_append, ht, List.length_map, List.length_range]; omega), List.getElem_append_right (by omega),
    List.getElem_map, List.getElem_range]
  simp only [ht,Nat.add_sub_cancel_left,dite_eq_right hk.ne']
  rw [show ((⟨idx e / (H.k * H.k) % H.k, Nat.mod_lt _ hk⟩, ⟨idx e / H.k % H.k, Nat.mod_lt _ hk⟩, ⟨idx e % H.k, Nat.mod_lt _ hk⟩) : Triple H.k) = e from Prod.ext (Fin.ext hx) (Prod.ext (Fin.ext hy) (Fin.ext hz))]

def slots (H : ThreeDMHypergraph) := H.edges.image idx
theorem slots_card (H : ThreeDMHypergraph) : (slots H).card = H.edges.card :=
  Finset.card_image_of_injective _ inj

theorem bit_spec (H : ThreeDMHypergraph) (i : ℕ) (hi : i < cube H.k) :
    bit H i = true ↔ i ∈ slots H := by
  have he : ∃ e : Triple H.k, idx e = i := by
    let f : Triple H.k → Fin (cube H.k) := fun e => ⟨idx e,(idx_spec e).1⟩
    have hf : Function.Bijective f := by
      apply (Fintype.bijective_iff_injective_and_card f).mpr
      exact ⟨fun _ _ h => inj (congrArg Fin.val h), by
        simp [Triple,cube,Nat.mul_assoc]⟩
    obtain ⟨e,r⟩ := hf.2 ⟨i,hi⟩
    exact ⟨e,congrArg Fin.val r⟩
  obtain ⟨e,rfl⟩ := he
  rw [bit_idx,decide_eq_true_eq,slots,Finset.mem_image]
  exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨x,h,hx⟩ => inj hx ▸ h⟩

def before (H : ThreeDMHypergraph) (i : ℕ) :=
  ((slots H).filter (fun j => j < i)).card

theorem before_count (H : ThreeDMHypergraph) (i : ℕ) (hi : i ≤ cube H.k) :
    ((List.range i).filter (bit H)).length = before H i := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
    List.toFinset_range, before]
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_range]
  by_cases h : j < i
  · simp [h,bit_spec H j (h.trans_le hi)]
  · simp [h]

theorem last (H : ThreeDMHypergraph) : before H (cube H.k) = H.edges.card := by
  unfold before
  rw [Finset.filter_true_of_mem,slots_card]
  intro j hj
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hj
  exact (idx_spec e).1

end
end Rank
end ChanPak.Counting
