module
public import Loom.Defs
public section
namespace Loom
open Finset
variable {V : Type} [DecidableEq V] {r : ℕ} {H : Family V}

/-- Degree sums count all incidences over the chosen point set. -/
theorem degree_count (H : Family V) (s : Finset V) :
    ∑ v ∈ s, (H.filter (v ∈ ·)).card = ∑ e ∈ H, (s ∩ e).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => sum_ite_mem s e (fun _ => 1) |>.trans (by simp)

/-- A line avoiding a point bounds its degree. Linear intersection makes
the traces of that point's lines on the avoiding line pairwise disjoint. -/
theorem degree_bound (size : ∀ e ∈ H, e.card = r)
    (lin : ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card = 1)
    (v : V) (avoid : ∃ e ∈ H, v ∉ e) : (H.filter (v ∈ ·)).card ≤ r := by
  obtain ⟨f,hf,hvf⟩ := avoid
  let S := H.filter (v ∈ ·)
  let F (e : Finset V) := e ∩ f
  have hd : (S : Set (Finset V)).PairwiseDisjoint F := by
    intro e he g hg hne
    obtain ⟨he,hve⟩ := mem_filter.mp he
    obtain ⟨hg,hvg⟩ := mem_filter.mp hg
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨hxe,hxf⟩ := mem_inter.mp hx
    have eq := card_le_one.mp (lin e he g hg hne).le x
      (mem_inter.mpr ⟨hxe,(mem_inter.mp hy).1⟩) v (mem_inter.mpr ⟨hve,hvg⟩)
    exact hvf (eq ▸ hxf)
  have sub : S.biUnion F ⊆ f := by
    intro x hx
    obtain ⟨e,_,h⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp h).2
  have each (e) (he : e ∈ S) : (F e).card = 1 := by
    obtain ⟨he,hve⟩ := mem_filter.mp he
    exact lin e he f hf fun h => hvf (h ▸ hve)
  have b := card_le_card sub
  rw [card_biUnion hd,sum_congr rfl each,size f hf] at b
  simpa using b

/-- Equality in the incidence bound for an intersecting linear family. -/
theorem linear_plane (hr : 2 ≤ r) (size : ∀ e ∈ H, e.card = r)
    (lin : ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card = 1)
    {w : Finset V → ℝ} (mass : threshold r ≤ ∑ e ∈ H, w e)
    (cap : ∀ v, load H w v ≤ 1) (small : ∀ e ∈ H, w e ≤ 1/(r : ℝ)) :
    Plane r H := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have rp : (0 : ℝ) < r := by linarith
  have big : 1 < threshold r := by
    unfold threshold
    linarith [show (0 : ℝ) < 1/r by positivity]
  have avoid (v : V) : ∃ e ∈ H, v ∉ e := by
    by_contra! h
    have hh : load H w v = ∑ e ∈ H, w e :=
      sum_congr rfl fun e he => ite_eq_left (h e he)
    exact (not_le_of_gt big) (mass.trans (hh ▸ cap v))
  have lower : r*(r-1)+1 ≤ H.card := by
    have b := mass.trans (sum_le_sum small)
    rw [sum_const,nsmul_eq_mul,threshold] at b
    have rr : (r : ℝ)*((r : ℝ)-1)+1 ≤ H.card := by
      field_simp at b
      linarith only [b]
    exact_mod_cast (show ((r*(r-1)+1 : ℕ) : ℝ) ≤ H.card by
      push_cast [Nat.cast_sub (by omega : 1 ≤ r)]; exact rr)
  have deg (v : V) : (H.filter (v ∈ ·)).card ≤ r := degree_bound size lin v (avoid v)
  have count (e) (he : e ∈ H) :
      ∑ v ∈ e, (H.filter (v ∈ ·)).card = r + (H.card-1) := by
    rw [degree_count, ← add_sum_erase _ _ he, inter_self, size e he]
    have aux (f) (hf : f ∈ H.erase e) : (e ∩ f).card = 1 :=
      lin e he f (mem_erase.mp hf).2 (mem_erase.mp hf).1.symm
    rw [sum_congr rfl aux, sum_const, smul_eq_mul, mul_one, card_erase_of_mem he]
  have arith : r*(r-1)+r = r*r := by rw [← Nat.mul_succ, show (r-1).succ = r by omega]
  have hc : H.card = r*(r-1)+1 := by
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < H.card by omega)
    have hh := sum_le_sum (s := e) fun v _ => deg v
    rw [count e he,sum_const,smul_eq_mul,size e he] at hh
    omega
  have regular (v) (hv : v ∈ active H) : (H.filter (v ∈ ·)).card = r := by
    obtain ⟨e,he,hve⟩ := mem_biUnion.mp hv
    have heq : ∑ u ∈ e, (H.filter (u ∈ ·)).card = ∑ _u ∈ e, r := by
      rw [count e he,sum_const,smul_eq_mul,size e he]
      omega
    exact (sum_eq_sum_iff_of_le fun u _ => deg u).mp heq v hve
  have pc : (active H).card = r*(r-1)+1 := by
    have inc := degree_count H (active H)
    have each (e) (he : e ∈ H) : (active H ∩ e).card = r := by
      have sub : e ⊆ active H := fun _ hx => mem_biUnion.mpr ⟨e,he,hx⟩
      rw [inter_eq_right.mpr sub, size e he]
    rw [sum_congr rfl regular,sum_congr rfl each,sum_const,sum_const,
      smul_eq_mul,smul_eq_mul,hc] at inc
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r) inc
  refine ⟨pc,hc,size,lin,?_⟩
  intro v hv u hu hne
  let S := H.filter (v ∈ ·)
  let F := fun e : Finset V => e.erase v
  have unique (e) (he : e ∈ S) (f) (hf : f ∈ S) (x) (hx : x ∈ F e) (hy : x ∈ F f) :
      e = f := by
    obtain ⟨he,hve⟩ := mem_filter.mp he
    obtain ⟨hf,hvf⟩ := mem_filter.mp hf
    by_contra h
    exact (mem_erase.mp hx).1 (card_le_one.mp (lin e he f hf h).le x
      (mem_inter.mpr ⟨(mem_erase.mp hx).2,(mem_erase.mp hy).2⟩) v
      (mem_inter.mpr ⟨hve,hvf⟩))
  have hd : (S : Set (Finset V)).PairwiseDisjoint F := fun e he f hf h =>
    disjoint_left.mpr fun x hx hy => h (unique e he f hf x hx hy)
  have sub : S.biUnion F ⊆ (active H).erase v := by
    intro x hx
    obtain ⟨e,he,hxe⟩ := mem_biUnion.mp hx
    obtain ⟨hne',hxe⟩ := mem_erase.mp hxe
    exact mem_erase.mpr ⟨hne',mem_biUnion.mpr ⟨e,(mem_filter.mp he).1,hxe⟩⟩
  have each (e) (he : e ∈ S) : (F e).card = r-1 := by
    obtain ⟨he,hve⟩ := mem_filter.mp he
    exact (card_erase_of_mem hve).trans (by rw [size e he])
  have all := eq_of_subset_of_card_le sub (by
    rw [card_biUnion hd,sum_congr rfl each,sum_const,smul_eq_mul,card_erase_of_mem hv,
      pc, Nat.add_sub_cancel,show S.card = r from regular v hv])
  obtain ⟨e,he,hue⟩ := mem_biUnion.mp (show u ∈ S.biUnion F by
    rw [all]; exact mem_erase.mpr ⟨hne.symm,hu⟩)
  refine ⟨e,⟨(mem_filter.mp he).1,(mem_filter.mp he).2,(mem_erase.mp hue).2⟩,?_⟩
  rintro f ⟨hf,hvf,huf⟩
  exact unique f (mem_filter.mpr ⟨hf,hvf⟩) e he u (mem_erase.mpr ⟨hne.symm,huf⟩) hue

end Loom
