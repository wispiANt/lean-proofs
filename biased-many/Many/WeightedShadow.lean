module

-- Adapted from EF.WeightedShadow (Apache-2.0). Use local EF.Right.
public import Many.Layers

@[expose] public section

open Finset EMC
noncomputable section
namespace EF.Weighted
open ThreeWise (count degree layer_right total_degree nonsparse_degree count_le bin Cap)
variable {n k d : ℕ} {q : ℝ} {E : Family n} {p : Fin n}

def deg (q : ℝ) (E : Family n) (p : Fin n) := weight q (E.filter fun A => p ∈ A)

def rel (q : ℝ) (E : Family n) (k : ℕ) := weight q E / S q n k

theorem rel_nn (hq : 0 < q) (E : Family n) (k : ℕ) : 0 ≤ rel q E k :=
  div_nonneg (nonneg hq _) (S_pos hq _ _).le

theorem deg_last (q : ℝ) (F : Family (n+1)) : deg q F (Fin.last n) = q*weight q (present F) := by
  have e : F.filter (fun A => Fin.last n ∈ A) = (present F).image withLast := by
    ext A
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨ha,hp⟩
      obtain ⟨B,rfl|rfl⟩ := split_set A
      · exact (last_out B hp).elim
      exact ⟨B,mem_present.mpr ha,rfl⟩
    rintro ⟨B,hb,rfl⟩
    exact ⟨mem_present.mp hb,mem_insert_self _ _⟩
  unfold deg weight
  rw [e,sum_image withLast_inj.injOn,mul_sum]
  simp [withLast,card_insert_of_notMem (last_out _),pow_succ',show ∀ A : PointSet n,
    (liftSet A).card = A.card from fun A => card_map _]

theorem layers (q : ℝ) (E : Family n) (h : n ≤ k) :
    weight q E = ∑ i ∈ range (k+1), (count E i:ℝ)*q^i := by
  let L := fun i => layer i univ ∩ E
  have eq : E = (range (k+1)).biUnion L := by
    ext X
    rw [mem_biUnion]
    refine ⟨fun hx => ⟨X.card,mem_range.mpr (by have := card_finset_fin_le X; omega),
      mem_inter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,hx⟩⟩,
      fun ⟨_,_,hi⟩ => (mem_inter.mp hi).2⟩
  unfold weight
  conv_lhs => rw [eq]
  rw [sum_biUnion (fun i _ j _ hij => disjoint_left.mpr fun X hi hj =>
    hij ((mem_powersetCard.mp (mem_inter.mp hi).1).2.symm.trans
      (mem_powersetCard.mp (mem_inter.mp hj).1).2))]
  refine sum_congr rfl fun i _ => ?_
  trans ∑ _X ∈ L i, q^i
  · exact sum_congr rfl fun X hx => by rw [(mem_powersetCard.mp (mem_inter.mp hx).1).2]
  rw [sum_const,nsmul_eq_mul]
  rfl

theorem deg_layers (q : ℝ) (E : Family n) (p : Fin n) (hk : n ≤ k) :
    deg q E p = ∑ i ∈ range (k+1), (degree (layer i univ ∩ E) p:ℝ)*q^i := by
  unfold deg
  rw [layers _ _ hk]
  refine sum_congr rfl fun i _ => ?_
  unfold degree count
  congr 3
  ext
  simp [and_assoc]

theorem shadow_bound (hq : 0 < q) (hr : Right E) (hp : ∀ i, i ≤ p)
    (hc : Cap E d k) (hk : d*k < n) {ρ : ℝ} (hf : deg q E p ≤ ρ*weight q E) :
    (1-d*ρ) * rel q E k ≤ 1 - d*z q n k := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hS := S_pos hq n k
  have h1 (i : ℕ) (hi : i ≤ k) :
      (n:ℝ)*(count E i - (d:ℝ)*degree (layer i univ ∩ E) p) ≤
        bin n i * (n-(d:ℝ)*i) := by
    have h := total_degree (layer_right hr i) hp
    rw [sum_const_nat (m := i) (fun X hx => (mem_powersetCard.mp (mem_inter.mp hx).1).2)] at h
    have h0 : (count E i:ℝ)*i ≤ (n:ℝ)*degree (layer i univ ∩ E) p := by
      exact_mod_cast h
    have h2 : 0 ≤ (n:ℝ)-d*i := sub_nonneg.mpr
      (by exact_mod_cast (Nat.mul_le_mul_left d hi).trans hk.le)
    linarith only [mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg (α := ℝ) d),
      mul_le_mul_of_nonneg_right (count_le E i) h2]
  have h2 (i : ℕ) (hi : k < i) :
      (count E i:ℝ) - d*degree (layer i univ ∩ E) p ≤ 0 := by
    apply sub_nonpos.mpr
    have he := nonsparse_degree (d := d) (layer_right hr i) hp (by
      intro X hx hs
      obtain ⟨h,hx⟩ := mem_inter.mp hx
      have := hc X hx hs
      rw [(mem_powersetCard.mp h).2] at this
      omega)
    exact_mod_cast he
  have hh : (n:ℝ)*(weight q E-d*deg q E p) ≤ n*(S q n k:ℝ)-d*moment q n k 1 := by
    rw [layers q E (show n ≤ k+n by omega),deg_layers q E p (show n ≤ k+n by omega),
      mul_sum,← sum_sub_distrib,mul_sum,
      show range (k+n+1) = range (k+1+n) by rw [show k+n+1 = k+1+n by omega],
      sum_range_add]
    refine add_le_of_le_of_nonpos ?_ (sum_nonpos fun i _ =>
      by
        rw [← mul_assoc (d:ℝ),← sub_mul]
        exact mul_nonpos_of_nonneg_of_nonpos hn.le (mul_nonpos_of_nonpos_of_nonneg (h2 _ (by omega)) (by positivity)))
    unfold S moment
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    have b := mul_le_mul_of_nonneg_right (h1 i (by rw [mem_range] at hi;omega)) (show 0 ≤ q^i by positivity)
    unfold bin at b
    linarith only [b]
  unfold rel z
  field_simp
  linarith only [hh,mul_le_mul_of_nonneg_left hf
    (mul_nonneg hn.le (Nat.cast_nonneg (α := ℝ) d))]

end EF.Weighted
