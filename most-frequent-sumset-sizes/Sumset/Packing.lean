module

public import Sumset.Shells
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

open Finset
namespace Sumsets.Packing

variable {k h q : ℕ} {u v d : Row k}

def coeffs (h : ℕ) (u : Row k) : Finset ℤ :=
  Icc (-(4*h / radius u)) (4*h / radius u)

lemma coeffs_card (hu : short h u) :
    radius u * (coeffs h u).card ≤ 9*(h:ℤ) := by
  have hp := hu.1
  have ht := Int.ediv_nonneg (show 0 ≤ 4*(h:ℤ) by positivity) hp.le
  rw [coeffs,Int.card_Icc,Int.toNat_of_nonneg (by omega)]
  have H := Int.ediv_mul_le (4*(h:ℤ)) hp.ne'
  linarith [hu.2.1]

lemma coeffs_mem (hu : short h u) (hv : short h v) (hd : short h d)
    (ha : radius u * radius v ≤ 2 * area u v)
    {m n : ℤ} (he : ∀ i, d i = m*u i + n*v i) : m ∈ coeffs h u := by
  have hp := mul_pos hu.1 hv.1
  obtain ⟨p,hp'⟩ := pivot (minor u v) (by change 0 < area u v; omega)
  have hm : |m| * area u v ≤ 2 * radius d * radius v := by
    have e : minor d v p = m * minor u v p := by unfold minor; rw [he,he]; ring
    have h' := (coord (minor d v) p).trans (area_le d v)
    rwa [e,abs_mul,hp'] at h'
  rw [coeffs,mem_Icc,← abs_le,Int.le_ediv_iff_mul_le hu.1]
  apply le_of_mul_le_mul_right _ hv.1
  linarith [mul_le_mul_of_nonneg_left ha (abs_nonneg m),
    mul_le_mul_of_nonneg_right hd.2.1 hv.1.le]

def region (q h : ℕ) (u v : Row k) : Finset (Row k × Row k) :=
  (((coeffs h u) ×ˢ (coeffs h v)).image (fun p i => p.1*u i + p.2*v i)) ×ˢ common q u v

noncomputable def patch (q h : ℕ) (u v : Row k) : Finset (Row k × Row k) := by
  classical
  exact if Onto u v ∧ 0 < area u v ∧ radius u * radius v ≤ 2 * area u v
    then region q h u v else ∅

lemma patch_bound (hk : 4 ≤ k) (hq : 0 < q) (hhq : 2*(h:ℤ)^2 ≤ q)
    (hu : short h u) (hv : short h v) :
    radius u ^ 2 * (radius v ^ 2 * ((patch q h u v).card : ℤ)) ≤
      81 * C k * (q:ℤ)^(k-2) * (h:ℤ)^2 := by
  have hc := Cpos (k := k)
  unfold patch
  split
  next H =>
    have hd : area u v ≤ q := by
      have H' := mul_le_mul hu.2.1 hv.2.1 hv.1.le (Int.natCast_nonneg h)
      linarith [area_le u v]
    have Hz := common_upper (by omega) hq H.1 H.2.1 hd H.2.2
    have h1 := hu.1
    have h2 := hv.1
    have b := mul_le_mul (coeffs_card hu) (coeffs_card hv) (by positivity) (by positivity)
    have hb := mul_le_mul b Hz (by positivity) (by positivity)
    rw [region,card_product,Nat.cast_mul]
    have hi := Int.ofNat_le.mpr (card_image_le (s := (coeffs h u) ×ˢ (coeffs h v))
      (f := fun p i => p.1*u i + p.2*v i))
    rw [card_product,Nat.cast_mul] at hi
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hi (by positivity)) (sq_nonneg _)) (sq_nonneg _)) ?_
    convert hb using 1 <;> ring
  next => simp only [card_empty,Nat.cast_zero,mul_zero]; positivity

noncomputable def rows (h k : ℕ) : Finset (Row k) := by
  classical
  exact (box k h).filter (short h)

lemma mem_rows : d ∈ rows h k ↔ short h d := by
  classical
  rw [rows,mem_filter]
  exact ⟨And.right,fun hd => ⟨(mem_box (by positivity)).mpr hd.2.1,hd⟩⟩

def inc (q : ℕ) (s : Finset (Row k)) :=
  (s ×ˢ tuples q k).filter fun p => dot p.1 p.2 = 0

lemma inc_card (s : Finset (Row k)) :
    ((inc q s).card : ℤ) = ∑ u ∈ s, ((zeros q u).card : ℤ) := by
  simp only [inc,zeros,natCast_card_filter,sum_product]

def bad (h k q : ℕ) :=
  (inc q (coeffVectors h k)).filter fun p =>
    ∃ e ∈ coeffVectors h k, p.1 ≠ e ∧ dot e p.2 = 0

lemma covered (h k q : ℕ) :
    bad h k q ⊆ (rows h k).biUnion (fun u => (rows h k).biUnion (patch q h u)) := by
  rintro ⟨d,x⟩ hx
  simp only [bad,inc,mem_filter,mem_product] at hx
  obtain ⟨⟨⟨hd,hx⟩,hz⟩,e,he,hne,hze⟩ := hx
  have hsd := short_of_coeff hd
  have hpos : 0 < area d e := by
    obtain ⟨i,j,_,hm⟩ := exists_minor_ne_zero hd he hne
    exact lt_of_lt_of_le (abs_pos.mpr hm) (coord (minor d e) (i,j))
  have H : Candidate h x d d e :=
    ⟨hsd,short_of_coeff he,hz,hze,hpos,1,0,fun i => by ring⟩
  obtain ⟨u,v,H,hle⟩ := choose_best H
  have ha := best_area H hle
  refine mem_biUnion.mpr ⟨u,mem_rows.mpr H.left,mem_biUnion.mpr
    ⟨v,mem_rows.mpr H.right,?_⟩⟩
  rw [patch,if_pos ⟨best_onto H hle,H.pos,ha⟩,region,mem_product]
  obtain ⟨m,n,hm⟩ := H.gen
  exact ⟨mem_image.mpr ⟨(m,n),mem_product.mpr ⟨coeffs_mem H.left H.right hsd ha hm,
    coeffs_mem H.right H.left hsd (by rw [area_swap,mul_comm]; exact ha)
      (m := n) (n := m) (fun i => by rw [hm,add_comm])⟩,funext fun i => (hm i).symm⟩,
    mem_filter.mpr ⟨hx,H.leftZero,H.rightZero⟩⟩

def E (k : ℕ) := B k * B k * 81 * C k
def A (k : ℕ) := B k * C k

theorem multiple_incidence (hk : 4 ≤ k) (hq : 0 < q) (hhq : 2*(h:ℤ)^2 ≤ q) :
    ((bad h k q).card : ℤ) ≤ E k * (q:ℤ)^(k-2) * (h:ℤ)^(2*k-4) := by
  let S := rows h k
  let T := 81 * C k * (q:ℤ)^(k-2) * (h:ℤ)^2
  have hc := Cpos (k := k)
  have hb : 0 ≤ B k := by unfold B; positivity
  have ht : 0 ≤ T := by unfold T; positivity
  have hs : ∀ u ∈ S, short h u := fun _ hu => mem_rows.mp hu
  have h₀ : (bad h k q).card ≤ ∑ u ∈ S, ∑ v ∈ S, (patch q h u v).card := by
    apply (card_le_card (covered h k q)).trans
    exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le)
  have H := Int.ofNat_le.mpr h₀
  simp only [Nat.cast_sum] at H
  apply H.trans
  refine (shells hk S hs _ (show 0 ≤ B k * (h:ℤ)^(k-1-2) * T by positivity)
    (by decide : 2 ≤ 2) ?_).trans ?_
  · intro u hu
    rw [mul_sum]
    apply shells hk S hs _ ht (by decide : 2 ≤ 2)
    intro v hv
    rw [mul_left_comm]
    exact patch_bound hk hq hhq (hs u hu) (hs v hv)
  · unfold T E
    rw [show 2*k-4 = (k-1-2)+(k-1-2)+2 by omega,pow_add,pow_add]
    exact le_of_eq (by ring)

theorem first_moment (hk : 4 ≤ k) (hq : 0 < q) (hhq : h ≤ q) :
    ((inc q (coeffVectors h k)).card : ℤ) ≤ A k * (q:ℤ)^(k-1) * (h:ℤ)^(k-2) := by
  rw [inc_card]
  have hc := Cpos (k := k)
  refine (shells hk _ (fun _ hd => short_of_coeff hd) _
    (show 0 ≤ C k * (q:ℤ)^(k-1) by positivity) (by decide : 1 ≤ 2) ?_).trans ?_
  · intro u hu
    rw [pow_one]
    exact zeros_upper (by omega) hq (short_of_coeff hu).1
      ((short_of_coeff hu).2.1.trans (by omega)) (mem_coeffVectors.mp hu).2.2.2.1
  · unfold A
    rw [show k-1-1 = k-2 by omega]
    exact le_of_eq (by ring)

end Sumsets.Packing
