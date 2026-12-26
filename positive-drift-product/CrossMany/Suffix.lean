module
public import CrossMany.Summation
@[expose] public section
noncomputable section
open EF Finset Real
namespace CrossMany.Suffix
variable {m a k d L : ℕ} {X : PointSet m} {E F : Family m}
local notation "K" => (L:ℝ)
local notation "z" => level L m d k
local notation "Q" => raised L m d
local notation "β" => baseRate a m
local notation "w₀" => (raised L m d/(1-raised L m d))
local notation "D" => delta E a d

theorem lower_weight {w u C : ℝ} (w0 : 0 < w) (le : w ≤ u)
    (hf : ∀ X ∈ F, a ≤ X.card) (bd : weight u F ≤ C*topAtom u m a) :
    weight w F ≤ C*topAtom w m a := by
  have u0 := w0.trans_le le
  apply le_of_mul_le_mul_right _ (pow_pos u0 a)
  calc
    _ ≤ weight u F * w^a := by
      rw [weight,weight,sum_mul,sum_mul]
      apply sum_le_sum
      intro X hx
      obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (hf X hx)
      rw [e,pow_add,pow_add]
      have g := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w0.le le j)
        (by positivity : 0 ≤ w^a*u^a)
      linarith
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right bd (pow_pos w0 _).le).trans
      unfold topAtom
      exact le_of_eq (by ring)

namespace Params
variable (h : Params L m a d E)
include h

theorem fee (hx : X ∈ E) (ha : a < X.card) (l : Last L d a X k)
    (alt : L^3 ≤ k ∨ (a:ℝ)/m ≤ 1/K^40) :
    (K^2+1)*(k*(w₀+1))*tilt β Q (k-1) (z-1) ≤ price L k := by
  have k0 := h.kp
  have k1 : 1 ≤ K := by linarith [h.big]
  have q0 := h.q0
  have q1 := h.q_bounds.1
  have b0 := h.base0 hx ha l
  have b1 := sub_pos.mpr h.base1
  have g : (K^2+1)*(k*(w₀+1)) ≤ 4*K^2*(k:ℝ)^2 := by
    have f : K^2+1 ≤ 2*K^2 := by nlinarith [h.big]
    apply (mul_le_mul f (mul_le_mul_of_nonneg_left (h.q_scale hx ha l) (Nat.cast_nonneg k))
      (by positivity) (by positivity)).trans
    exact le_of_eq (by ring)
  apply (mul_le_mul_of_nonneg_right g (by unfold tilt; positivity)).trans
  by_cases long : L^3 ≤ k
  · exact (mul_le_mul_of_nonneg_left (h.tilt_long hx ha l long)
      (by positivity)).trans (absorb h.big long)
  have u : (k:ℝ) ≤ K^3 := by exact_mod_cast (Nat.le_of_not_ge long)
  apply (mul_le_mul_of_nonneg_left (h.tilt_short hx ha l (alt.resolve_left long))
    (by positivity)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg k) u 2) (by positivity : 0 ≤ 4*K^2))
    (by positivity : 0 ≤ 1/K^36)).trans
  rw [price,ite_eq_left (lt_of_not_ge long)]
  exact le_of_eq (by field_simp)

theorem piece (hf : ∀ X ∈ F, X ∈ E ∧ a < X.card ∧ Last L d a X k)
    (alt : F.Nonempty → L^3 ≤ k ∨ (a:ℝ)/m ≤ 1/K^40) :
    weight w₀ F ≤ price L k*D*topAtom w₀ m a := by
  have q0 := h.q0
  have q1 := h.q_bounds.1
  have w0 : 0 < w₀ := div_pos q0 q1
  have dn := h.dn
  have nn : 0 ≤ topAtom w₀ m a := by unfold topAtom ThreeWise.bin; positivity
  rcases F.eq_empty_or_nonempty with rfl|ne
  · simpa [weight] using mul_nonneg (mul_nonneg (price_nn L k) dn) nn
  obtain ⟨X,x⟩ := ne
  obtain ⟨hx,ha,l⟩ := hf X x
  have kp := l.pos
  have km := l.lt
  have eq : m-k+(k-1) = m-1 := by omega
  have mp := Nat.zero_lt_of_lt h.size
  have e : β*((m-k+(k-1):ℕ):ℝ) = a := by
    rw [eq,Nat.cast_sub mp,Nat.cast_one,baseRate,div_mul_cancel₀ _ h.m1.ne']
  have am := card_finset_fin_le X
  have zi := h.interior hx ha l
  have zl := l.level_le
  have t := tilted_compare (n := m-k) (k := k-1) (j := z-1) (b := a+1-z)
    (h.base0 hx ha l) h.base1 q0 h.q1 rfl (by omega) (by omega) e (by omega)
  rw [show k-1+1 = k by omega,show m-k+(k-1)+1 = m by omega] at t
  apply (h.fixed kp km.le hf w0).trans
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (K^2+1)*D)).trans
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (h.fee hx ha l (alt ⟨X,x⟩)) dn) nn using 1
  ring

theorem estimate {w : ℝ} (w0 : 0 < w) (wq : w ≤ w₀)
    (hf : ∀ X ∈ F, X ∈ E ∧ a < X.card ∧
      (a+L^3 < X.card ∨ D ≤ 1/(2:ℝ)^(2*L^3) ∨ (a:ℝ)/m ≤ 1/K^40 ∨ failure m d ≤ 1/K^4)) :
    weight w F ≤ 1/K^20*D*topAtom w m a := by
  classical
  apply lower_weight w0 wq (fun X hx => (hf X hx).2.1.le)
  have ex (X : PointSet m) (hx : X ∈ F) : ∃ k, Last L d a X k :=
    h.last (hf X hx).1 (hf X hx).2.1
  choose! r hr using ex
  have mem (X) (hx : X ∈ F) : r X ∈ range m := mem_range.mpr (hr X hx).lt
  have wn := w0.trans_le wq
  have nn : 0 ≤ topAtom w₀ m a := by unfold topAtom ThreeWise.bin; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (sum_price h.big m) h.dn) nn)
  rw [weight,← sum_fiberwise_of_maps_to mem,sum_mul,sum_mul]
  apply sum_le_sum
  intro k _
  apply h.piece
  · intro X hx
    obtain ⟨u,v⟩ := mem_filter.mp hx
    exact ⟨(hf X u).1,(hf X u).2.1,v ▸ hr X u⟩
  rintro ⟨X,hx⟩
  obtain ⟨u,v⟩ := mem_filter.mp hx
  obtain ⟨x,y,alt⟩ := hf X u
  have l : Last L d a X k := v ▸ hr X u
  rcases alt with g|g|g|g
  · have t := l.excess_le (by have := (h.interior x y l).1; omega)
    exact .inl (by omega)
  · exact .inl (h.long_tiny x y l g)
  · exact .inr g
  · exact .inl (h.long_failure x y l g)
end Params

theorem full_bad (down : Downward E) (hx : X ∈ E) (ha : a < X.card) :
    1 ≤ delta E a m := by
  obtain ⟨Y,u,v⟩ := exists_subset_card_eq (s := X) (n := a+1) ha
  have i : univ ∈ EMC.layer m univ ∩ badSets E a :=
    mem_inter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,card_fin _⟩,
      mem_filter.mpr ⟨mem_univ _,Y,down X hx Y u,v,subset_univ _⟩⟩
  simp only [delta,ThreeWise.bin,Nat.choose_self,Nat.cast_one,div_one,ThreeWise.count]
  exact_mod_cast (show 1 ≤ (EMC.layer m univ ∩ badSets E a).card from card_pos.mpr ⟨_,i⟩)

theorem suffix_estimate {p : ℝ} (big : 3200 ≤ K) (dim : K^8 ≤ m)
    (size : d ≤ m) (gap : (a:ℝ)+m/K ≤ d) (right : Right E) (down : Downward E)
    (small : D ≤ 1/K^10) (p0 : 0 < p) (p1 : p < 1)
    (rel : failure m d ≤ p*(1+K^6/m))
    (hf : ∀ X ∈ F, X ∈ E ∧ a < X.card ∧
      (a+L^3 < X.card ∨ D ≤ 1/(2:ℝ)^(2*L^3) ∨ (a:ℝ)/m ≤ 1/K^40 ∨ failure m d ≤ 1/K^4)) :
    weight ((1-p)/p) F ≤ 1/K^20*D*topAtom ((1-p)/p) m a := by
  have k0 : 0 < K := by linarith
  have w0 := div_pos (sub_pos.mpr p1) p0
  rcases size.eq_or_lt with rfl|lt
  · have e : F = ∅ := by
      apply eq_empty_of_forall_notMem
      intro X hx
      have u := (full_bad down (hf X hx).1 (hf X hx).2.1).trans small
      have b : 1 < K^10 := one_lt_pow₀ (by linarith) (by decide)
      rw [le_div_iff₀ (by positivity)] at u
      linarith
    have dn : 0 ≤ delta E a d := by unfold delta ThreeWise.bin; positivity
    rw [e,weight,sum_empty]
    exact mul_nonneg (by positivity) (mul_nonneg (by unfold ThreeWise.bin; positivity)
      (pow_pos w0 _).le)
  have h : Params L m a d E := ⟨big,dim,lt,gap,right,down,small⟩
  apply h.estimate w0 _ hf
  have q : 1-Q ≤ p := by
    rw [raised,sub_sub_cancel,div_le_iff₀ (by positivity)]
    exact rel
  rw [div_le_div_iff₀ p0 h.q_bounds.1]
  linarith
end CrossMany.Suffix
