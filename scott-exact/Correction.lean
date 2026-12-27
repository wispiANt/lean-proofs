module

public import Tail

@[expose] public section

noncomputable section
open Finset TwoColours Function
namespace ExactSplit
variable {I : Type} [Fintype I] [DecidableEq I] (r : ℕ) (H : Family I)

def R (i : I) (x : Cube I) := spin (x i) * diff (oddPart r H) x i - diff (evenPart r H) x i
def G (x : Cube I) := oddPart r H x + ∑ i, R r H i x
def K (x : Cube I) := G r H x - (3-r:ℝ)*oddPart r H x

def monoEdge (e : Finset I) (b : Bool) (x : Cube I) : ℝ :=
  if ∀ i ∈ e, x i = b then 1 else 0
def Vedge (e : Finset I) (x : Cube I) :=
  2^r * (monoEdge e true x - monoEdge e false x) / 2
def Redge (e : Finset I) (i : I) (x : Cube I) :=
  2^r / (2:ℝ) * spin (x i) * monoEdge (e.erase i) (!(x i)) x
def Kedge (e : Finset I) (x : Cube I) :=
  ((r:ℝ)-2)*Vedge r e x + ∑ i ∈ e, Redge r e i x

theorem count_sum (b : Bool) (x : Cube I) :
    (count r H b x : ℝ) = ∑ e ∈ H, (2:ℝ)^r * monoEdge e b x := by
  rw [← mul_sum]; simp [count,monoEdge,sum_boole]

theorem odd_sum (x : Cube I) : oddPart r H x = ∑ e ∈ H, Vedge r e x := by
  unfold oddPart Vedge
  rw [count_sum,count_sum,← sum_sub_distrib,sum_div]
  exact sum_congr rfl fun _ _ => by ring

theorem edge_update (e : Finset I) (i : I) (c b : Bool) (x : Cube I) :
    monoEdge e b (update x i c) = if i ∈ e then
      (if c = b then monoEdge (e.erase i) b x else 0) else monoEdge e b x := by
  have h : monoEdge (e.erase i) b (update x i c) = monoEdge (e.erase i) b x := by
    unfold monoEdge
    congr 1
    apply propext
    exact forall_congr' fun j => forall_congr' fun hj => by rw [update_of_ne (mem_erase.mp hj).1]
  by_cases hi : i ∈ e
  · rw [ite_eq_left hi,← h]
    unfold monoEdge
    conv_lhs => rw [← insert_erase hi]
    simp only [forall_mem_insert, update_self,ite_and]
  · simpa [hi] using h

theorem R_sum (i : I) (x : Cube I) :
    R r H i x = ∑ e ∈ H, if i ∈ e then Redge r e i x else 0 := by
  unfold R diff evenPart oddPart
  simp_rw [count_sum]
  simp only [sub_sub_sub_cancel_right,← sum_add_distrib,← sum_sub_distrib,
    sum_div,mul_sum]
  apply sum_congr rfl
  intro e _
  unfold Redge
  by_cases h : i ∈ e <;> cases hx : x i <;> simp [edge_update,h,spin] <;> ring

theorem K_sum (x : Cube I) : K r H x = ∑ e ∈ H, Kedge r e x := by
  unfold K G Kedge
  simp_rw [odd_sum,R_sum]
  rw [sum_comm (s := (univ : Finset I)),sum_add_distrib,← mul_sum]
  simp_rw [← sum_filter,show ∀ e : Finset I, univ.filter (· ∈ e) = e by intro; ext; simp]
  ring

lemma R_bound (e : Finset I) (i : I) (x : Cube I) :
    |Redge r e i x| ≤ (2:ℝ)^r := by
  unfold Redge monoEdge spin
  split <;> split <;> rw [abs_le] <;> constructor <;>
    linarith [show 0 < (2:ℝ)^r by positivity]

theorem R_total (i : I) (x : Cube I) : |R r H i x| ≤ 2^r * deg H i := by
  rw [R_sum,← sum_filter]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (b := ∑ _e ∈ H.filter (i ∈ ·), (2:ℝ)^r) (sum_le_sum fun e _ => R_bound r e i x) ?_
  simp [deg,mul_comm]

theorem err_common (s t : ℝ) :
    errorTerm (evenPart r H) (oddPart r H) s (curve 0) (velocity 0) t =
    common t (fun x => G r H x * mismatch r H s x) := by
  apply sum_congr rfl
  intro x _
  have hm : mass (curve (0 : I → ℝ)) x t = mass (curve (fun _ => t)) x 0 := by
    simp [mass,atom,curve]
  have he (i : I) : speed (curve (0 : I → ℝ)) (velocity 0) x i t *
      correction (evenPart r H) (oddPart r H) s t i x =
      mass (curve (0 : I → ℝ)) x t * (R r H i x * mismatch r H s x) := by
    unfold speed correction R mismatch mass
    rw [← prod_erase_mul _ _ (mem_univ i)]
    simp [atom,curve,velocity]
    ring
  simp_rw [he,hm,← mul_sum,← sum_mul]
  unfold G mismatch
  ring

theorem err_higher (s t : ℝ) :
    higher r H s t = common t (fun x => K r H x * mismatch r H s x) := by
  unfold higher
  rw [err_common]
  unfold common area common
  rw [← exp_mul,← exp_sub]
  congr 1
  funext x
  unfold K mismatch
  ring

def big (r : ℕ) : ℝ := (2*r+2:ℝ)*2^r

theorem edge_bound (e : Finset I) (he : e.card = r) (x : Cube I) :
    |Kedge r e x| ≤ big r := by
  have hv : |Vedge r e x| ≤ 2^r := by
    unfold Vedge monoEdge
    split <;> split <;> rw [abs_le] <;> constructor <;>
      linarith [show 0 < (2:ℝ)^r by positivity]
  have ht : |∑ i ∈ e, Redge r e i x| ≤ (r:ℝ)*2^r := by
    apply (abs_sum_le_sum_abs _ _).trans
    have h := sum_le_sum (s := e) (fun i _ => R_bound r e i x)
    simpa [he] using h
  unfold Kedge big
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have hr : |(r:ℝ)-2| ≤ r+2 := by rw [abs_le]; constructor <;> linarith
  linarith only [ht,mul_le_mul hr hv (abs_nonneg _) (by positivity)]

theorem support (e : Finset I) (x y : Cube I) (h : ∀ i ∈ e, x i = y i) :
    Kedge r e x = Kedge r e y := by
  have m (T : Finset I) (ht : T ⊆ e) (b : Bool) : monoEdge T b x = monoEdge T b y := by
    unfold monoEdge
    congr 1
    exact propext (forall_congr' fun i => forall_congr' fun hi => by rw [h i (ht hi)])
  unfold Kedge Vedge
  rw [m e (Subset.refl _) true,m e (Subset.refl _) false]
  congr 1
  apply sum_congr rfl
  intro i hi
  unfold Redge
  rw [h i hi,m _ (erase_subset _ _)]

theorem K_grad (hu : ∀ e ∈ H, e.card = r) (i : I) (x : Cube I) :
    |grad i (K r H) x| ≤ 2 * big r * deg H i := by
  unfold grad
  rw [K_sum,K_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  unfold deg
  rw [← sum_boole,mul_sum]
  apply sum_le_sum
  intro e he
  by_cases hi : i ∈ e
  · rw [ite_eq_left hi,mul_one]
    apply (abs_sub _ _).trans
    linarith only [edge_bound r e (hu e he) (update x i true),
      edge_bound r e (hu e he) (update x i false)]
  · rw [ite_eq_right hi,mul_zero,support r e _ (update x i false) (by
      intro j hj
      have h : j ≠ i := by rintro rfl; contradiction
      simp [h]),sub_self,abs_zero]

theorem R_erase (e : Finset I) (i : I) (hi : i ∈ e) (x : Cube I) :
    Redge r e i x = Vedge r e x - Vedge r (e.erase i) x := by
  have h (b : Bool) : monoEdge e b x = if x i = b then monoEdge (e.erase i) b x else 0 := by
    simpa only [update_eq_self,ite_eq_left hi] using edge_update e i (x i) b x
  unfold Redge Vedge
  rw [h true,h false]
  cases x i <;> simp [spin] <;> ring

theorem K_erase (e : Finset I) (he : e.card = r) (x : Cube I) :
    Kedge r e x = (2*r-2:ℝ) * Vedge r e x - ∑ i ∈ e, Vedge r (e.erase i) x := by
  unfold Kedge
  rw [sum_congr rfl (fun i hi => R_erase r e i hi x),sum_sub_distrib,sum_const,
    nsmul_eq_mul,he]
  ring

theorem exp_sum {J : Type} (S : Finset J) (a : I → ℝ) (f : J → Cube I → ℝ) :
    expect a (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, expect a (f i) := by
  unfold expect
  simp_rw [mul_sum]
  rw [sum_comm]

theorem meanV (e : Finset I) (t : ℝ) :
    common t (Vedge r e) = 2^r * (((1+t)/2)^e.card - ((1-t)/2)^e.card)/2 := by
  unfold common expect Vedge monoEdge
  simp_rw [mul_div_assoc',mul_left_comm (mass _ _ _) ((2:ℝ)^r),mul_sub]
  rw [← sum_div,sum_sub_distrib,← mul_sum,← mul_sum,edge,edge]
  simp [spin,sub_eq_add_neg,div_pow]

theorem gradV (e : Finset I) (i : I) (x : Cube I) :
    grad i (Vedge r e) x = if i ∈ e then
      2^r * (monoEdge (e.erase i) true x + monoEdge (e.erase i) false x)/2 else 0 := by
  unfold grad Vedge
  simp_rw [edge_update]
  by_cases h : i ∈ e <;> simp [h] ; ring

theorem meanGradV (e : Finset I) (i : I) (t : ℝ) :
    common t (grad i (Vedge r e)) = if i ∈ e then
      2^r * (((1+t)/2)^(e.card-1) + ((1-t)/2)^(e.card-1))/2 else 0 := by
  by_cases hi : i ∈ e
  · unfold common expect
    simp_rw [gradV,ite_eq_left hi,monoEdge,mul_div_assoc',
      mul_left_comm (mass _ _ _) ((2:ℝ)^r),mul_add]
    rw [← sum_div,sum_add_distrib,← mul_sum,← mul_sum,edge,edge]
    simp [spin,card_erase_of_mem hi,sub_eq_add_neg,div_pow]
  · simp [common,expect,gradV,hi]

theorem Kedge_zero (e : Finset I) (he : e.card = r) :
    common 0 (Kedge r e) = 0 := by
  unfold common
  rw [funext (K_erase r e he),exp_sub,exp_mul,exp_sum]
  have h (T : Finset I) : expect (fun _ => 0) (Vedge r T) = 0 := by
    simpa [common] using meanV r T 0
  simp [h]

theorem Kedge_linear (hr : 4 ≤ r) (e : Finset I) (he : e.card = r) (i : I) :
    common 0 (grad i (Kedge r e)) = 0 := by
  have eg (x : Cube I) : grad i (Kedge r e) x =
      (2*r-2:ℝ)*grad i (Vedge r e) x - ∑ j ∈ e, grad i (Vedge r (e.erase j)) x := by
    unfold grad
    rw [K_erase r e he,K_erase r e he, sum_sub_distrib]
    ring
  unfold common
  rw [funext eg,exp_sub,exp_mul,exp_sum]
  have h := meanGradV r e i 0
  unfold common at h
  rw [h]
  have aux (j : I) (hj : j ∈ e) :
      expect (fun _ => 0) (grad i (Vedge r (e.erase j))) =
      if i ∈ e ∧ j ≠ i then 2^r * (((1:ℝ)/2)^(r-2) + (1/2)^(r-2))/2 else 0 := by
    change common 0 _ = _
    rw [meanGradV,card_erase_of_mem hj,he]
    simp [and_comm,ne_comm,show r-1-1 = r-2 by omega]
  rw [sum_congr rfl aux,← sum_filter,sum_const,nsmul_eq_mul,he]
  by_cases hi : i ∈ e
  · have hf : e.filter (fun j => i ∈ e ∧ j ≠ i) = e.erase i := by
      ext; simp [hi,and_comm]
    rw [hf,card_erase_of_mem hi,he,ite_eq_left hi,Nat.cast_sub (by omega)]
    rw [show r-1 = r-2+1 by omega,pow_succ]
    simp
    ring
  · simp [hi]

end ExactSplit
