module
public import Loom.Covers
public import Loom.Pairs
public import Loom.Lower
public import Loom.Moments

public section
namespace Loom
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {r m : ℕ}
variable {H : Fin m → Family V} {w : Fin m → Finset V → ℝ}

omit [Fintype V] in
theorem floor_or_zero (hr : 2 ≤ r) (hm : 2 ≤ m) (hs : System r H)
    (ht : ∀ i, ∑ e ∈ H i, w i e = threshold r)
    (hw : ∀ i, ∀ e ∈ H i, 0 ≤ w i e)
    (cap : ∀ i v, load (H i) (w i) v ≤ 1) (v : V) :
    (∀ i, 1 ≤ (r : ℝ)*load (H i) (w i) v) ∨ (∀ i, load (H i) (w i) v = 0) := by
  have hr' : (0 : ℝ) < r := by positivity
  have opposite (i j : Fin m) (hne : i ≠ j) (e) (he : e ∈ H i) (hv : v ∈ e) :
      1 ≤ (r : ℝ)*load (H j) (w j) v := by
    have b := load_floor (hw j) (cap j) (hs.2 i j hne e he) (hs.1 i e he) hv
    rw [ht, threshold, add_sub_cancel_left] at b
    rw [mul_comm]
    exact (div_le_iff₀ hr').mp b
  have incident (i) (hi : load (H i) (w i) v ≠ 0) : ∃ e ∈ H i, v ∈ e := by
    by_contra! h
    exact hi (sum_eq_zero fun e he => ite_eq_right (h e he))
  by_cases all : ∀ i, load (H i) (w i) v = 0
  · exact Or.inr all
  obtain ⟨i,hi⟩ := not_forall.mp all
  obtain ⟨e,he,hv⟩ := incident i hi
  left
  intro j
  by_cases hij : i = j
  · subst j
    obtain ⟨k,hk⟩ : ∃ k : Fin m, k ≠ i := by
      let : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
      exact exists_ne i
    have h := opposite i k hk.symm e he hv
    obtain ⟨f,hf,hvf⟩ := incident k (by intro hz; norm_num [hz] at h)
    exact opposite k i hk f hf hvf
  exact opposite i j hij e he hv

/-- Combining the estimates yields saturation and tightness. The input q
records the exact-edge indicator as a real number in [0,1]. -/
theorem moment_rigidity (hr : 3 ≤ r) (hm : m = r+2) (hs : System r H)
    (ht : ∀ i, ∑ e ∈ H i, w i e = threshold r)
    (hw : ∀ i, ∀ e ∈ H i, 0 ≤ w i e)
    (cap : ∀ i v, load (H i) (w i) v ≤ 1)
    (q : Fin m → Finset V → ℝ)
    (hq : ∀ i, ∀ e ∈ H i, 0 ≤ q i e ∧ q i e ≤ 1)
    (hex : ∀ i j, i ≠ j → ∀ e ∈ H i, q i e ≠ 0 →
      edgeDefect H w j e = ((r : ℝ)-1)/r)
    (hstar : ∀ v, ∑ i, load (H i) (fun e => w i e*q i e) v ≤ (r : ℝ)-2)
    (hbound : ∀ i, ∀ e ∈ H i, edgeMass (pairMass H w) e ≤
      m*((r : ℝ)-1) - ((r : ℝ)-3)*edgeDefect H w i e -
      2*(∑ j, edgeDefect H w j e) + 2*(q i e * (((r : ℝ)-1)/r))) :
    (∀ v, (∀ i, load (H i) (w i) v = 1) ∨ (∀ i, load (H i) (w i) v = 0)) ∧
    (∀ v u, v ≠ u → (∃ i, load (H i) (w i) v ≠ 0) →
      (∃ i, load (H i) (w i) u ≠ 0) → pairMass H w v u = (m : ℝ)/r) ∧
    ∀ i, ∀ e ∈ H i, 0 < w i e → q i e = 0 ∧
      edgeMass (pairMass H w) e = m*((r : ℝ)-1) := by
  let x (i : Fin m) := load (H i) (w i)
  let a (v : V) := (∑ i, x i v)/(m : ℝ)
  let b (i : Fin m) := load (H i) (fun e => w i e*q i e)
  let δ := ((r : ℝ)-1)/r
  let β (i : Fin m) (e : Finset V) := q i e * δ
  let B (i : Fin m) := ∑ e ∈ H i, w i e * β i e
  let D := ∑ v, a v*(1-a v)
  let S := ∑ i, ∑ v, x i v*(1-x i v)
  let K := (m : ℝ)^2 * threshold r * ((r : ℝ)-1)
  let E := ∑ v, ∑ u, pairMass H w v u ^ 2
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hm' : (m : ℝ) = r+2 := by exact_mod_cast hm
  have mp : (0 : ℝ) < m := by linarith
  have rp : (0 : ℝ) < r := by linarith
  have dp : 0 < δ := div_pos (by linarith) rp
  have hm2 : 2 ≤ m := by omega
  have mean (v : V) : ∑ i, x i v = m*a v := (mul_div_cancel₀ _ mp.ne').symm
  have x0 (i v) : 0 ≤ x i v := by
    refine sum_nonneg fun e he => ?_
    split
    · exact hw i e he
    exact le_rfl
  have a0 (v : V) : 0 ≤ a v := div_nonneg (sum_nonneg fun i _ => x0 i v) mp.le
  have a1 (v : V) : a v ≤ 1 := by
    apply (div_le_iff₀ mp).mpr
    simpa using sum_le_sum (s := univ) fun i _ => cap i v
  have total : ∑ v, a v = r*threshold r := by
    apply mul_left_cancel₀ mp.ne'
    rw [mul_sum]
    simp_rw [← mean]
    rw [sum_comm]
    have mx (i : Fin m) : ∑ v, x i v = r*threshold r := by
      unfold x
      rw [load_sum]
      simp only [univ_inter]
      simp_rw [sum_congr rfl (fun e he => congrArg (fun k : ℕ => w i e * (k : ℝ)) (hs.1 i e he))]
      rw [← sum_mul, ht, mul_comm]
    simp [mx]
  have cross (i j : Fin m) (hij : i ≠ j) : (threshold r)^2 ≤ ∑ v, x i v*x j v := by
    rw [← weighted_load (H i) (w i) (x j), sq]
    conv_lhs => lhs; rw [← ht i]
    rw [sum_mul]
    refine sum_le_sum fun e he => mul_le_mul_of_nonneg_left ?_ (hw i e he)
    rw [← ht j]
    exact cover_load (hw j) e (hs.2 i j hij e he)
  have ident : (r : ℝ)-threshold r = δ := by
    unfold threshold δ
    field_simp
    ring
  have dmax : D ≤ threshold r * δ := by
    rw [← ident]
    exact mean_defect x a hm2 mean total cross
  have b0 (i v) : 0 ≤ b i v := by
    refine sum_nonneg fun e he => ?_
    split
    · exact mul_nonneg (hw i e he) (hq i e he).1
    exact le_rfl
  have ble (i v) : b i v ≤ x i v := by
    refine sum_le_sum fun e he => ?_
    split
    · exact mul_le_of_le_one_right (hw i e he) (hq i e he).2
    exact le_rfl
  have beq (i j) (hij : i ≠ j) : ∑ v, b i v*(1-x j v) = B i := by
    unfold b B
    rw [← weighted_load]
    refine sum_congr rfl fun e he => ?_
    change w i e*q i e*edgeDefect H w j e = w i e*(q i e*δ)
    by_cases h : q i e = 0
    · simp [h]
    rw [hex i j hij e he h, mul_assoc]
  have floors := floor_or_zero (by omega) hm2 hs ht hw cap
  have ex := exact_defect (r := r) x b a B (by linarith) mean floors cap b0 ble hstar beq
  change ((m : ℝ)-1)*(∑ i, B i) ≤ (m : ℝ)^2*D-S ∧
    ((m : ℝ)-1)*(∑ i, B i) ≤ r*((r : ℝ)-2)*S at ex
  rw [show (m : ℝ)-1 = r+1 by linarith] at ex
  have total' : ∑ v, a v = (r : ℝ)^2-r+1 := by
    rw [total, threshold]
    field_simp
  have row (v) : ∑ u, pairMass H w v u = m*((r : ℝ)-1)*a v := by
    rw [pairMass_row H w hs, mean]
    ring
  have low := lower_moment (D := D) a (pairMass H w) rp mp.le a0 a1 total' rfl
    (pairMass_nonneg H w hw) (pairMass_symm H w) (pairMass_diag H w) row
  have up := upper_moment (r := r) (A := m*((r : ℝ)-1)) H w a β mean ht hw hbound
  have up1 : E ≤ K - 2*(m : ℝ)^2*D - ((r : ℝ)-3)*S + 2*∑ i, B i := by
    unfold K
    rw [show (m : ℝ)^2 * threshold r * ((r : ℝ) - 1) =
      m*threshold r*(m*((r : ℝ)-1)) by ring]
    exact up.1
  have d0 : 0 ≤ D := sum_nonneg fun v _ => mul_nonneg (a0 v) (sub_nonneg.mpr (a1 v))
  have dz := LoomMoments.rigidity r ((m : ℝ)^2) (∑ i, B i) D S K E hr'
    (by positivity) d0 dmax ex.1 ex.2 low.1 up1
  have s0 : 0 ≤ S := sum_nonneg fun i _ => sum_nonneg fun v _ =>
    mul_nonneg (x0 i v) (sub_nonneg.mpr (cap i v))
  have p0 (i) (e) (he : e ∈ H i) : 0 ≤ w i e * β i e :=
    mul_nonneg (hw i e he) (mul_nonneg (hq i e he).1 dp.le)
  have p1 (i) (_ : i ∈ univ) : 0 ≤ B i := sum_nonneg (p0 i)
  have bz : ∑ i, B i = 0 := by
    apply le_antisymm _ (sum_nonneg p1)
    apply le_of_mul_le_mul_left _ (show 0 < (r : ℝ)+1 by linarith)
    have h := ex.1
    rw [dz] at h
    linarith only [h,s0]
  have sz : S = 0 := by
    have h := ex.1
    rw [bz,dz] at h
    linarith only [s0,h]
  have eu : E ≤ K := by simpa [bz,sz,dz] using up1
  have el : K ≤ E := by
    have h : K-(m : ℝ)^2*(2-2/r+(1+D)/(r : ℝ)^2)*D ≤ E := low.1
    simpa [dz] using h
  have ave (v) : a v = 0 ∨ a v = 1 := by
    have hz := (sum_eq_zero_iff_of_nonneg fun v _ =>
      mul_nonneg (a0 v) (sub_nonneg.mpr (a1 v))).mp dz v (mem_univ _)
    exact (mul_eq_zero.mp hz).imp_right fun h => (sub_eq_zero.mp h).symm
  have sat (v) : (∀ i, x i v = 1) ∨ (∀ i, x i v = 0) := by
    rcases ave v with h | h
    · right
      have hv := mean v
      rw [h, mul_zero] at hv
      exact fun i => (sum_eq_zero_iff_of_nonneg fun i _ => x0 i v).mp hv i (mem_univ i)
    left
    have hv : ∑ i, x i v = ∑ _i : Fin m, (1 : ℝ) := by simp [mean,h]
    exact fun i => (sum_eq_sum_iff_of_le fun i _ => cap i v).mp hv i (mem_univ i)
  have one (v) (hv : ∃ i, x i v ≠ 0) : a v = 1 := by
    rcases hv with ⟨i,hi⟩
    have h := (sat v).resolve_right (fun z => hi (z i))
    apply mul_left_cancel₀ mp.ne'
    rw [← mean]
    simp [h]
  refine ⟨sat, ?_, ?_⟩
  · intro v u h hv hu
    rw [low.2 dz eu v u h, one v hv, one u hu, mul_one, mul_one]
  intro i e he hp
  have hb := (sum_eq_zero_iff_of_nonneg p1).mp bz i (mem_univ i)
  have hz := (sum_eq_zero_iff_of_nonneg (p0 i)).mp hb e he
  have hqz : q i e = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hp.ne')).resolve_right dp.ne'
  refine ⟨hqz, ?_⟩
  have eq : m*threshold r*(m*((r : ℝ)-1)) - 2*(m : ℝ)^2*D - ((r : ℝ)-3)*S +
      2*∑ i, B i ≤ E := by
    rw [dz,sz,bz]
    unfold K at el
    linarith only [el]
  have de (j) : edgeDefect H w j e = 0 := by
    refine sum_eq_zero fun v hv => sub_eq_zero.mpr ?_
    have nz : x i v ≠ 0 := by
      apply ne_of_gt
      exact lt_of_lt_of_le hp (by
        calc
          w i e = (if v ∈ e then w i e else 0) := (ite_eq_left hv).symm
          _ ≤ x i v := single_le_sum (f := fun g => if v ∈ g then w i g else 0)
            (fun g hg => by split; exact hw i g hg; exact le_rfl) he)
    exact ((sat v).resolve_right (fun z => nz (z i)) j).symm
  rw [up.2 eq i e he hp]
  simp [de, β, hqz]

end Loom
