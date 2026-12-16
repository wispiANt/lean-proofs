module

public import OrdinaryDiversity.PolyRealInduction
public import OrdinaryDiversity.MachineSteps

@[expose] public section

namespace FranklWang.Barrier
open Replay ShadowStep
noncomputable section

variable {ι : Type} {s : Finset ι} {h a : ι → ℝ} {m t n i : Nat}
variable {z δ R T H x f e p M : ℝ}

def sTest (M p e x f H : ℝ) : Prop :=
  let B := x+e*f
  let P := p/M
  let u := (p+e)/M
  let sig := (1-e/M)*(1-2*e/M)*(1-3*e/M)
  let W := (p*p-e*e)/(p*M)
  let ik := e*(M-2*e)*(M-3*e)*(M-p-e)/(M*M*p*(p-e))
  let rho := Real.sqrt (1-ik/(1-u*f*e/B)^2)
  let V := f*M*(p+e)/p*x/(x+(1-u)*f*e)
  let Z := H+V*e/M
  let E := (M-p-e)*(M-p-2*e)*(x/p)^2+(p-e)*(3*M-p-4*e)/(p*(M-p))*x*(1-x)
  let left := E+sig*V*V*e/M-M*W*f*x/B
  let mass := V/rho
  (0 < x ∧ x < 1 ∧ 0 < f ∧ B < 2*x ∧ 0 < B ∧ B < 1 ∧ 0 < 1-u*f*e/B ∧ 0 < rho ∧ 0 < V) ∧
  2*e*sig*V*(rho⁻¹+u)/P < M*W*(2*x/B-1) ∧
  (2*sig*Z*V/(1+rho) < left ∨
     (0 < Z ∧ ∃ j : Nat, sig*psi j mass Z < left))

set_option maxHeartbeats 1200000 in
theorem normalized_test (ht : 4 ≤ t) (hm : 2*t ≤ m) (he : 0 < e) (hp : p = t*e)
    (hM : M = m*e) (htest : sTest M p e x f H)
    (g : LayerInput s h a m t z δ R T) (hx : x ≤ z) (hH : 0 ≤ H)
    (hc : ∀ j ∈ s, h j ≤ H+(z-x)/prob m t) : x+e*f ≤ z+δ := by
  have q := slice_params ht hm
  have Ht : (4 : ℝ) ≤ t := by exact_mod_cast ht
  have Hm : 2*(t : ℝ) ≤ m := by exact_mod_cast hm
  have t0 : (0 : ℝ) < t := by linarith
  have m0 := q.hm
  have p0 : 0 < p := by rw [hp]; positivity
  have M0 : 0 < M := by rw [hM]; positivity
  have P : p/M = prob m t := by rw [hp,hM,prob]; field_simp
  have u : (p+e)/M = nextProb m t := by rw [hp,hM,nextProb]; field_simp
  have sig : (1-e/M)*(1-2*e/M)*(1-3*e/M) = sigma m := by
    rw [hM,sigma]; field_simp
  have W : M*((p*p-e*e)/(p*M)) = e*weight t := by
    rw [hp,hM,weight]; field_simp
  have ik : e*(M-2*e)*(M-3*e)*(M-p-e)/(M*M*p*(p-e)) = inverseK m t := by
    have tp : (0 : ℝ) < t-1 := by linarith
    rw [show p-e = (t-1)*e by rw [hp]; ring,hp,hM,inverseK]; field_simp
  have en : (M-p-e)*(M-p-2*e)*(x/p)^2+(p-e)*(3*M-p-4*e)/(p*(M-p))*x*(1-x) =
      energy (energy₁ m t) (energy₂ m t) x := by
    have mp : (0 : ℝ) < m-t := by linarith
    rw [show M-p = (m-t)*e by rw [hp,hM]; ring,hp,energy,energy₁,energy₂]
    rw [hM]
    field_simp
  let B := x+e*f
  have dx : B-x = e*f := by unfold B; ring
  let r := Real.sqrt (1-inverseK m t/(1-nextProb m t*(B-x)/B)^2)
  have re : Real.sqrt (1-inverseK m t/(1-nextProb m t*f*e/B)^2) = r := by
    unfold r; rw [dx,mul_comm e f,mul_assoc]
  let V := mass m (prob m t) (nextProb m t) x x B
  have ve : f*M*(p+e)/p*x/(x+(1-nextProb m t)*f*e) = V := by
    unfold V mass
    rw [dx,← u,← P,show (1-(p+e)/M)*f*e = (1-(p+e)/M)*(e*f) by ring]
    congr 2
    rw [hM]; field_simp
  unfold sTest at htest
  dsimp only at htest
  rw [P,u,sig,W,ik,en,re,ve] at htest
  obtain ⟨⟨x0,_,_,hb2,hb,_,_,hr,_⟩,sl,cap⟩ := htest
  have hr' : r^2 = 1-inverseK m t/(1-nextProb m t*(B-x)/B)^2 := by
    exact Real.sq_sqrt (Real.sqrt_pos.mp hr).le
  have pay : 2*sigma m*V/prob m t*(1/r+nextProb m t) ≤ weight t*(2*x/B-1) := by
    apply le_of_mul_le_mul_left _ he
    convert sl.le using 1 <;> simp only [B,one_div] <;> ring
  by_contra! bad
  have test := at_point q g bad.le x0 hx hb2.le hH hc hr' hr pay
  have zz : V*e/M = V/m := by rw [hM]; field_simp
  have corr : sigma m*V*V*e/M = sigma m*V^2/m := by rw [hM]; field_simp
  have base : e*weight t*f*x/B = weight t*(B-x)*x/(x+(B-x)) := by
    rw [add_sub_cancel,dx]; ring
  change 2*sigma m*(H+V*e/M)*V/(1+r) < energy (energy₁ m t) (energy₂ m t) x +
      sigma m*V*V*e/M-e*weight t*f*x/B ∨ _ at cap
  rw [zz,corr,base] at cap
  have bd (j : Nat) := test j (V/r) (H+V/m) le_rfl (by simp only [sub_self,zero_div,add_zero]; exact le_rfl)
  rcases cap with h|⟨_,j,h⟩
  · have k := bd 0
    simp only [sub_self,zero_div,add_zero] at k
    have l := k.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_left _ _) q.hσ.le))
    unfold V at h
    simp only [div_eq_mul_inv] at h l
    linarith only [h,l]
  · have k := bd j
    have l := k.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_right _ _) q.hσ.le))
    linarith only [h,l]

variable {G : Family n}

theorem dtest (hn : 200 ≤ n) (_ht : t < n/2)
    (g : ShadowTest 7 (pN n t) (eN n)) :
    let x := F d (pN n t) (eN n)
    delThreshold n t < x ∧ x < secThreshold n t ∧
    sTest (1-eN n) (pN n t) (eN n) x (slope d (pN n t) (eN n))
      ((secThreshold n t-x)/(1-pN n t/(1-eN n))) := by
  have hn' : (200 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have n1 : (0 : ℝ) < n-1 := by linarith
  have n2 : (0 : ℝ) < n-2 := by linarith
  have n3 : (0 : ℝ) < n-3 := by linarith
  have n4 : (0 : ℝ) < n-4 := by linarith
  let p := pN n t
  let e := eN n
  have eq (i : ℝ) : 1-i*e = (n-i)/n := by unfold e eN; field_simp
  have eq1 : 1-e = ((n : ℝ)-1)/n := by simpa using eq 1
  have dt : p*(p-e)*(p-2*e)*(4-3*p-7*e)/((1-e)*(1-2*e)*(1-3*e)*(1-4*e)) =
      delThreshold n t := by
    rw [eq1,eq,eq,eq,delThreshold]
    unfold p e pN eN
    field_simp
  have st : (p-e)*(p-2*e)*(3-2*p-6*e)/((1-2*e)*(1-3*e)*(1-4*e)) =
      secThreshold n t := by
    rw [eq,eq,eq,secThreshold]
    unfold p e pN eN
    field_simp
  simp only [ShadowTest,shadowRow,ite_true,true_implies] at g
  rw [dt,st] at g
  exact ⟨g.1.1,g.1.2,g.2⟩

theorem steps_of_data (hn : 200 ≤ n) (hu : uniform G (n/4)) (hf : intersecting G)
    (hl : large G (n/4))
    (fk : ∀ t, n/4 ≤ t → t < n/2 → CommonPoint n t)
    (no : ∀ t, n/4 ≤ t → t < n/2 → ¬∃ T, T.card = 3 ∧ upper (up G t) T)
    (proj : ∀ t, n/4 ≤ t → t < n/2 → ProjectionData G t)
    (grow : ∀ t i, n/4 ≤ t → t < n/2 → i < 6 → cutR i ≤ pN n t →
      edgeR i (n%4) (eN n) ≤ wholeDen (up G (n/4)) (n/4) →
      wholeDen (up G (n/4)) (n/4) ≤ edgeR (i+1) (n%4) (eN n) →
      LR (n%4) (eN n) < edgeR (i+1) (n%4) (eN n) →
      GrowthTest i (n%4) (pN n t) (eN n) →
      eN n*Rate i (n%4) (pN n t) (eN n) ≤
        wholeDen (up G (t+1)) (t+1)-wholeDen (up G t) t) :
    Steps n (fun t => minDel (up G t) t) (fun t => wholeDen (up G t) t) := by
  have hn' : (200 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have he : 0 < eN n := by unfold eN; positivity
  have hem : 1-eN n = ((n-1 : Nat) : ℝ)*eN n := by
    unfold eN; rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]; field_simp
  refine ⟨?_,?_,grow⟩
  · intro t hs ht hx g
    obtain ⟨hd,hT,test⟩ := dtest hn ht g
    have hk : 4 ≤ t := by omega
    have ht' : 2*t < n := by omega
    have capEq : pN n t/(1-eN n) = prob (n-1) t := by
      rw [hem,pN,prob,mul_div_mul_right _ _ he.ne']
    rw [capEq] at test
    obtain ⟨i,hi⟩ := minDel_attained (up G (t+1)) (t+1) (by omega)
    have hi' := hx.trans (minDel_le _ _ i)
    obtain ⟨a,R,T,h⟩ := (proj t hs ht).deletion i (test.1.1.trans_le hi')
    have hsub : 0 < 1-prob (n-1) t := by
      have h' : (t : ℝ) < ((n-1 : Nat) : ℝ) := by exact_mod_cast (show t < n-1 by omega)
      exact sub_pos.mpr ((div_lt_one ((Nat.cast_nonneg _).trans_lt h')).mpr h')
    have hH := div_nonneg (sub_nonneg.mpr hT.le) hsub.le
    have b := normalized_test hk (by omega : 2*t ≤ n-1) he rfl hem test h hi' hH
    rw [add_sub_cancel] at b
    rw [pN_succ,F_step,hi]
    apply b
    intro j hj
    unfold delVector prob
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    exact deletion_cap hk ht' up_uniform (up_intersecting hf)
      (large_up hu (by omega) hs (by omega) hl (by omega)) (fk t hs ht) (no t hs ht)
      hd (fun j => hx.trans (minDel_le _ _ j)) (Finset.mem_erase.mp hj).1.symm
  intro t i hs ht hi hx _ hw test
  have hne : i ≠ 7 := by omega
  have test' : sTest 1 (pN n t) (eN n) (F (row i) (pN n t) (eN n)) (slope (row i) (pN n t) (eN n))
      (max 0 ((F (row i) (pN n t) (eN n)-F d (pN n t) (eN n))/(pN n t/1))) := by
    simp only [ShadowTest,shadowRow,ite_eq_right hne] at test
    exact test.2
  obtain ⟨a,R,T,h⟩ := (proj t hs ht).whole (test'.1.1.trans_le hw)
  have h1 : (1 : ℝ) = n*eN n := by unfold eN; field_simp
  have hk : 4 ≤ t := by omega
  have b := normalized_test hk (by omega : 2*t ≤ n) he rfl h1 test' h hw (le_max_left _ _)
  rw [add_sub_cancel] at b
  rw [pN_succ,F_step]
  apply b
  intro j _
  unfold wholeVector
  rw [div_one,← show pN n t = prob n t by unfold pN eN prob; ring]
  apply le_trans _ (add_le_add (le_max_right _ _) le_rfl)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith [hx.trans (minDel_le _ _ j)])
    (show 0 ≤ pN n t from mul_nonneg (Nat.cast_nonneg _) he.le)

end
end FranklWang.Barrier
