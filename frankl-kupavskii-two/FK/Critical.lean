module

public import FK.Trim
public import FK.Analytic
public import FK.CubeBound
public import FK.Mixed
public import FK.Square
public import FK.SquareFinite
public import FK.SquareLarge
public import FK.ShiftedUpper
public import EMC.Trim
public import EMC.Moments
public import EMC.SquareScalar

@[expose] public section

/-! The critical layer for ranks at least seven. -/

open Finset UniformEMC EMC
open EMC.Cert (κ d)

namespace FK

set_option maxHeartbeats 1000000 in
private theorem exclude_outside
    {n k : ℕ} (hn : n = 3*k+1) (hk : 7 ≤ k)
    {i j : Fin n} (hi : i.val = 0) (hj : j.val = 1)
    (F : Finset (Finset (Fin n))) (hs : Shifted F) (hu : ∀ X ∈ F, X.card = k)
    (h : NoThree F) (hc : F.card = hmSize n k + 1)
    (hd : (dPart F i j).Nonempty) : False := by
  have hN : Fintype.card (Fin n) = 3*k+1 := (Fintype.card_fin n).trans hn
  have hl : k < Fintype.card (Fin n) := by omega
  have hk' : 0 < k := by omega
  have hk₃ : 3 ≤ k := by omega
  let A := layer k (univ : Finset (Fin n))
  let G := ind F
  let L := lin (coeff k G)
  let m := avg A (Y k G)
  let w := κ k * ∑ r, coeff k G r ^ 2
  have hA : A.Nonempty := powersetCard_nonempty.mpr (by rw [card_univ]; omega)
  have ha : avg A G = density k := avg_density hk hn hu hc
  have ha0 : 0 < density k := by
    have hp := Nat.choose_pos (show k ≤ 3*k+1 by omega)
    unfold density
    positivity
  have hb : ∀ X ∈ A, G X = 0 ∨ G X = 1 := by
    intro X _
    by_cases hx : X ∈ F <;> simp [G,ind,hx]
  have hM := shiftMono_ind hs k
  have hanti := coeff_antitone hk' hl hM
  have hzero := sum_coeff k G
  have hw : avg A (fun X => L X ^ 2) = w := avg_lin_sq_critical hk₃ hN hzero
  obtain ⟨hwl,hwh,hU,hGL,hUL,hU2,hproj⟩ := Analytic.spectral_bounds hk₃ hN G ha hb m w rfl hw
  obtain ⟨hml,hmh,hweight⟩ := Analytic.swap_bounds ha0 hk' hN h hM ha i (fun _ => by omega)
  have hYL := avg_Y_mul_lin_ge hk' hl hM (Z := Y k G) (d := d k)
    (fun _ _ hij => delta_Y_ge hk' hN h hM hij)
  rw [hw] at hYL
  have finish {p : Cert.Params} {M lo hi' : ℝ}
      (sg : Cert.Signs p k (density k) M lo hi')
      (h3 : κ k * (∑ r, coeff k G r ^ 3) ≤ M * w)
      (hmlo : lo ≤ m) (hmhi : m ≤ hi') : False :=
    FK.square_contradiction (coeff := coeff k G)
      sg hA hb (Y_nonneg hk' hN h) ha hU (avg_lin hl.le hzero) hw hGL hUL rfl
      hYL hproj hU2 rfl (lin_cube_critical hk₃ hN hzero) (lin_fourth_critical hk₃ hN hzero)
      h3 hmlo hmhi hwl hwh
  have hκ : 0 ≤ κ k := by unfold κ; positivity
  by_cases small : k ≤ 19
  · obtain ⟨l,r,M,hr,hmlo,hmhi⟩ := Cert.cover hk small hml hmh
    obtain ⟨p,sg⟩ := Cert.smallSigns hr
    have hpair := mixed_small hn hk small hu h hs hc hi hj hd
    have hcap := coordCap_bound hk hn ha i
    have ei : i = ⟨0,by omega⟩ := Fin.ext hi
    have ej : j = ⟨1,by omega⟩ := Fin.ext hj
    rw [ei] at hweight hcap hpair
    rw [ej] at hpair
    have h3 := Cube.bound hn hk ha rfl hanti hr hmlo hmhi hwl hweight hcap hpair
    refine finish sg ?_ hmlo hmhi
    unfold w
    rw [mul_left_comm M]
    exact mul_le_mul_of_nonneg_left h3 hκ
  · have big : 20 ≤ k := by omega
    obtain ⟨hlo,hhi⟩ := density_loss big
    obtain ⟨⟨p,sg⟩,weight⟩ := Cert.largeSigns (by exact_mod_cast big : (20:ℝ) ≤ k)
      (show EMC.Cert.a k - 1/80000 < density k by linarith only [hhi]) (by linarith only [hlo])
    have hpair := mixed_large hn big hu h hs hc hi hj hd
    have hbnd : 25 * (κ k * coeff k G i ^ 2) ≤ 17 * w :=
      (mul_le_mul_of_nonneg_left hweight (by norm_num : (0:ℝ) ≤ 25)).trans
        (weight m w hml hmh hwl).le
    exact finish sg (EMC.Square.cubic hκ rfl (hanti (by omega))
      (fun r hr => hanti (by omega)) hpair hbnd) hml hmh

/-- A shifted family at the critical ground-set size cannot exceed the
Hilton–Milner candidate if it has a member avoiding the first two points. -/
theorem critical (k : ℕ) (hk : 7 ≤ k) : ShiftedUpper (3*k+1) k (hmSize (3*k+1) k) := by
  intro F hs hu h hw
  by_contra! hf
  obtain ⟨G,sub,sg,cg,X,hx,dx⟩ := trim hk rfl hu hs hw hf
  have ug := fun S hS => hu S (sub hS)
  have ng : NoThree G := by
    rintro ⟨A,ha,B,hb,C,hc,d,e,f⟩
    exact h ⟨A,sub ha,B,sub hb,C,sub hc,d,e,f⟩
  let i : Fin (3*k+1) := ⟨0,by omega⟩
  let j : Fin (3*k+1) := ⟨1,by omega⟩
  have di : i ∉ X := fun hi => disjoint_left.mp dx hi (by simp [block,i])
  have dj : j ∉ X := fun hj => disjoint_left.mp dx hj (by simp [block,j])
  exact exclude_outside rfl hk (i:=i) (j:=j) rfl rfl G sg ug ng cg
    ⟨X,mem_dPart.mpr ⟨hx,di,dj⟩⟩

end FK
