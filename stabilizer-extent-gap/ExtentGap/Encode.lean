module
public import ExtentGap.Columns

noncomputable section
@[expose] public section
open Classical Finset
namespace ExtentGap
variable {n m r k : ℕ}

def Ortho (u : Bits r → Bits m → ℂ) :=
  ∀ i j, pairing (u i) (u j) = if i = j then 1 else 0

theorem encoded_unit {u : Bits r → Bits m → ℂ} (hu : Ortho u)
    {s : Bits r → ℂ} (hs : pairing s s = 1) :
    pairing (encode u s) (encode u s) = 1 := by
  have hh (i) : pairing (u i) (encode u s) = s i := by
    unfold pairing encode
    simp_rw [mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ j, s j * pairing (u i) (u j) := by
        simp only [pairing,mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
      _ = _ := by simp [hu i]
  change ∑ x, star (∑ i, s i * u i x) * encode u s x = 1
  simp_rw [star_sum,sum_mul]
  rw [sum_comm,← hs]
  apply sum_congr rfl
  intro i _
  rw [← hh i]
  simp only [hh]
  calc
    _ = star (s i) * pairing (u i) (encode u s) := by
      simp only [pairing,mul_sum,star_mul]
      exact sum_congr rfl fun _ _ => by ac_rfl
    _ = _ := by rw [hh]

theorem encoder_of_projective {u : Bits r → Bits m → ℂ} (hu : Ortho u)
    (hp : ∀ s, Stabilizer add s → Projective (encode u s)) : Encoder u := by
  intro s hs
  obtain ⟨c,t,ht,hc⟩ := hp s hs
  refine ⟨c,t,?_,ht,hc⟩
  have h := unit_sq (encoded_unit hu (stabilizer_unit hs))
  simp_rw [hc,norm_mul,mul_pow,← mul_sum,unit_sq (stabilizer_unit ht),mul_one] at h
  nlinarith [norm_nonneg c]

def firstBits (k : ℕ) (x : Bits (r+k)) : Bits r := fun i => x (Fin.castAdd k i)
def lastBits (r : ℕ) (x : Bits (r+k)) : Bits k := fun i => x (Fin.natAdd r i)

theorem col_projective {A : Bits n → Bits m} {K : Bits k → Bits n} {W : Bits r → Bits n}
    (ha : AffineMap A) (hk : additive K) (hw : additive W)
    {P : Bits n → ℂ} (hp : QPhase P)
    (s : Bits r → ℂ) (hs : Stabilizer add s) :
    Projective (encode (fun i => col P A K (W i)) s) := by
  obtain ⟨l,e,t,q,he,ht,hq,hv,hz⟩ := hs
  let H := fun x => phase (q x) * iphase (t x)
  have hh : QPhase H := ⟨t,q,LinearBit.affine ht,hq,fun _ => rfl⟩
  let F (x : Bits (l+k)) := add (W (e (firstBits k x))) (K (lastBits l x))
  have hf : AffineMap F := by
    intro x y z
    change add (W (e (add (add (firstBits k x) (firstBits k y)) (firstBits k z))))
      (K (add (add (lastBits l x) (lastBits l y)) (lastBits l z))) = _
    rw [he.2,hw,hw,hk,hk,exchange,exchange (W (e (firstBits k x)))]
  have h1 : AffineMap (A ∘ F) := by
    intro x y z
    simp only [Function.comp_apply,hf x y z,ha _ _ _]
  have h2 := (hh.comp (show AffineMap (firstBits (r := l) k) from fun _ _ _ => rfl)).mul
    (hp.comp hf)
  apply (push_projective h1 h2).scaleBy ((scale l : ℂ) * scale k)
  intro y
  have hsum : encode (fun i => col P A K (W i)) s y =
      ∑ x, s (e x) * col P A K (W (e x)) y := by
    symm
    apply Fintype.sum_of_injective e (fun _ _ => he.1 _ _)
    · intro i hi
      simp [hz i hi]
    · intro i
      rfl
  rw [hsum,Push,← Equiv.sum_comp (Fin.appendEquiv l k),Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [hv,col,mul_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  have hF : F (Fin.appendEquiv l k (x,i)) = add (W (e x)) (K i) := by
    unfold F firstBits lastBits
    simp [Fin.appendEquiv]
  have hX : firstBits k (Fin.appendEquiv l k (x,i)) = x := by
    funext j
    exact Fin.append_left _ _ _
  simp only [Function.comp_apply,hF,hX,H,iphase]
  by_cases h : A (add (W (e x)) (K i)) = y <;> simp [h]
  ac_rfl

theorem ortho_width {u : Bits r → Bits m → ℂ} (hu : Ortho u) : r ≤ m := by
  have h : LinearIndependent ℂ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hh : pairing (u i) (∑ j, c j • u j) = c i := by
      unfold pairing
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
      rw [sum_comm]
      calc
        _ = ∑ j, c j * pairing (u i) (u j) := by
          simp only [pairing,mul_sum]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
        _ = _ := by simp [hu i]
    rw [hc] at hh
    simpa [pairing] using hh.symm
  have hc := h.fintype_card_le_finrank
  rw [Module.finrank_pi] at hc
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  simpa [Bits] using hc

theorem QPhase.starred {P : Bits r → ℂ} (hp : QPhase P) : QPhase (fun i => star (P i)) := by
  obtain ⟨l,q,hl,hq,h⟩ := hp
  refine ⟨l,xorF q l,hl,quadratic_xor hq hl.quad,?_⟩
  intro i
  dsimp only
  rw [h]
  unfold xorF
  cases q i <;> cases l i <;> simp [iphase,phase,sign]

theorem twist_test {P : Bits r → ℂ} (hp : QPhase P) {s : Bits r → ℂ}
    (hs : Stabilizer add s) : Projective (fun i => P i * s i) := by
  obtain ⟨k,e,l,q,he,hl,hq,hv,hz⟩ := hs
  let H := fun i => phase (q i) * iphase (l i)
  have hh : QPhase H := ⟨l,q,LinearBit.affine hl,hq,fun _ => rfl⟩
  apply (push_projective he.2 ((hp.comp he.2).mul hh)).scaleBy (scale k)
  intro y
  by_cases hy : y ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hy
    have h : Function.Injective e := fun _ _ => he.1 _ _
    simp only [Push,h.eq_iff,sum_ite_eq',mem_univ,ite_true,hv,H,Function.comp_apply,iphase]
    ac_rfl
  · have h i : e i ≠ y := fun h => hy ⟨i,h⟩
    simp [hz _ hy,Push,h]

theorem twist_encoder {P : Bits r → ℂ} (hp : QPhase P) {u : Bits r → Bits m → ℂ}
    (hu : Ortho u) (he : Encoder u) : Encoder (fun i x => P i * u i x) := by
  apply encoder_of_projective
  · intro i j
    have h : pairing (fun x => P i * u i x) (fun x => P j * u j x) =
        star (P i) * P j * pairing (u i) (u j) := by
      simp only [pairing,star_mul,mul_sum]
      exact sum_congr rfl fun _ _ => by ac_rfl
    rw [h,hu i j]
    split
    · subst j
      rw [hp.conj_mul,mul_one]
    · rw [mul_zero]
  · intro s hs
    obtain ⟨c,t,ht,hc⟩ := twist_test hp hs
    obtain ⟨b,w,_,hw,hb⟩ := he t ht
    refine ⟨c*b,w,hw,?_⟩
    intro x
    rw [mul_assoc,← hb]
    simp only [encode,mul_sum]
    apply sum_congr rfl
    intro i _
    have h : P i * s i = c * t i := hc i
    rw [← mul_assoc,mul_comm (s i),h,mul_assoc]

end ExtentGap
