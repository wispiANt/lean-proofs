module
public import JEvents
public import JHigh
public import JReverseCount
public import JBalance
@[expose] public section
namespace Joint
open KSRandom Finset KSAttachment Pin Filter Topology Par
noncomputable section
variable {n b : ℕ} {c ε a : ℝ}

theorem variance (hc : 0 < c) (hn : 0 < (n:ℝ)) (hp : 0 ≤ c/n) (hq : c/n ≤ 1) :
    (avg (c/n) (fun s => |(flow n (c/n)).gap s|))^2 ≤ c^3*n*(10+2*c^3) := by
  apply Flow.variance _ hp hq (K:=10+2*c^3) _ (fun s =>
    mul_le_mul_of_nonneg_right (cap hc hn s) (by positivity))
  rintro s ⟨x,y,z,w⟩ hm
  have e := (abs_le.mp (change hc hn (x,y,z,w) hm)).1
  obtain ⟨h,hy,hz,hw,d,e⟩ := mem_fwd.mp hm
  have r : ((rev3 (triple s x y z w)).card:ℝ) ≤ (rev3 s).card + 10 := by
    exact_mod_cast triple_R h hy hz hw d e
  have u := mul_le_mul_of_nonneg_left r (pow_nonneg (sub_nonneg.mpr hq) 3)
  unfold Flow.gap
  change (1-c/n)^3 * (rev3 (triple s x y z w)).card - (flow n (c/n)).rate (move s (x,y,z,w)) -
    ((1-c/n)^3 * (rev3 s).card - (flow n (c/n)).rate s) ≤ _
  nlinarith [show (1-c/n)^3 ≤ 1 by exact pow_le_one₀ (sub_nonneg.mpr hq) (by linarith)]

theorem small_gap (hc : 0 < c) (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, avg (c/n) (fun s => |(flow n (c/n)).gap s|) * (1/(a*n)) ≤ ε := by
  filter_upwards [valid hc.le,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (c^3*(10+2*c^3)/(ε*a)^2))] with n hn h
  rw [div_le_iff₀ (by positivity)] at h
  have pos := hn.1
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  apply le_trans (variance hc pos hn.2.1 hn.2.2.le)
  linarith only [mul_le_mul_of_nonneg_right h pos.le]

theorem combined {c : ℝ} (he : Real.exp 1 < c) : ∃ δ > (0:ℝ),
    U.Typical c (fun n E => δ*n ≤ (Par.isoV E).card ∧ δ*n ≤ (highV E).card) := by
  have hc := ((Real.exp_pos _).trans he).le
  obtain ⟨a,ha,h⟩ := PSize.isolates_large hc
  obtain ⟨b,hb,g⟩ := high_law he
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro z hz
  refine URect.Usually.imp hc (U.Typical.both hc h g z hz) ?_
  rintro n hn s ⟨i,j⟩
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hn.le).trans i,
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hn.le).trans j⟩

theorem bias (hc : Real.exp 1 < c) (hb : b < 2) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Data n × Data n → Prop,
      |mass (c/n) (fun s => A (observe (U.net s)) ∧ big (U.net s) % 2 = b) -
        mass (c/n) (fun s => A (observe (U.net s))) / 2| ≤ ε := by
  have hp := (Real.exp_pos _).trans hc
  obtain ⟨δ,hd,hl⟩ := combined hc
  let a := c^3*δ^4/24
  have ha : 0 < a := by unfold a; positivity
  let L := c^3/a
  have hL : 0 < L := by unfold L; positivity
  let η := ε*a/(2*c^3)
  have hη : 0 < η := by unfold η; positivity
  have good := U.Typical.both hp.le hl (giant hp hη)
  filter_upwards [valid hp.le,good (ε/(4+2*L)) (by positivity),
    small_gap hp ha he,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4/δ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*c^6/(ε*a^2)))]
    with n hn g q d t
  have pos := hn.1
  rw [div_le_iff₀ hd,mul_comm] at d
  rw [div_le_iff₀ (by positivity)] at t
  rw [le_div_iff₀ (by positivity),mul_comm] at g
  have y : 2*c^3*η/a = ε := by unfold η; field_simp
  have u : 2*c^6/(a^2*n) ≤ ε := by rw [div_le_iff₀ (by positivity)]; linarith
  let bad := fun s : Board n => ¬ ((δ*n ≤ (isoV (U.net s)).card ∧ δ*n ≤ (highV (U.net s)).card) ∧
    ((W s).card:ℝ) ≤ big (U.net s) + η*n)
  change (4+2*L)*mass (c/n) bad ≤ ε at g
  have bound (s : Board n) : (flow n (c/n)).rate s ≤ L*(a*n) := by
    apply le_trans (cap hp pos s)
    unfold L
    exact le_of_eq (by field_simp)
  intro A
  apply le_trans (joint_bias (flow n (c/n)) hn.2.1 hn.2.2.le hb
    (fun s => A (observe (U.net s))) bad (mul_pos ha pos)
    (K:=2*ε) (D:=2*c^3) (by positivity) bound ?_)
  · linarith only [g,q]
  intro s h
  obtain ⟨⟨hi,hw⟩,ht⟩ := not_not.mp h
  obtain ⟨T,sub,small,inc,ok⟩ := select pos ht
  refine ⟨lower hp pos d hi hw,choices s T,inc,?_,?_⟩
  · have r : (c/n)^3*(choices s T).card ≤ c^3*n :=
      le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card inc))
        (by positivity : 0 ≤ (c/n)^3)) (cap hp pos s)
    apply le_trans (add_le_add
      (mul_le_mul_of_nonneg_right (lost hp pos hη sub small) (by positivity))
      (mul_le_mul_of_nonneg_right r (by positivity)))
    apply le_trans (b:=2*c^3*η/a + 2*c^6/(a^2*n)) (le_of_eq (by field_simp))
    linarith only [u,y]
  intro m hm
  exact ⟨iff_of_eq (congrArg A (ok m hm).1),(ok m hm).2,change hp pos m (inc hm)⟩

#print axioms bias
end
end Joint
