module

public import Chord.KBoxSound2
public import Chord.ECBoxFits

@[expose] public section

/-! The polynomials in m that settle the curvature estimates for a ≥ 16. They are affine in z = 1-mr, so z = 0 and z = 1 suffice. -/

set_option linter.unusedSimpArgs false

namespace Chord.AnalyticKernel.MeanBox

/-- lower bound for W/r: 1/D ≥ 2τ-τ²D -/
noncomputable def tailW (last : Bool) (z m : ℝ) : ℝ :=
  let τ := if last then 3/4+(9/10)*m else 3/5+(8/5)*m
  lowerEOriginVariance m (edge last m)*(2*τ-τ^2*(z*(1-m)+(1-z)*(83/50-(58/25)*m)+1/100000))

/-- upper bound for z(1-δ)(1-δ+m) -/
noncomputable def tailZ (last : Bool) (z m : ℝ) : ℝ := if last then z*(9/625) else (z+(1+2*m)/15*(1-z)*(5+4*m))/9
noncomputable def tailφ (last : Bool) : ℝ := if last then 3/25 else 0

noncomputable def tail₁ (last : Bool) (z m : ℝ) : ℝ := kA₁ m*(tailW last z m+(1-edge last m)-(m+(1+2*m)/15))-kb₂ m
noncomputable def tail₃ (last : Bool) (z m : ℝ) : ℝ :=
  kb₂ m*(2*(tailW last z m+(1-edge last m))-2*(1+z)*(m+(1+2*m)/15)-tailφ last*(16*((1+2*m)/15)))

noncomputable def tailP (i : ℕ) (last : Bool) (z m : ℝ) : ℝ :=
  match i with
  | 1 => tail₁ last z m
  | 2 => 16*tail₁ last z m+kA₀ m*(tailW last z m+(1-edge last m)-(m+(1+2*m)/15))-2*kA₁ m-(2-kκ m+kA₀ m+kb₀ m)/16-
      (if last then (6/25)*(1-2*m) else 0)
  | 3 => tail₃ last z m
  | _ => 16*tail₃ last z m-2*kb₂ m-2*tailZ last z m-tailφ last*((1+2*m)/15*(kb₀ m+2-kκ m))-1/500

theorem tailP001 {m : ℝ} (h₀ : 0 ≤ m) (h₁ : m ≤ 1/2) : 0 ≤ tailP 1 false 0 m := by
  have h : 0 ≤ 1/2-m := by linarith
  rw [show tailP 1 false 0 m = 8679529139/46875000000*(m^6*(1/2-m)^0)+65718570711/78125000000*(m^5*(1/2-m)^1)+399565192957/234375000000*(m^4*(1/2-m)^2)+570997215367/234375000000*(m^3*(1/2-m)^3)+6299071063/2441406250*(m^2*(1/2-m)^4)+983676073/585937500*(m^1*(1/2-m)^5)+11370856/29296875*(m^0*(1/2-m)^6) by simp only [tailP,tail₁,tail₃,tailW,tailZ,tailφ,edge,lowerEOriginVariance,kκ,kA₀,kA₁,kb₀,kb₂,ite_true,Bool.false_eq_true,ite_false]; ring]
  positivity

theorem tailP002 {m : ℝ} (h₀ : 0 ≤ m) (h₁ : m ≤ 1/2) : 0 ≤ tailP 2 false 0 m := by
  have h : 0 ≤ 1/2-m := by linarith
  rw [show tailP 2 false 0 m = 5325397513127/468750000000*(m^6*(1/2-m)^0)+33076610338331/468750000000*(m^5*(1/2-m)^1)+16823929344563/93750000000*(m^4*(1/2-m)^2)+41178445804323/156250000000*(m^3*(1/2-m)^3)+18595726636093/78125000000*(m^2*(1/2-m)^4)+147239198063/1171875000*(m^1*(1/2-m)^5)+1019592609/39062500*(m^0*(1/2-m)^6) by simp only [tailP,tail₁,tail₃,tailW,tailZ,tailφ,edge,lowerEOriginVariance,kκ,kA₀,kA₁,kb₀,kb₂,ite_true,Bool.false_eq_true,ite_false]; ring]
  positivity

theorem tailP003 {m : ℝ} (h₀ : 0 ≤ m) (h₁ : m ≤ 1/2) : 0 ≤ tailP 3 false 0 m := by
  have h : 0 ≤ 1/2-m := by linarith
  rw [show tailP 3 false 0 m = 119204167171/58593750000*(m^6*(1/2-m)^0)+239087481661/23437500000*(m^5*(1/2-m)^1)+2673998458951/117187500000*(m^4*(1/2-m)^2)+226214848333/7812500000*(m^3*(1/2-m)^3)+860012394269/39062500000*(m^2*(1/2-m)^4)+1377696856/146484375*(m^1*(1/2-m)^5)+32401847/19531250*(m^0*(1/2-m)^6) by simp only [tailP,tail₁,tail₃,tailW,tailZ,tailφ,edge,lowerEOriginVariance,kκ,kA₀,kA₁,kb₀,kb₂,ite_true,Bool.false_eq_true,ite_false]; ring]
  positivity

theorem tailP004 {m : ℝ} (h₀ : 0 ≤ m) (h₁ : m ≤ 1/2) : 0 ≤ tailP 4 false 0 m := by
  have h : 0 ≤ 1/2-m := by linarith
  rw [show tailP 4 false 0 m = 592306254539/32958984375*(m^6*(1/2-m)^0)+1134324834949/13183593750*(m^5*(1/2-m)^1)+12920361130559/65917968750*(m^4*(1/2-m)^2)+3521675904991/13183593750*(m^3*(1/2-m)^3)+14845022145263/65917968750*(m^2*(1/2-m)^4)+140967097264/1318359375*(m^1*(1/2-m)^5)+5370798952/263671875*(m^0*(1/2-m)^6) by simp only [tailP,tail₁,tail₃,tailW,tailZ,tailφ,edge,lowerEOriginVariance,kκ,kA₀,kA₁,kb₀,kb₂,ite_true,Bool.false_eq_true,ite_false]; ring]
  positivity

theorem tailP011 {m : ℝ} (h₀ : 0 ≤ m) (h₁ : m ≤ 1/2) : 0 ≤ tailP 1 false 1 m := by
  have h : 0 ≤ 1/2-m := by linarith
  rw [show tailP 1 false 1 m = 8679529139/46875000000*(m^6*(1/2-m)^0)+112013280711/78125000000*(m^5*(1/2-m)^1)+1089500284957/234375000000*(m^4*(1/2-m)^2)+1891754961367/234375000000*(m^3*(1/2-m)^3)+18898988063/2441406250*(m^2*(1/2-m)^4)+2240778073/585937500*(m^1*(1/2-m)^5)+20874856/29296875*(m^0*(1/2-m)^6) by simp only [tailP,tail₁,tail₃,tailW,tailZ,tailφ,edge,lowerEOriginVariance,kκ,kA₀,kA₁,kb₀,kb₂,ite_true,Bool.false_eq_true,ite_false]; ring]
  positivity

theorem tailP012 {m : ℝ} (h₀ : 0 ≤ m) (h₁ : m ≤ 1/2) : 0 ≤ tailP 2 false 1 m := by
  have h : 0 ≤ 1/2-m := by linarith
  rw [show tailP 2 false 1 m = 5325397513127/468750000000*(m^6*(1/2-m)^0)+42008843956331/468750000000*(m^5*(1/2-m)^1)+26474539051763/93750000000*(m^4*(1/2-m)^2)+73553302362323/156250000000*(m^3*(1/2-m)^3)+33999341698093/78125000000*(m^2*(1/2-m)^4)+245708360063/1171875000*(m^1*(1/2-m)^5)+1523898609/39062500*(m^0*(1/2-m)^6) by simp only [tailP,tail₁,tail₃,tailW,tailZ,tailφ,edge,lowerEOriginVariance,kκ,kA₀,kA₁,kb₀,kb₂,ite_true,Bool.false_eq_true,ite_false]; ring]
  positivity

theorem tailP013 {m : ℝ} (h₀ : 0 ≤ m) (h₁ : m ≤ 1/2) : 0 ≤ tailP 3 false 1 m := by
  have h : 0 ≤ 1/2-m := by linarith
  rw [show tailP 3 false 1 m = 75504167171/58593750000*(m^6*(1/2-m)^0)+184454167261/23437500000*(m^5*(1/2-m)^1)+2490368900951/117187500000*(m^4*(1/2-m)^2)+737917903399/23437500000*(m^3*(1/2-m)^3)+1033816240269/39062500000*(m^2*(1/2-m)^4)+573946952/48828125*(m^1*(1/2-m)^5)+40799847/19531250*(m^0*(1/2-m)^6) by simp only [tailP,tail₁,tail₃,tailW,tailZ,tailφ,edge,lowerEOriginVariance,kκ,kA₀,kA₁,kb₀,kb₂,ite_true,Bool.false_eq_true,ite_false]; ring]
  positivity

theorem tailP014 {m : ℝ} (h₀ : 0 ≤ m) (h₁ : m ≤ 1/2) : 0 ≤ tailP 4 false 1 m := by
  have h : 0 ≤ 1/2-m := by linarith
  rw [show tailP 4 false 1 m = 55918751513/10986328125*(m^6*(1/2-m)^0)+47791667261/1464843750*(m^5*(1/2-m)^1)+779743900951/7324218750*(m^4*(1/2-m)^2)+843378710197/4394531250*(m^3*(1/2-m)^3)+1386136220807/7324218750*(m^2*(1/2-m)^4)+13808203696/146484375*(m^1*(1/2-m)^5)+1561588984/87890625*(m^0*(1/2-m)^6) by simp only [tailP,tail₁,tail₃,tailW,tailZ,tailφ,edge,lowerEOriginVariance,kκ,kA₀,kA₁,kb₀,kb₂,ite_true,Bool.false_eq_true,ite_false]; ring]
  positivity

theorem tailP101 {m : ℝ} (h₀ : 0 ≤ m) (h₁ : m ≤ 1/2) : 0 ≤ tailP 1 true 0 m := by
  have h : 0 ≤ 1/2-m := by linarith
  rw [show tailP 1 true 0 m = 897549263/11718750000*(m^6*(1/2-m)^0)+88190834579/234375000000*(m^5*(1/2-m)^1)+512878249159/750000000000*(m^4*(1/2-m)^2)+549990139999/750000000000*(m^3*(1/2-m)^3)+326174680423/468750000000*(m^2*(1/2-m)^4)+25692605431/46875000000*(m^1*(1/2-m)^5)+26027569/146484375*(m^0*(1/2-m)^6) by simp only [tailP,tail₁,tail₃,tailW,tailZ,tailφ,edge,lowerEOriginVariance,kκ,kA₀,kA₁,kb₀,kb₂,ite_true,Bool.false_eq_true,ite_false]; ring]
  positivity

theorem tailP102 {m : ℝ} (h₀ : 0 ≤ m) (h₁ : m ≤ 1/2) : 0 ≤ tailP 2 true 0 m := by
  have h : 0 ≤ 1/2-m := by linarith
  rw [show tailP 2 true 0 m = 922203430859/117187500000*(m^6*(1/2-m)^0)+6052547588113/156250000000*(m^5*(1/2-m)^1)+99153464486447/1500000000000*(m^4*(1/2-m)^2)+357918554174441/7500000000000*(m^3*(1/2-m)^3)+17101047826989/1250000000000*(m^2*(1/2-m)^4)+221488499473/46875000000*(m^1*(1/2-m)^5)+7395531081/3125000000*(m^0*(1/2-m)^6) by simp only [tailP,tail₁,tail₃,tailW,tailZ,tailφ,edge,lowerEOriginVariance,kκ,kA₀,kA₁,kb₀,kb₂,ite_true,Bool.false_eq_true,ite_false]; ring]
  positivity

theorem tailP103 {m : ℝ} (h₀ : 0 ≤ m) (h₁ : m ≤ 1/2) : 0 ≤ tailP 3 true 0 m := by
  have h : 0 ≤ 1/2-m := by linarith
  rw [show tailP 3 true 0 m = 23412519007/14648437500*(m^6*(1/2-m)^0)+162871680511/19531250000*(m^5*(1/2-m)^1)+3502611386467/187500000000*(m^4*(1/2-m)^2)+43307561097041/1875000000000*(m^3*(1/2-m)^3)+10510317884617/625000000000*(m^2*(1/2-m)^4)+323775759823/46875000000*(m^1*(1/2-m)^5)+1937533673/1562500000*(m^0*(1/2-m)^6) by simp only [tailP,tail₁,tail₃,tailW,tailZ,tailφ,edge,lowerEOriginVariance,kκ,kA₀,kA₁,kb₀,kb₂,ite_true,Bool.false_eq_true,ite_false]; ring]
  positivity

theorem tailP104 {m : ℝ} (h₀ : 0 ≤ m) (h₁ : m ≤ 1/2) : 0 ≤ tailP 4 true 0 m := by
  have h : 0 ≤ 1/2-m := by linarith
  rw [show tailP 4 true 0 m = 86282826028/3662109375*(m^6*(1/2-m)^0)+148641930511/1220703125*(m^5*(1/2-m)^1)+3172107386467/11718750000*(m^4*(1/2-m)^2)+39032921097041/117187500000*(m^3*(1/2-m)^3)+9470997884617/39062500000*(m^2*(1/2-m)^4)+293365959823/2929687500*(m^1*(1/2-m)^5)+1772253673/97656250*(m^0*(1/2-m)^6) by simp only [tailP,tail₁,tail₃,tailW,tailZ,tailφ,edge,lowerEOriginVariance,kκ,kA₀,kA₁,kb₀,kb₂,ite_true,Bool.false_eq_true,ite_false]; ring]
  positivity

theorem tailP111 {m : ℝ} (h₀ : 0 ≤ m) (h₁ : m ≤ 1/2) : 0 ≤ tailP 1 true 1 m := by
  have h : 0 ≤ 1/2-m := by linarith
  rw [show tailP 1 true 1 m = 897549263/11718750000*(m^6*(1/2-m)^0)+221163674579/234375000000*(m^5*(1/2-m)^1)+2838334076359/750000000000*(m^4*(1/2-m)^2)+5492034618799/750000000000*(m^3*(1/2-m)^3)+3517346422423/468750000000*(m^2*(1/2-m)^4)+184267439431/46875000000*(m^1*(1/2-m)^5)+120473569/146484375*(m^0*(1/2-m)^6) by simp only [tailP,tail₁,tail₃,tailW,tailZ,tailφ,edge,lowerEOriginVariance,kκ,kA₀,kA₁,kb₀,kb₂,ite_true,Bool.false_eq_true,ite_false]; ring]
  positivity

theorem tailP112 {m : ℝ} (h₀ : 0 ≤ m) (h₁ : m ≤ 1/2) : 0 ≤ tailP 2 true 1 m := by
  have h : 0 ≤ 1/2-m := by linarith
  rw [show tailP 2 true 1 m = 922203430859/117187500000*(m^6*(1/2-m)^0)+8903231996113/156250000000*(m^5*(1/2-m)^1)+260602156972847/1500000000000*(m^4*(1/2-m)^2)+2163303952232441/7500000000000*(m^3*(1/2-m)^3)+339938324632989/1250000000000*(m^2*(1/2-m)^4)+6406001471473/46875000000*(m^1*(1/2-m)^5)+87580185081/3125000000*(m^0*(1/2-m)^6) by simp only [tailP,tail₁,tail₃,tailW,tailZ,tailφ,edge,lowerEOriginVariance,kκ,kA₀,kA₁,kb₀,kb₂,ite_true,Bool.false_eq_true,ite_false]; ring]
  positivity

theorem tailP113 {m : ℝ} (h₀ : 0 ≤ m) (h₁ : m ≤ 1/2) : 0 ≤ tailP 3 true 1 m := by
  have h : 0 ≤ 1/2-m := by linarith
  rw [show tailP 3 true 1 m = 12487519007/14648437500*(m^6*(1/2-m)^0)+116049064511/19531250000*(m^5*(1/2-m)^1)+3295074330467/187500000000*(m^4*(1/2-m)^2)+52031823437041/1875000000000*(m^3*(1/2-m)^3)+15307382202617/625000000000*(m^2*(1/2-m)^4)+534847981823/46875000000*(m^1*(1/2-m)^5)+3407115673/1562500000*(m^0*(1/2-m)^6) by simp only [tailP,tail₁,tail₃,tailW,tailZ,tailφ,edge,lowerEOriginVariance,kκ,kA₀,kA₁,kb₀,kb₂,ite_true,Bool.false_eq_true,ite_false]; ring]
  positivity

theorem tailP114 {m : ℝ} (h₀ : 0 ≤ m) (h₁ : m ≤ 1/2) : 0 ≤ tailP 4 true 1 m := by
  have h : 0 ≤ 1/2-m := by linarith
  rw [show tailP 4 true 1 m = 35832826028/3662109375*(m^6*(1/2-m)^0)+88319314511/1220703125*(m^5*(1/2-m)^1)+2640570330467/11718750000*(m^4*(1/2-m)^2)+43437183437041/117187500000*(m^3*(1/2-m)^3)+13188062202617/39062500000*(m^2*(1/2-m)^4)+472038181823/2929687500*(m^1*(1/2-m)^5)+3061835673/97656250*(m^0*(1/2-m)^6) by simp only [tailP,tail₁,tail₃,tailW,tailZ,tailφ,edge,lowerEOriginVariance,kκ,kA₀,kA₁,kb₀,kb₂,ite_true,Bool.false_eq_true,ite_false]; ring]
  positivity

/-- all four are nonnegative for 0 ≤ z ≤ 1 -/
theorem tailP_nonneg (last : Bool) {m z : ℝ} (h₀ : 0 ≤ m) (h₁ : m ≤ 1/2) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    0 ≤ tailP 1 last z m ∧ 0 ≤ tailP 2 last z m ∧ 0 ≤ tailP 3 last z m ∧ 0 ≤ tailP 4 last z m := by
  have aff (i : ℕ) (hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) : tailP i last z m = (1-z)*tailP i last 0 m+z*tailP i last 1 m := by
    rcases hi with h | h | h | h <;> subst h <;> simp only [tailP,tail₁,tail₃,tailW,tailZ] <;> cases last <;>
      simp only [ite_true,Bool.false_eq_true,ite_false] <;> ring
  have w := sub_nonneg.mpr hz₁
  rw [aff 1 (by simp),aff 2 (by simp),aff 3 (by simp),aff 4 (by simp)]
  cases last
  · exact ⟨add_nonneg (mul_nonneg w (tailP001 h₀ h₁)) (mul_nonneg hz₀ (tailP011 h₀ h₁)),
      add_nonneg (mul_nonneg w (tailP002 h₀ h₁)) (mul_nonneg hz₀ (tailP012 h₀ h₁)),
      add_nonneg (mul_nonneg w (tailP003 h₀ h₁)) (mul_nonneg hz₀ (tailP013 h₀ h₁)),
      add_nonneg (mul_nonneg w (tailP004 h₀ h₁)) (mul_nonneg hz₀ (tailP014 h₀ h₁))⟩
  · exact ⟨add_nonneg (mul_nonneg w (tailP101 h₀ h₁)) (mul_nonneg hz₀ (tailP111 h₀ h₁)),
      add_nonneg (mul_nonneg w (tailP102 h₀ h₁)) (mul_nonneg hz₀ (tailP112 h₀ h₁)),
      add_nonneg (mul_nonneg w (tailP103 h₀ h₁)) (mul_nonneg hz₀ (tailP113 h₀ h₁)),
      add_nonneg (mul_nonneg w (tailP104 h₀ h₁)) (mul_nonneg hz₀ (tailP114 h₀ h₁))⟩

end Chord.AnalyticKernel.MeanBox
