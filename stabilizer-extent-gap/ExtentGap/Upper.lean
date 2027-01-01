module
public import ExtentGap.Blocks

noncomputable section
public section
open Classical
namespace ExtentGap

theorem encoded_form (m n : ℕ) : EncodedForm m n := by
  intro s hs
  obtain ⟨t,e,l,q,he,hl,hq,hv,hz⟩ := hs
  let A := fun x => (e x).1
  let B := fun x => (e x).2
  let P := fun x => phase (q x) * iphase (l x)
  have hp : QPhase P := ⟨l,q,LinearBit.affine hl,hq,fun _ => rfl⟩
  have ha : AffineMap A := fun x y z => congrArg Prod.fst (he.2 x y z)
  have hb : AffineMap B := fun x y z => congrArg Prod.snd (he.2 x y z)
  obtain ⟨k,K,hK⟩ := param_exists ha.closed
  have hrad := radical_closed (A := A) hp hb
  obtain ⟨u,R,hR⟩ := param_exists hrad
  obtain ⟨r,W,hw,hsep,hfull⟩ := complement_param (sum_closed hrad ha.closed)
  have h : Blocks A B P W R K :=
    ⟨ha,hb,fun x y h1 h2 => he.1 _ _ (Prod.ext h1 h2),hp,hR,hK,hw,hsep,hfull⟩
  have he1 := encoder_of_projective h.ortho_left
    (fun s' hs' => col_projective ha hR.lin hw hp s' hs')
  have he2 := encoder_of_projective h.ortho_right
    (fun s' hs' => col_projective hb hK.lin hw hp s' hs')
  refine ⟨r,_,_, le_min (ortho_width h.ortho_left) (ortho_width h.ortho_right),
    twist_encoder (hp.comp hw.affine).starred h.ortho_left he1,he2,h.factor s ?_ hz⟩
  intro x
  change s (e x) = _
  rw [hv,mul_assoc]
  rfl

theorem sharp_ratio_upper {m n : ℕ} (u : Bits m → ℂ) (v : Bits n → ℂ) :
    ratio u v ≤ (9604:ℝ) * 2^(min m n) / ((min m n:ℕ) + (1:ℝ))^2 := by
  simpa [bound,show (4:ℝ)*49^2=9604 by norm_num] using ratio_upper (encoded_form m n) u v

theorem sharp_gap_upper (n : ℕ) : gap n ≤ 9604 * 2^n / ((n:ℝ)+1)^2 := by
  simpa [bound,show (4:ℝ)*49^2=9604 by norm_num] using gap_upper (encoded_form n n)

end ExtentGap
