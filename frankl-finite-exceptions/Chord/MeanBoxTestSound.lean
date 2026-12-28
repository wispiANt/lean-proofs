module

public import Chord.MeanBoxTestParts

@[expose] public section

/-! Soundness of `test`. -/

namespace Chord.AnalyticKernel.MeanBox

private theorem natDiv (x y : ℕ) : Nat.div x y = x/y := rfl
private theorem c (n : ℕ) : (0 : ℝ) ≤ n := Nat.cast_nonneg n

/-- The four signs of `Z` in terms of the products bounded separately. -/
theorem Z_eq (lo pos : Bool) {a ra R k g f M V h A₀ A₁ β : ℝ} (ha : 0 < a) (hV : 0 < V) :
    let A := A₀+A₁*a
    let W := (1+h)*(V*(g/(1+h*V*g)))
    let s : ℝ := if lo then 1 else -1
    let η : ℝ := if lo = pos then -1 else 1
    Z lo pos a ra R k g f M V h A₀ A₁ β = (f*(a*ra)+k)*(A+s*R)-s*M-A-A₀*ra-2*A₁*(a*ra)+
      ((A+η*(β/a/V))*W+η*(β/V*(f*ra-(1/2-k)/a))) := by
  intro A W s η
  unfold Z
  change s*((f*(a*ra)+k)*R-M)+A*(W+(f*(a*ra)+k)-1)-A₀*ra-2*A₁*(a*ra)+η*(β*(W+(f*(a*ra)+k)-1/2)/(V*a)) = _
  field_simp; ring

/-- The product term from below; `s = 1` for a lower and `s = -1` for an upper test. -/
theorem part_prod {lo : Bool} {p m q Al Ah Rl Rh : ℕ} {j A R : ℝ} (hp : (p : ℝ) ≤ max (1048576*j) 0)
    (hm : max (-(1048576*j)) 0 ≤ m) (hq : max (1048576*j) 0 ≤ q) (hAl : (Al : ℝ) ≤ 1048576*A)
    (hAh : 1048576*A ≤ Ah) (hRl : (Rl : ℝ) ≤ 1048576*R) (hRh : 1048576*R ≤ Rh) :
    ((Bool.rec (p*(Al-Rh)) (p*(Al+Rl)) lo : ℕ) : ℝ)-
      ((Bool.rec (m*(Ah-Rl)+q*(Rh-Al)) (m*(Ah+Rh)) lo : ℕ) : ℝ) ≤
      1048576*1048576*(j*(A+(if lo then 1 else -1)*R)) := by
  cases lo
  · have h := prod_lower (X := 1048576*A-1048576*R) (v := ((Rh-Al : ℕ) : ℝ)) hp (sub_le_max hAl hRh) (c _) hm (max_le_sub hAh hRl) hq
      (by rw [neg_sub]; exact max_le_sub hRh hAl)
    simp only [Bool.false_eq_true,ite_false]; push_cast at h ⊢; linarith
  · have hA := (c Al).trans hAl; have hR := (c Rl).trans hRl
    have h := prod_lower (X := 1048576*A+1048576*R) (q := Al+Rl) (t := Ah+Rh) (v := 0) hp
      (le_max_of_le_left (by linarith)) (by linarith [c Al,c Rl]) hm (max_le (by linarith) (by linarith [c Ah,c Rh])) hq
      (max_le (by linarith) le_rfl)
    simp only [ite_true]; push_cast at h ⊢; linarith

/-- The final sum. -/
private theorem assemble {P N tk tn Ah A₀ A₁ rah rh e z : ℕ} {jX sM A w η x y : ℝ}
    (hP : (P : ℝ)-N ≤ 1048576*1048576*jX) (hM : (tk : ℝ)-tn ≤ -(1048576*sM)) (hA : 1048576*A ≤ Ah)
    (hx : (A₀ : ℝ)*(1048576*x) ≤ A₀*rah) (hy : (A₁ : ℝ)*(1048576*y) ≤ A₁*rh)
    (hw : (z : ℝ) ≤ 1048576*1048576*w) (hη : -(e : ℝ) ≤ 1048576*1048576*η)
    (h : (tn+Ah)*1048576+(A₀*rah+2*A₁*rh)+N+e ≤ tk*1048576+P+z) :
    0 ≤ jX-sM-A-(A₀ : ℝ)/1048576*x-2*((A₁ : ℝ)/1048576)*y+(w+η) := by
  have h' : (((tn+Ah)*1048576+(A₀*rah+2*A₁*rh)+N+e : ℕ) : ℝ) ≤ (tk*1048576+P+z : ℕ) := Nat.cast_le.mpr h
  push_cast at h'
  linarith

theorem test_sound {pos : Bool} {a₀ a₁ m₀ m₁ : ℕ} {B : Bounds} {T : Test} {a ra R k g f M V h : ℝ}
    (ha₀ : (a₀ : ℝ)/1024 ≤ a) (ha₁ : a ≤ (a₁ : ℝ)/1024) (ha : 0 < a) (hg : 0 ≤ g)
    (E : Encloses B a ra R k g) (F : Fits T m₀ m₁ f M V h) (ht : test pos a₀ a₁ m₀ m₁ B T = true) :
    0 ≤ Z T.lo pos a ra R k g f M V h (T.A₀/1048576) (T.A₁/1048576) (T.b/1048576) := by
  obtain ⟨ral,rah,Rl,Rh,rl,rh,kl,kh,Dl,Dh,q₀,p₀,gah⟩ := B
  obtain ⟨lo,fp,fn,tp,tn,k₁,v₀,v₁,n₀,n₁,A₀,A₁,b,hm⟩ := T
  obtain ⟨hral,hrah,hRl,hRh,hrl,hrh,hkl,hkh,hDl,hDh,hq₀,hp₀,hgah⟩ := E
  obtain ⟨hf,hM,hVl,hV₀,hy,hcap,hh₀,hh⟩ := F
  simp only at hral hrah hRl hRh hrl hrh hkl hkh hDl hDh hq₀ hp₀ hgah hf hM hVl hV₀ hy hcap hh ⊢
  have hAl := part_A (A₀ := A₀) (A₁ := A₁) ha₀
  have hAh := part_A' (A₀ := A₀) (A₁ := A₁) ha₁
  have hVn := part_V hVl hV₀
  have hVn₀ : 0 < v₀-Nat.succ (v₁*m₁/16384) := Nat.sub_pos_of_lt hV₀
  have hV : 0 < V := by have : (0 : ℝ) < ((v₀-Nat.succ (v₁*m₁/16384) : ℕ) : ℝ) := by exact_mod_cast hVn₀
                        linarith
  have hsat := part_sat hq₀ hp₀ (mul_nonneg hh₀ hV.le) (part_cap hy hcap)
  have hav := part_AV hAl hVn
  have hbv := part_bV (b := b) hVn₀ hVn
  obtain ⟨J₁,J₂,J₃⟩ := part_j hf hrl hrh hkl hkh
  have hP := part_prod (lo := lo) J₁ J₂ J₃ hAl hAh hRl hRh
  have t₂ := fl (k₁*m₀) 16384
  have t₄ := mul_le_mul_of_nonneg_left hrah (c A₀); have t₅ := mul_le_mul_of_nonneg_left hrh (c A₁)
  have hη := part_eta (b := b) hbv hV hf hrah hral hDl
  have hη' := part_eta' (b := b) hbv hV hf hrah hral hDh
  have hs₁ := part_plus (b := b) ha ha₁ hh₀ hV hsat hav
  have hs₂ := part_minus (b := b) ha ha₀ hh₀ hV hsat hav
  have hs₃ := part_small (b := b) ha hh₀ hh hV hg hav hq₀ hp₀ hgah
  simp only [test,seq_eq,ite'_eq,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,natDiv] at ht
  rw [Z_eq lo pos ha hV]

  set Al := A₀+A₁*a₀/1024
  set Ah := A₀+Nat.succ (A₁*a₁/1024)
  set j := f*(a*ra)+k
  set A := (A₀ : ℝ)/1048576+(A₁ : ℝ)/1048576*a
  set W := (1+h)*(V*(g/(1+h*V*g)))
  set av := Al*(v₀-Nat.succ (v₁*m₁/16384))/1048576
  set bv := Nat.succ (b*1048576/(v₀-Nat.succ (v₁*m₁/16384)))
  set eh := bv*(Nat.succ (fp*rah/1048576)-(fn*ral/1048576+Dl))
  set el := bv*(Nat.succ (fn*rah/1048576)+Dh-fp*ral/1048576)
  set sat := p₀*1048576/Nat.succ (q₀+Nat.succ ((n₀+(n₁*m₁+16383)/16384)*
    (1048576-(n₀+(n₁*m₁+16383)/16384))/1048576)*p₀/1048576)
  generalize (Bool.rec ((kl+fp*rl/1048576-Nat.succ (fn*rh/1048576))*(Al-Rh))
    ((kl+fp*rl/1048576-Nat.succ (fn*rh/1048576))*(Al+Rl)) lo : ℕ) = P at hP ht
  generalize (Bool.rec ((Nat.succ (fn*rh/1048576)-(kl+fp*rl/1048576))*(Ah-Rl)+
    (Nat.succ (kh+fp*rh/1048576)-fn*rl/1048576)*(Rh-Al))
    ((Nat.succ (fn*rh/1048576)-(kl+fp*rl/1048576))*(Ah+Rh)) lo : ℕ) = N at hP ht
  set S₁ := (av+b*1024/a₁)*sat
  set S₂ := (av-Nat.succ (b*1024/a₀))*sat
  set S₃ := (1048576+hm)*(Nat.succ (b*gah/1048576)-av*p₀/q₀)
  set η := (b : ℝ)/1048576/V*(f*ra-(1/2-k)/a)
  set jX := j*(A+(if lo = true then 1 else -1)*R)
  set sM := (if lo = true then 1 else -1)*M with hsM
  have hM' : ((tp+k₁*m₀/16384 : ℕ) : ℝ)-tn ≤ -(1048576*sM) := by
    refine le_trans ?_ (hM.trans_eq (by rw [hsM]; cases lo <;> simp))
    push_cast at t₂ ⊢; linarith
  have key {w e : ℝ} {z e' : ℕ} (hw : (z : ℝ) ≤ 1048576*1048576*w) (he : -(e' : ℝ) ≤ 1048576*1048576*e)
      (h : (tn+Ah)*1048576+(A₀*rah+2*A₁*rh)+N+e' ≤ (tp+k₁*m₀/16384)*1048576+P+z) :
      0 ≤ jX-sM-A-(A₀ : ℝ)/1048576*ra-2*((A₁ : ℝ)/1048576)*(a*ra)+(w+e) :=
    assemble hP hM' hAh t₄ t₅ hw he h
  have plus (h : (tn+Ah)*1048576+(A₀*rah+2*A₁*rh)+N+el ≤ (tp+k₁*m₀/16384)*1048576+P+S₁) :
      0 ≤ jX-sM-A-(A₀ : ℝ)/1048576*ra-2*((A₁ : ℝ)/1048576)*(a*ra)+((A+1*((b : ℝ)/1048576/a/V))*W+1*η) := by
    rw [one_mul,one_mul]; exact key hs₁ hη' h
  have e₁ : A+(-1)*((b : ℝ)/1048576/a/V) = A-(b : ℝ)/1048576/a/V := by ring
  have hη₂ : -(eh : ℝ) ≤ 1048576*1048576*(-1*η) := hη.trans_eq (by ring)
  have hs₄ : -((eh+S₃ : ℕ) : ℝ) ≤ 1048576*1048576*(((A-(b : ℝ)/1048576/a/V)*W)+(-1)*η) := by
    rw [Nat.cast_add,mul_add]; linarith only [hs₃,hη₂]
  have minus (h : (tn+Ah)*1048576+(A₀*rah+2*A₁*rh)+N+eh+S₃ ≤ (tp+k₁*m₀/16384)*1048576+P) :
      0 ≤ jX-sM-A-(A₀ : ℝ)/1048576*ra-2*((A₁ : ℝ)/1048576)*(a*ra)+((A+(-1)*((b : ℝ)/1048576/a/V))*W+(-1)*η) := by
    rw [e₁]
    have := key (z := 0) (w := 0) (by simp) hs₄ (by rw [← add_assoc,add_zero]; exact h)
    rwa [zero_add] at this
  have minus' (h₀ : b*1024 ≤ av*a₀) (h : (tn+Ah)*1048576+(A₀*rah+2*A₁*rh)+N+eh ≤ (tp+k₁*m₀/16384)*1048576+P+S₂) :
      0 ≤ jX-sM-A-(A₀ : ℝ)/1048576*ra-2*((A₁ : ℝ)/1048576)*(a*ra)+((A+(-1)*((b : ℝ)/1048576/a/V))*W+(-1)*η) := by
    rw [e₁]; exact key (hs₂ h₀) hη₂ h
  have neg (h : (if (b*1024).ble (av*a₀) = true then
        ((tn+Ah)*1048576+(A₀*rah+2*A₁*rh)+N+eh).ble ((tp+k₁*m₀/16384)*1048576+P+S₂)
      else ((tn+Ah)*1048576+(A₀*rah+2*A₁*rh)+N+eh+S₃).ble ((tp+k₁*m₀/16384)*1048576+P)) = true) :
      0 ≤ jX-sM-A-(A₀ : ℝ)/1048576*ra-2*((A₁ : ℝ)/1048576)*(a*ra)+((A+(-1)*((b : ℝ)/1048576/a/V))*W+(-1)*η) := by
    split_ifs at h with hc
    · exact minus' (Nat.le_of_ble_eq_true hc) (Nat.le_of_ble_eq_true h)
    · exact minus (Nat.le_of_ble_eq_true h)
  clear_value S₁ S₂ S₃ η eh el jX sM
  rcases Bool.eq_false_or_eq_true lo with h | h <;> rcases Bool.eq_false_or_eq_true pos with h' | h' <;>
    subst h <;> subst h' <;> simp only [Bool.false_eq_true,reduceCtorEq,ite_true,ite_false] at ht ⊢
  · exact neg ht
  · exact plus (Nat.le_of_ble_eq_true ht)
  · exact plus (Nat.le_of_ble_eq_true ht)
  · exact neg ht

end Chord.AnalyticKernel.MeanBox
