module

public import Joined.WindowRepairs.AdverseConstants
public import Joined.WindowRepairs.AdverseFamily

@[expose] public section

/-! 18.6, steps 3 and 4 along a sequence: good pools have probability `≥ c m^{j-3}ξ`. -/

namespace WindowRepairs

open Finset Filter Window WindowHomogeneous Window.Location
open scoped BigOperators Topology

/-- From the mean density in good pools to the probability of good pools. -/
theorem count_of_mean {L Q p e P S x D W mm : ℝ} (hL : 0 < L) (hp : 0 < p)
    (hm : 0 < mm) (hx : 0 < x) (hP : 0 ≤ P) (hW : 0 < W)
    (hmean : L*p ≤ Q*e+L*p/2) (hcs : e^2 ≤ S*P) (hS : S*x ≤ D*p^2) (hD : 0 < D)
    (hr : W^2*Q^2 ≤ mm*L^2) : W^2/(4*D*mm)*x ≤ P := by
  have h₁ : L*p/2 ≤ Q*e := by linarith
  have h₂ : (L*p/2)^2 ≤ Q^2*(S*P) := by
    calc
      _ ≤ (Q*e)^2 := pow_le_pow_left₀ (by positivity) h₁ 2
      _ = Q^2*e^2 := by ring
      _ ≤ _ := by gcongr
  have h₃ : (L*p/2)^2*x*W^2 ≤ D*p^2*P*(mm*L^2) := by
    calc
      _ ≤ Q^2*(S*P)*x*W^2 := by gcongr
      _ = (S*x)*P*(W^2*Q^2) := by ring
      _ ≤ _ := mul_le_mul (by gcongr) hr (by positivity) (by positivity)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have h₄ : 0 < L^2*p^2 := by positivity
  refine le_of_mul_le_mul_left ?_ h₄
  calc
    L^2*p^2*(W^2*x) = 4*((L*p/2)^2*x*W^2) := by ring
    _ ≤ 4*(D*p^2*P*(mm*L^2)) := by gcongr
    _ = _ := by ring

theorem unusual_le {t β : ℝ} (ht : 0 < t) (hβ : 0 < β) :
    2*Real.exp (-(β^2/16*(1/t^2))) ≤ 32/β^2*t^2 := by
  have := exp_neg_le (x := β^2/16*(1/t^2)) (by positivity)
  calc
    _ ≤ 2*(1/(β^2/16*(1/t^2))) := by gcongr
    _ = _ := by field_simp; norm_num

/-- The errors of step 3 are small against `L𝗉`. -/
theorem error_small {k : ℕ} {p x t u v ρ G L₀ c₁ β w : ℝ} (hx : 0 < x) (ht : 0 < t) (htx : t ≤ x)
    (ht₁ : t ≤ 1) (hc₁ : 0 < c₁) (hp : c₁/2*x ≤ p) (hβ : 0 < β) (hw : 0 < w)
    (hG : G = 32/β^2+1/w) (hL₀ : 0 < L₀) (hu₀ : 0 ≤ u) (hu : u ≤ 32/β^2*t^2)
    (hv : v ≤ 32/β^2*t^2) (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ x/w)
    (h₁ : (k+1:ℕ)*(4*G^(1/2:ℝ))*x^(1/4:ℝ) ≤ L₀/4*(c₁/2)^(1/4:ℝ))
    (h₂ : t ≤ L₀*c₁/8/(64/β^2)) :
    v+(k+1:ℕ)*(2*p^(3/4:ℝ)*u^(1/2:ℝ)+2*p^(3/4:ℝ)*ρ^(1/2:ℝ))+u ≤ L₀*p/2 := by
  have hG₀ : 0 < G := by rw [hG]; positivity
  have hp₀ : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hB : 0 < 32/β^2 := by positivity
  have hW : 0 < 1/w := by positivity
  have ht₂ : t^2 ≤ x := by nlinarith
  have huG : u ≤ G*x := by
    rw [hG]; have := mul_le_mul_of_nonneg_left ht₂ hB.le
    have := mul_pos hW hx; linarith
  have hρG : ρ ≤ G*x := by
    rw [hG]; have := mul_pos hB hx
    have e : x/w = 1/w*x := by ring
    linarith
  have h₃ : v+u ≤ L₀*p/4 := by
    rw [le_div_iff₀ (by positivity)] at h₂
    have h₄ : v+u ≤ (t*(64/β^2))*t := by
      have : (t*(64/β^2))*t = 2*(32/β^2*t^2) := by ring
      linarith
    calc
      _ ≤ (t*(64/β^2))*t := h₄
      _ ≤ (L₀*c₁/8)*x := mul_le_mul h₂ htx ht.le (by positivity)
      _ = L₀*(c₁/2*x)/4 := by ring
      _ ≤ _ := by gcongr
  have h₅ : (k+1:ℕ)*(2*p^(3/4:ℝ)*u^(1/2:ℝ)+2*p^(3/4:ℝ)*ρ^(1/2:ℝ)) ≤ L₀*p/4 := by
    calc
      _ ≤ (k+1:ℕ)*(2*p^(3/4:ℝ)*(G*x)^(1/2:ℝ)+2*p^(3/4:ℝ)*(G*x)^(1/2:ℝ)) := by gcongr
      _ = p^(3/4:ℝ)*x^(1/4:ℝ)*((k+1:ℕ)*(4*G^(1/2:ℝ))*x^(1/4:ℝ)) := by
        have e : x^(1/2:ℝ) = x^(1/4:ℝ)*x^(1/4:ℝ) := by
          rw [← Real.rpow_add hx]; norm_num
        rw [Real.mul_rpow hG₀.le hx.le,e]; ring
      _ ≤ p^(3/4:ℝ)*x^(1/4:ℝ)*(L₀/4*(c₁/2)^(1/4:ℝ)) := by gcongr
      _ = p^(3/4:ℝ)*(c₁/2*x)^(1/4:ℝ)*(L₀/4) := by
        rw [Real.mul_rpow (by positivity) hx.le]; ring
      _ ≤ p^(3/4:ℝ)*p^(1/4:ℝ)*(L₀/4) := by gcongr
      _ = _ := by rw [← Real.rpow_add hp₀]; norm_num; ring
  linarith

/-- Steps 3 and 4 at one index. -/
theorem adverse_index {s : HomogeneousSequence} {i j k n₀ : ℕ} {F : Family (s.N i)}
    {c₁ D C β β₁ w e μ L₀ G : ℝ} (hi : Good s i) (hc₁ : 0 < c₁) (hD : 0 < D)
    (hFs : ∀ X ∈ F, |score (s.coeff i) X| ≤ C)
    (hp : c₁/2*s.xi i ≤ dens (s.d i) F)
    (hS : rowAvg ((k+2)*s.d i) univ (fun U => (rowAvg (s.d i) U fun X => ind (X ∈ F))^2)*
        (((k+2:ℕ):ℝ)^j*s.xi i) ≤ D*(dens (s.d i) F)^2)
    (hN : 18432 ≤ s.N i) (hr : n₀+(k+2)+5 ≤ s.r i)
    (hsmall : Small (s.coeff i) (s.d i) (k+2) β β₁ (s.tau i) (2*C+1) w)
    (hroom : Room (s.coeff i) (s.d i) (k+2) β β₁ (s.tau i) C w w e μ n₀)
    (hw₁ : w ≤ 1) (hβ : 0 < β) (hN₂ : 2 ≤ β*s.N i) (hL₀ : L₀ = (w/6)^(k+1))
    (hK : w/6 ≤ Kl β₁ (s.tau i) w μ) (hK₁ : Kl β₁ (s.tau i) w μ ≤ 1)
    (hrat : (w/24)^2*((Kp β₁ (s.tau i) w)^k*√(k+1))^2 ≤
      (k+2:ℕ)*((Kl β₁ (s.tau i) w μ)^(k+1))^2)
    (hG : G = 32/β^2+1/w) (hτ₁ : s.tau i ≤ 1)
    (h₁ : (k+1:ℕ)*(4*G^(1/2:ℝ))*(s.xi i)^(1/4:ℝ) ≤ L₀/4*(c₁/2)^(1/4:ℝ))
    (h₂ : s.tau i ≤ L₀*c₁/8/(64/β^2)) :
    (w/24)^2/(4*D*(k+2:ℕ))*(((k+2:ℕ):ℝ)^j*s.xi i) ≤ rowAvg ((k+2)*s.d i) univ (fun U => ind
        (GoodPool (support s i) F (s.coeff i) β w w (s.d i) (k+2) U)) := by
  have hSc := scores_of_good hi
  have hτ := hSc.tau_pos
  have hξ : 0 < s.xi i := xi_pos hi
  have hw := hsmall.w_pos
  have hK₀ : 0 < Kl β₁ (s.tau i) w μ := lt_of_lt_of_le (by positivity) hK
  have hp₀ : 0 < dens (s.d i) F := lt_of_lt_of_le (by positivity) hp
  have hmean := good_mean (A := support s i) hSc hN (by omega) (by omega) hsmall hroom hFs hK₀.le hK₁
  have hu := sq_tail hSc (m := k+2) (by omega) (by omega) hβ hroom.beta hN₂
  have hu₁ := sq_tail hSc (m := 1) le_rfl (by omega) hβ hroom.beta hN₂
  rw [one_mul] at hu₁
  simp only [Nat.cast_one,mul_one] at hu₁
  have hbad : rowAvg (s.d i) univ (fun X => ind (¬RowOk (s.coeff i) β X)) ≤
      32/β^2*(s.tau i)^2 := by
    refine (rowAvg_mono fun X _ _ => ind_mono fun hh => ?_).trans (hu₁.trans (unusual_le hτ hβ))
    exact not_le.mp hh
  have hsq : rowAvg ((k+2)*s.d i) univ (fun U => ind (β*(k+2:ℕ) <
      |sq (s.coeff i) U-(k+2:ℕ)|)) ≤ 32/β^2*(s.tau i)^2 := by
    refine hu.trans (le_trans ?_ (unusual_le hτ hβ))
    gcongr
    exact_mod_cast (by omega : 1 ≤ k+2)
  have hρ : dens (s.d i) (failing (support s i) (s.coeff i) (s.d i) w) ≤ s.xi i/w :=
    (failing_dens hi hw hw₁).trans (by gcongr; exact discrepancy_le_xi)
  have herr := error_small (k := k)
    (ρ := dens (s.d i) (failing (support s i) (s.coeff i) (s.d i) w)) hξ hτ tau_le_xi hτ₁ hc₁ hp hβ hw hG
    (by rw [hL₀]; positivity) (rowAvg_nonneg fun _ _ _ => ind_nonneg _) hbad hsq
    (rowAvg_nonneg fun _ _ _ => ind_nonneg _) hρ h₁ h₂
  have hL : L₀ ≤ (Kl β₁ (s.tau i) w μ)^(k+1) := by
    rw [hL₀]; exact pow_le_pow_left₀ (by positivity) hK _
  have hLp := mul_le_mul_of_nonneg_right hL hp₀.le
  refine count_of_mean (L := (Kl β₁ (s.tau i) w μ)^(k+1)) (p := dens (s.d i) F)
    (pow_pos hK₀ _) hp₀ (by positivity) (by positivity)
    (rowAvg_nonneg fun _ _ _ => ind_nonneg _) (by positivity) ?_ (rowAvg_event_sq _ _) hS hD hrat
  linarith

/-- The numerical constants of steps 3 and 4. -/
theorem adverse_numbers {b C : ℝ} (hb : 0 < b) (hb₁ : b < 1) (hC : 0 < C) (k : ℕ) :
    ∃ (β β₁ μ e : ℝ) (n₀ : ℕ), 0 < β ∧ β₁ = 1/(16*(k+2:ℕ)) ∧ 4*μ^2*(k+2:ℕ) ≤ 1 ∧
      b/(8*(k+2:ℕ)) ≤ 1/16 ∧
      ∀ {N d : ℕ} {v : Fin N → ℝ} {τ : ℝ}, (∀ x, |v x| ≤ τ) → (2*(2*C+1+2))^2 ≤ β₁*d →
        Small v d (k+2) β β₁ τ (2*C+1) (b/(8*(k+2:ℕ))) ∧
        Room v d (k+2) β β₁ τ C (b/(8*(k+2:ℕ))) (b/(8*(k+2:ℕ))) e μ n₀ := by
  set M : ℝ := ((k+2:ℕ):ℝ) with hM
  have hM₂ : 2 ≤ M := by rw [hM]; exact_mod_cast (by omega : 2 ≤ k+2)
  have hM₀ : 0 < M := by linarith
  obtain ⟨w,hwd⟩ : ∃ w, w = b/(8*M) := ⟨_,rfl⟩
  obtain ⟨μ,hμd⟩ : ∃ μ, μ = b/(2*M) := ⟨_,rfl⟩
  obtain ⟨β₁,hβ₁d⟩ : ∃ β₁, β₁ = 1/(16*M) := ⟨_,rfl⟩
  obtain ⟨β,hβd⟩ : ∃ β, β = β₁/(2*M) := ⟨_,rfl⟩
  have hw : 0 < w := by rw [hwd]; positivity
  have hwM : 8*w*M = b := by rw [hwd]; field_simp
  have hμ : 0 < μ := by rw [hμd]; positivity
  have hμM : 2*μ*M = b := by rw [hμd]; field_simp
  have hβ₁ : 0 < β₁ := by rw [hβ₁d]; positivity
  have hβM : 16*β₁*M = 1 := by rw [hβ₁d]; field_simp
  have hβ : 0 < β := by rw [hβd]; positivity
  have hββ : 2*M*β = β₁ := by rw [hβd]; field_simp
  have hμw : μ = 4*w := by rw [hμd,hwd]; field_simp; norm_num
  have hβ₁' : β₁ ≤ 1/16 := by nlinarith
  have hβ' : β ≤ 1 := by nlinarith
  have hw₁ : w ≤ 1/16 := by nlinarith
  have hμ₁ : 4*μ^2*M ≤ 1 := by
    have : 4*μ^2*M = 2*μ*(2*μ*M) := by ring
    rw [this,hμM]; nlinarith
  obtain ⟨n₀,hn₀⟩ := exists_nat_ge (2+(1+M)/β₁+(C+1)/(μ/2))
  have ha₁ : 0 < (1+M)/β₁ := by positivity
  have ha₂ : 0 < (C+1)/(μ/2) := by positivity
  have hn₂ : (2:ℝ) ≤ n₀ := by linarith
  have h₁ : 1+M ≤ β₁*n₀ := by
    have : (1+M)/β₁ ≤ n₀ := by linarith
    rw [div_le_iff₀ hβ₁] at this; linarith
  have h₂ : (C+1)/n₀ ≤ μ/2 := by
    have : (C+1)/(μ/2) ≤ n₀ := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    rw [div_le_iff₀ (by linarith)]; linarith
  refine ⟨β,β₁,μ,2*w,n₀,hβ,hβ₁d,hμ₁,by rw [← hwd]; exact hw₁,?_⟩
  rw [← hwd]
  intro N d v τ hv hd
  have hCC : (2*(C+2))^2 ≤ β₁*d :=
    (pow_le_pow_left₀ (by positivity) (by linarith) 2).trans hd
  exact ⟨⟨hβ.le,hββ.le,hβ₁',hd,by positivity,hv,hw,by linarith⟩,
    ⟨hβ',⟨hβ₁.le,hβ₁'⟩,hv,hw.le,hw.le,by linarith,by change M*(2*w) ≤ 1; linarith,hC.le,
      by exact_mod_cast hn₂,h₁,hCC,by linarith,h₂,by linarith⟩⟩

/-- Steps 3 and 4: good pools have probability at least `c m^{j-3}ξ`, `c` depending on `b`
and `c₁` only. -/
theorem adverse_count {b c₁ : ℝ} (hb : 0 < b) (hb₁ : b < 1) (hc₁ : 0 < c₁) {m j : ℕ} (hm : 2 ≤ m)
    (hj : 0 < j) {ε : ℝ} {s : HomogeneousSequence} (hs : s.Valid ε) :
    ∃ β : ℝ, ∀ᶠ i in atTop, c₁*s.xi i ≤ s.tail b i → ∃ F : Family (s.N i),
      AdverseRows s i j b (60/c₁+3) F ∧
      (b/(8*m)/24)^2/(4*(1+3/c₁)*m)*((m:ℝ)^j*s.xi i) ≤ rowAvg (m*s.d i) univ (fun U => ind
        (GoodPool (support s i) F (s.coeff i) β (b/(8*m)) (b/(8*m)) (s.d i) m U)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hC : 0 < 60/c₁+3 := by positivity
  obtain ⟨β,β₁,μ,e,n₀,hβ,hβ₁,hμ,hw₁,hnum⟩ := adverse_numbers hb hb₁ hC k
  have hM₀ : (0:ℝ) < (k+2:ℕ) := by positivity
  have hβ₁₀ : 0 < β₁ := by rw [hβ₁]; positivity
  have hw : 0 < b/(8*(k+2:ℕ)) := by positivity
  obtain ⟨w,hwd⟩ : ∃ w, w = b/(8*(k+2:ℕ)) := ⟨_,rfl⟩
  obtain ⟨L₀,hL₀⟩ : ∃ L₀, L₀ = (w/6)^(k+1) := ⟨_,rfl⟩
  obtain ⟨G,hG⟩ : ∃ G, G = 32/β^2+1/w := ⟨_,rfl⟩
  rw [← hwd] at hnum hw₁ hw
  have hL : 0 < L₀ := by rw [hL₀]; positivity
  have hE : Tendsto (fun i => (k+1:ℕ)*(4*G^(1/2:ℝ))*(s.xi i)^(1/4:ℝ)) atTop (𝓝 0) := by
    have := ((xi_tendsto hs).rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 1/4)) (p := 1/4)).const_mul
      ((k+1:ℕ)*(4*G^(1/2:ℝ)))
    rwa [Real.zero_rpow (by norm_num),mul_zero] at this
  have hτs := hs.2.2.2.1
  refine ⟨β,?_⟩
  filter_upwards [eventually_good hs,adverse_family (b := b) hc₁ (by omega : 1 ≤ k+2) hj hs,
    hE.eventually_le_const (show 0 < L₀/4*(c₁/2)^(1/4:ℝ) by positivity),
    hτs.eventually_le_const (show 0 < L₀*c₁/8/(64/β^2) by positivity),
    hτs.eventually_le_const (show 0 < w/(1280*(k+2:ℕ)) by positivity),
    hτs.eventually_le_const (show 0 < 1/(2*(j:ℝ)+1) by positivity),
    hs.1.eventually_ge_atTop (n₀+(k+2)+5),
    hs.2.1.eventually_ge_atTop ⌈(2*(2*(60/c₁+3)+1+2))^2/β₁⌉₊,
    eventually_card hs 18432,eventually_card hs ⌈2/β⌉₊]
    with i hi hF hEi hτ₂ hτ₃ hτ₄ hr hd hN hN₂
  intro ht
  obtain ⟨F,hF,hp,hS⟩ := hF ht
  refine ⟨F,hF,?_⟩
  have hSc := scores_of_good hi
  have hτ := hSc.tau_pos
  rw [le_div_iff₀ (by positivity)] at hτ₃ hτ₄
  have hd' : (2*(2*(60/c₁+3)+1+2))^2 ≤ β₁*s.d i := by
    have := Nat.ceil_le.mp hd
    rw [div_le_iff₀ hβ₁₀] at this; linarith
  have hN₃ : 2 ≤ β*s.N i := by
    have := Nat.ceil_le.mp hN₂
    rw [div_le_iff₀ hβ] at this; linarith
  have hj₀ : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have hjτ : 0 ≤ j*s.tau i := by positivity
  obtain ⟨hsmall,hroom⟩ := hnum hSc.bound hd'
  obtain ⟨hK,hK₁,hrat⟩ := slot_ratio (k := k) (M := μ) hw (by linarith) hτ.le hμ (by linarith)
  rw [← hβ₁] at hK hK₁ hrat
  have hFs : ∀ X ∈ F, |score (s.coeff i) X| ≤ 60/c₁+3 := fun X hX =>
    abs_le.mpr ⟨hF.lower X hX,by
      have h₁ := hF.upper X hX
      have h₂ : 0 < 60/c₁ := by positivity
      linarith⟩
  rw [← hwd]
  exact adverse_index hi hc₁ (by positivity) hFs hp hS hN hr hsmall hroom (by linarith) hβ hN₃
    hL₀ hK hK₁ hrat hG (by linarith) hEi hτ₂

end WindowRepairs
