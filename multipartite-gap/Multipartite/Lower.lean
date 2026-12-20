module
public import Multipartite.Choose
public import Multipartite.Rates
public import Multipartite.Integers
public import Multipartite.Blocks
public import Multipartite.Scale
@[expose] public section
namespace Gap.Construction
open Real

theorem buildBlock {d D Q T : ℕ} (hd : 100 ≤ d) (hD : 0 < D) (hQ : Q.Prime)
    (hT : T.Prime) (ht : 2*Q ≤ T) (ht' : 10*d ≤ T) :
    let e := (d:ℝ)⁻¹
    let C := 10*(d:ℝ)
    let v := 64*C/e
    4*exp v ≤ D → 1 ≤ e*Q → exp v ≤ ((Q-1:ℕ):ℝ) →
      32*C*D ≤ e^3*Q → (10:ℝ)+((4*(Q*Q) : ℕ):ℝ) ≤ e^2*T/8 → 256 ≤ e^6*T →
      ∃ b : Block, (2-30*e)*b.colors ≤ (b.n:ℝ) := by
  intro e C v hvD hq hq' hq'' hL hT'
  obtain ⟨i⟩ := integers hd hD hQ.pos ht ht'
  have hd' : (100:ℝ) ≤ d := by exact_mod_cast hd
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ 1/100 := by simpa [e,one_div] using one_div_le_one_div_of_le (by norm_num) hd'
  have hc : 1 ≤ C := by unfold C; linarith
  have hv : v*e = 64*C := div_mul_cancel₀ _ he.ne'
  have hv' : 0 ≤ v := by unfold v; positivity
  have h₁ := population i.hm i.hP (show 1 ≤ d by omega)
  have h₂ := hash_cost (D := D) i.hB (by exact_mod_cast i.buckets) hvD
  have hm : 0 < (i.m:ℝ) := Nat.cast_pos.mpr i.hm
  have hB : (i.B:ℝ) ≤ i.m := Nat.cast_le.mpr i.hBm
  have h₃ := losses he he' hc hm (show (1:ℝ) ≤ Q by exact_mod_cast hQ.pos)
    hv h₂ i.mark i.cut
  obtain ⟨hs,ht₁,ht₂,hh,hmean,hf⟩ := slack he he' hL hT'
  have hr := final_rates hm hc hB h₁ (by positivity) he he' (Nat.cast_pos.mpr hD)
    hq'' (Nat.cast_pos.mpr hT.pos) i.load ht₁ hf
  have htp := Nat.cast_pos (α := ℝ) |>.mpr hT.pos
  have hl : 0 < 1-e := by linarith
  have hq₀ : exp v ≤ (Q:ℝ) := hq'.trans (Nat.cast_le.mpr (Nat.sub_le _ _))
  refine ⟨⟨i.m,i.P,Q,i.B,i.a,T,⌊(1-3*e)*T⌋₊,i.n,i.g,i.c,i.s,d^(3*i.m),4*(Q*Q),
    e,v,v,exp (-(2*C)*i.m),e,v,6*C*i.m,(1-e)*T,e,e*T/2,
    hQ,hT,i.hB,i.hn,i.hc,hs,by positivity,i.hmP,he,by linarith,hq,i.floor,
    i.cut.ge,i.mark.le,i.size.le,hv',dirs_rate hc i.hm i.hP hv hq',hv',
    rare_rate hc hv hq₀,avoidance i.hm i.hP (by omega),
    sparse_rate i.hm i.hP hQ.pos rfl hc h₁ (by positivity),
    he.le,by linarith,hv',?_,?_,?_,hr.1,decay hm hc hB h₁ (by positivity),
    by positivity,he.le,by linarith,by nlinarith,hh,by positivity,i.hg,hmean,i.ratio,hr.2⟩,i.budget⟩
  · rw [Nat.cast_mul,i.mean]; exact ht₂
  · rw [Nat.cast_mul,mul_assoc _ (4*i.a/(i.B:ℝ))]; exact h₃.1
  · rw [mul_assoc _ (4*i.a/(i.B:ℝ))]; exact h₃.2

theorem blocks : FixedMultiples := by
  intro ε hε
  obtain ⟨d,D,Q,T,hd,hD,hQ,hT,ht,ht',hε',a,b,c,f,g,h⟩ := select ε hε
  obtain ⟨B,hB⟩ := buildBlock hd hD hQ hT ht ht' a b c f g h
  exact ⟨B.colors,B.n,B.colors_pos,(mul_le_mul_of_nonneg_right (sub_le_sub_left hε' 2)
    (Nat.cast_nonneg B.colors)).trans hB,B.scale⟩
end Gap.Construction

theorem Gap.lower : Gap.Lower := Gap.lower_of_fixed Gap.Construction.blocks
