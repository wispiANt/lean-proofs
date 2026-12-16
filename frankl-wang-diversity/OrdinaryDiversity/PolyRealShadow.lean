module

public import OrdinaryDiversity.PolyRealGrowth
public import OrdinaryDiversity.ShadowA
public import OrdinaryDiversity.ShadowB

@[expose] public section

namespace FranklWang.Barrier
noncomputable section

def shadowEnd (i : Nat) := if i = 7 then 1/2 else cutR i
def shadowRow (i : Nat) := if i = 7 then d else row i

def ShadowTest (i : Nat) (p e : ℝ) : Prop :=
  let M := if i = 7 then 1-e else 1
  let low := F d p e
  let x := F (shadowRow i) p e
  let f := slope (shadowRow i) p e
  let B := x+e*f
  let P := p/M
  let u := (p+e)/M
  let a := 2*e
  let b := 3*e
  let c := 4*e
  let sig := (1-e/M)*(1-a/M)*(1-b/M)
  let T := (p-e)*(p-a)*(3-2*p-6*e)/((1-a)*(1-b)*(1-c))
  let D := p*(p-e)*(p-a)*(4-3*p-7*e)/((1-e)*(1-a)*(1-b)*(1-c))
  let H := if i = 7 then (T-x)/(1-P) else max 0 ((x-low)/P)
  let W := (p*p-e*e)/(p*M)
  let ik := e*(M-a)*(M-b)*(M-p-e)/(M*M*p*(p-e))
  let z := 1-u*f*e/B
  let rho := Real.sqrt (1-ik/z^2)
  let V := f*M*(p+e)/p*x/(x+(1-u)*f*e)
  let Z := H+V*e/M
  let E := (M-p-e)*(M-p-a)*(x/p)^2+(p-e)*(3*M-p-c)/(p*(M-p))*x*(1-x)
  let left := E+sig*V*V*e/M-M*W*f*x/B
  let mass := V/rho
  (i = 7 → D < low ∧ low < T) ∧
  (0 < x ∧ x < 1 ∧ 0 < f ∧ B < 2*x ∧ 0 < B ∧ B < 1 ∧ 0 < z ∧ 0 < rho ∧ 0 < V) ∧
  a*sig*V*(rho⁻¹+u)/P < M*W*(2*x/B-1) ∧
  (2*sig*Z*V/(1+rho) < left ∨
     (0 < Z ∧ ∃ j : Nat, sig*psi j mass Z < left))

private theorem two_caps {w : Noise} {sg Z V rho left : A} {s z v r l : ℝ}
    (hs : Sat w sg s) (hz : Sat w Z z) (hv : Sat w V v) (hr : Sat w rho r)
    (hl : Sat w left l) (j : Int)
    (g : (pos (left-scale 2 sg*Z*V/(q 1+rho)) ||
      (pos Z && 0 ≤ j && pos (left-sg*(scale j (sq Z)+sq (V/rho-scale j Z))))) = true) :
    2*s*z*v/(1+r) < l ∨ (0 < z ∧ ∃ k : Nat, s*psi k (v/r) z < l) := by
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at g
  rcases g with g | ⟨⟨g,hj⟩,h⟩
  · left
    exact hl.gt (((hs.two.mul hz).mul hv).div ((satOne w).add hr)) g
  refine Or.inr ⟨hz.pos' g,j.toNat,?_⟩
  have f := hl.gt (hs.mul ((hz.sqr.scale' j).add (((hv.div hr).sub (hz.scale' j)).sqr))) h
  have ej : (j.toNat : ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg hj
  unfold psi; rw [ej]; exact f

private theorem satBranch {w : Noise} {a b : A} {x y : ℝ} (g : Prop) [Decidable g]
    (h : Sat w a x) (j : Sat w b y) : Sat w (if g then a else b) (if g then x else y) := by
  split <;> assumption

set_option maxHeartbeats 1000000 in
private theorem shadow_leaf {w : Noise} {alpha beta : A} {p e : ℝ}
    (i : Nat) (hp : Sat w alpha p) (he : Sat w beta e)
    (ok : shadow i alpha beta = true) : ShadowTest i p e := by
  have o := satOne w
  have M := satBranch (i = 7) (o.sub he) o
  have low := (poly_sound d hp he).1
  obtain ⟨x,f⟩ := poly_sound (shadowRow i) hp he
  have B := x.add (he.mul f)
  have P := hp.div M
  have u := (hp.add he).div M
  have a := he.two
  have b : Sat w (scale 3 beta) (3*e) := by simpa only [Int.cast_ofNat] using he.scale' 3
  have c : Sat w (scale 4 beta) (4*e) := by simpa only [Int.cast_ofNat] using he.scale' 4
  have sig := ((o.sub (he.div M)).mul (o.sub (a.div M))).mul (o.sub (b.div M))
  have q3 : Sat w (q 3) 3 := by simpa only [Int.cast_ofNat] using satq w 3
  have q4 : Sat w (q 4) 4 := by simpa only [Int.cast_ofNat] using satq w 4
  have p3 : Sat w (scale 3 alpha) (3*p) := by simpa only [Int.cast_ofNat] using hp.scale' 3
  have m3 : Sat w (scale 3 (if i=7 then q 1-beta else q 1))
      (3*(if i=7 then 1-e else 1)) := by simpa only [Int.cast_ofNat] using M.scale' 3
  have e6 : Sat w (scale 6 beta) (6*e) := by simpa only [Int.cast_ofNat] using he.scale' 6
  have e7 : Sat w (scale 7 beta) (7*e) := by simpa only [Int.cast_ofNat] using he.scale' 7
  have T := (((hp.sub he).mul (hp.sub a)).mul ((q3.sub hp.two).sub e6)).div
    (((o.sub a).mul (o.sub b)).mul (o.sub c))
  have D := (((hp.mul (hp.sub he)).mul (hp.sub a)).mul ((q4.sub p3).sub e7)).div
    ((((o.sub he).mul (o.sub a)).mul (o.sub b)).mul (o.sub c))
  have H := satBranch (i=7) ((T.sub x).div (o.sub P)) (((x.sub low).div P).clip')
  have W := ((hp.mul hp).sub (he.mul he)).div (hp.mul M)
  have ik := (((he.mul (M.sub a)).mul (M.sub b)).mul ((M.sub hp).sub he)).div
    (((M.mul M).mul hp).mul (hp.sub he))
  have z := o.sub (((u.mul f).mul he).div B)
  have rho := (o.sub (ik.div z.sqr)).sqrt
  have V := ((((f.mul M).mul (hp.add he)).div hp).mul x).div (x.add (((o.sub u).mul f).mul he))
  have Z := H.add ((V.mul he).div M)
  have E := ((((M.sub hp).sub he).mul ((M.sub hp).sub a)).mul (x.div hp).sqr).add
    (((((hp.sub he).mul ((m3.sub hp).sub c)).div (hp.mul (M.sub hp))).mul x).mul (o.sub x))
  have left := (E.add ((((sig.mul V).mul V).mul he).div M)).sub ((((M.mul W).mul f).mul x).div B)
  have loss := (((a.mul sig).mul V).mul (rho.invert.add u)).div P
  have pay := (M.mul W).mul ((x.two.div B).sub o)
  have eq : (if i=7 then poly d alpha beta else poly (row i) alpha beta) =
      poly (shadowRow i) alpha beta := by unfold shadowRow; split <;> rfl
  simp only [shadow,eq,Bool.and_eq_true,List.all_cons,List.all_nil,and_true] at ok
  obtain ⟨⟨⟨g,h⟩,j⟩,k⟩ := ok
  refine ⟨?_,?_,pay.gt loss j,two_caps sig Z V rho left _ k⟩
  · intro hi
    simp only [hi,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at g
    exact ⟨low.gt D g.1,T.gt low g.2⟩
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  exact ⟨x.pos' h1,o.gt x h2,f.pos' h3,x.two.gt B h4,B.pos' h5,o.gt B h6,
    z.pos' h7,rho.pos' h8,V.pos' h9⟩

theorem shadow_real {i : Nat} {p e : ℝ} (hi : i ≤ 7)
    (hp : 197/800 ≤ p) (hp' : p ≤ shadowEnd i) (hl : 0 ≤ e) (hh : e ≤ 1/200) :
    ShadowTest i p e := by
  let top := if i = 7 then 500000000000 else cut i
  have cert : ∃ t, verify (shadow i) t ⟨246250000000,top,0,5000000000⟩ = true := by
    unfold top
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,shadow0⟩
    · exact ⟨_,shadow1⟩
    · exact ⟨_,shadow2⟩
    · exact ⟨_,shadow3⟩
    · exact ⟨_,shadow4⟩
    · exact ⟨_,shadow5⟩
    · exact ⟨_,shadow6⟩
    · exact ⟨_,shadow7⟩
  obtain ⟨tree,hv⟩ := cert
  have bound : (S : ℝ)*p ≤ top := by
    unfold top
    unfold shadowEnd cutR at hp'
    split_ifs at hp' ⊢
    · unfold S; push_cast; linarith
    rw [mul_comm]
    exact (le_div_iff₀ (by unfold S; norm_num : (0 : ℝ) < S)).mp hp'
  obtain ⟨w,a,b,ha,hb,g⟩ := liftBox hv
    ⟨by unfold S; push_cast; linarith,bound,scaled_e hl hh⟩
  exact shadow_leaf i ha hb g

end
end FranklWang.Barrier
