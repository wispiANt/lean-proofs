module

public import OrdinaryDiversity.PolyRealEnds

@[expose] public section

namespace FranklWang.Barrier
noncomputable section

def denom4 (s e : ℝ) := (1-s-2*e)*(1-s-3*e)-(s-2*e)*(s-3*e)
def spectral (s e v : ℝ) :=
  let R := s*(s-e)*(s-2*e)/((1-s)*(1-s-e)*(1-4*e))
  let A3 := R*(1-v)*(1-v-e)*(1-v-2*e)/(v*(v-e)*(v-2*e))
  ((1-4*e)/(1-v-2*e))^2*A3
def gden (s e v : ℝ) :=
  let factor := (1-2*e)/(s-e)*v*(1-s)/((1-v)*s)
  2*(1-v)*((1-2*e)/(v-e)-Real.sqrt (spectral s e v*factor))
def gnum (s e L mu v : ℝ) :=
  let tau := (1-v)*(1-v-e)/(v*(v-e))
  1+tau-Real.sqrt ((tau-1)^2+spectral s e v*(L⁻¹+mu-1))
def GR (s e L mu v : ℝ) := gnum s e L mu v / gden s e v
def Ggood (s e L mu v : ℝ) :=
  0 < gden s e v ∧ 0 < gnum s e L mu v ∧ 0 < denom4 s e ∧
    (s-3*e)*(1-v-3*e)*(1-4*e) < (v-3*e)*denom4 s e

theorem Sat.two {w : Noise} {a : A} {x : ℝ} (h : Sat w a x) :
    Sat w (scale 2 a) (2*x) := by simpa only [Int.cast_ofNat] using h.scale' 2

theorem Sat.divPos {w : Noise} {a b : A} {x : ℝ} (hb : Sat w b x) (_ha : Sat w a y)
    (ok : (a/b).ok = true) : 0 < x := by
  have hp : pos b = true := (Bool.and_eq_true_iff.mp
    (show (a.ok && (inv b).ok) = true from ok)).2
  exact hb.pos' hp

theorem G_sound {w : Noise} {s e l m v : A} {x y z u p : ℝ}
    (hs : Sat w s x) (he : Sat w e y) (hl : Sat w l z) (hm : Sat w m u) (hv : Sat w v p) :
    Sat w (G s e l m v) (GR x y z u p) ∧
      ((G s e l m v).ok = true → Ggood x y z u p) := by
  have o := satOne w
  have a := he.two
  have b : Sat w (scale 3 e) (3*y) := by simpa only [Int.cast_ofNat] using he.scale' 3
  have c : Sat w (scale 4 e) (4*y) := by simpa only [Int.cast_ofNat] using he.scale' 4
  have R := ((hs.mul (hs.sub he)).mul (hs.sub a)).div
    (((o.sub hs).mul ((o.sub hs).sub he)).mul (o.sub c))
  have A3 := (((R.mul (o.sub hv)).mul ((o.sub hv).sub he)).mul ((o.sub hv).sub a)).div
    ((hv.mul (hv.sub he)).mul (hv.sub a))
  have D := (((o.sub hs).sub a).mul ((o.sub hs).sub b)).sub ((hs.sub a).mul (hs.sub b))
  have E := ((o.sub c).div ((o.sub hv).sub a)).sqr.mul A3
  have tau := ((o.sub hv).mul ((o.sub hv).sub he)).div (hv.mul (hv.sub he))
  have factor := ((((o.sub a).div (hs.sub he)).mul hv).mul (o.sub hs)).div ((o.sub hv).mul hs)
  have den := (o.sub hv).two.mul (((o.sub a).div (hv.sub he)).sub (E.mul factor).sqrt)
  have num := (o.add tau).sub (((tau.sub o).sqr.add (E.mul ((hl.invert.add hm).sub o))).sqrt)
  have val := num.div den
  constructor
  · intro ok
    simp only [G,Bool.and_eq_true] at ok
    exact val ok.1.1.1
  intro ok
  simp only [G,Bool.and_eq_true] at ok
  exact ⟨den.divPos num ok.1.1.1,num.pos' ok.1.1.2,D.pos' ok.1.2,
    ((hv.sub b).mul D).gt (((hs.sub b).mul ((o.sub hv).sub b)).mul (o.sub c)) ok.2⟩

def muR (s e : ℝ) := (1-s)*(1-s-e)/(s*(s-e))

def GrowthTest (i r : Nat) (p e : ℝ) :=
  let s := sR r e
  let mu := muR s e
  let Gp := GR s e (edgeR i r e) mu
  let g := Ggood s e (edgeR i r e) mu
  g p ∧ g (p+e) ∧
  Qs i p e < (p*Gp p+(1-p-e)*Gp (p+e))/((1-e)*(1-LR r e/edgeR (i+1) r e))

private theorem validG {x y z u v c : A} (ok : pos ((x*y+z*u)/v-c) = true) : y.ok = true ∧ u.ok = true := by
  change (((((x.ok && y.ok) && (z.ok && u.ok)) && (inv v).ok) && c.ok) && _) = true at ok
  simp only [Bool.and_eq_true] at ok
  exact ⟨ok.1.1.1.1.2,ok.1.1.1.2.2⟩

private theorem growth_leaf {w : Noise} {a b : A} {p e : ℝ}
    (i r : Nat) (hp : Sat w a p) (he : Sat w b e) (ok : growth i r a b = true) :
    GrowthTest i r p e := by
  have o := satOne w
  have hs := real_s r he
  have L := real_L hs he
  have mu := ((o.sub hs).mul ((o.sub hs).sub he)).div (hs.mul (hs.sub he))
  have x := G_sound hs he (edge_sound i r he) mu hp
  have y := G_sound hs he (edge_sound i r he) mu (hp.add he)
  have den := (o.sub he).mul (o.sub (L.div (edge_sound (i+1) r he)))
  have num := (hp.mul x.1).add (((o.sub hp).sub he).mul y.1)
  unfold growth at ok
  have h := validG ok
  exact ⟨x.2 h.1,y.2 h.2,(num.div den).gt (cubic_sound i hp he).2 ok⟩

theorem growth_real {i r : Nat} {p e : ℝ} (hi : i < 6) (hr : r < 4)
    (hp : cutR i ≤ p) (hp' : p ≤ 1/2) (hl : 0 ≤ e) (hh : e ≤ 1/200) :
    GrowthTest i r p e := by
  have cert : ∃ t, verify (growth i r) t ⟨cut i,500000000000,0,5000000000⟩ = true := by
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 by omega) with rfl|rfl|rfl|rfl
    · exact ⟨_,growth0_0⟩
    · exact ⟨_,growth0_1⟩
    · exact ⟨_,growth0_2⟩
    · exact ⟨_,growth0_3⟩
    · exact ⟨_,growth1_0⟩
    · exact ⟨_,growth1_1⟩
    · exact ⟨_,growth1_2⟩
    · exact ⟨_,growth1_3⟩
    · exact ⟨_,growth2_0⟩
    · exact ⟨_,growth2_1⟩
    · exact ⟨_,growth2_2⟩
    · exact ⟨_,growth2_3⟩
    · exact ⟨_,growth3_0⟩
    · exact ⟨_,growth3_1⟩
    · exact ⟨_,growth3_2⟩
    · exact ⟨_,growth3_3⟩
    · exact ⟨_,growth4_0⟩
    · exact ⟨_,growth4_1⟩
    · exact ⟨_,growth4_2⟩
    · exact ⟨_,growth4_3⟩
    · exact ⟨_,growth5_0⟩
    · exact ⟨_,growth5_1⟩
    · exact ⟨_,growth5_2⟩
    · exact ⟨_,growth5_3⟩
  obtain ⟨tree,hv⟩ := cert
  have low : (cut i : ℝ) ≤ S*p := by
    rw [mul_comm]
    exact (div_le_iff₀ (by unfold S; norm_num : (0 : ℝ) < S)).mp hp
  obtain ⟨w,a,b,ha,hb,g⟩ := liftBox hv
    ⟨low,by unfold S; push_cast; linarith,scaled_e hl hh⟩
  exact growth_leaf i r ha hb g

end
end FranklWang.Barrier
