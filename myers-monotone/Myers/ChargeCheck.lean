module

public import Myers.PaymentCertificate

@[expose] public section

open Finset
noncomputable section
namespace Myers.Payment.Charge

/-! Integer evaluation of the two kernels for the local charge bound. -/
def tri (i : ℕ) := (i+2)*(i+1)/2
theorem tri_eq (i) : tri i = R 2 i := by
  rw [R,w_choose,Nat.choose_two_right]
  rfl

-- Force coordinates before evaluating the prefixes. The kernel can then
-- share the repeated evaluations from adjacent supporting-line checks.
def forceN (x : ℕ) (f : ℕ → ℕ) : ℕ := Nat.casesOn x (f 0) (fun i => f i.succ)
theorem forceN_eq (x : ℕ) (f : ℕ → ℕ) : forceN x f = f x := by cases x <;> rfl

def A (x : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) (1-x) fun k r => r + (tri (k+1)-x)

def B (x y : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) (1-x-y) fun k r => r + (A x (k+1)-y)

def Haux (x y : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) (1-x-y) fun k r => r + B x y (k+1)

def H (x y h : ℕ) := forceN x fun u => forceN y fun v => Haux u v h

theorem H_eq (x y h) : H x y h = Hodd 2 x y h := by
  rw [H,forceN_eq,forceN_eq]
  have a (k) : A x k = P (fun i => R 2 i-x) k := by
    induction k with
    | zero => rw [P_zero]; rfl
    | succ k ih =>
      rw [P_succ,← ih,← tri_eq]
      rfl
  have b (k) : B x y k = P (fun i => P (fun j => R 2 j-x) i-y) k := by
    induction k with
    | zero => rw [P_zero,P_zero]; rfl
    | succ k ih =>
      rw [P_succ,← ih,← a]
      rfl
  change _ = P (P (fun i => P (fun j => R 2 j-x) i-y)) h
  induction h with
  | zero => rw [P_zero,P_zero,P_zero]; rfl
  | succ k ih =>
    rw [P_succ,← ih,← b]
    rfl

def Zaux (h t x : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 fun i r => r + (t-(t-tri (h-i))) * (tri i - x)

def Z (h t x : ℕ) := forceN t fun u => forceN x fun v => Zaux h u v (h+1)

theorem Z_eq (h t x : ℕ) : (Z h t x : ℚ) = Uo 2 h t - Zo 2 h t x := by
  have e (m) : Zaux h t x m = ∑ i ∈ range m, min t (R 2 (h-i)) * (R 2 i - x) := by
    induction m with
    | zero => rw [sum_range_zero]; rfl
    | succ i ih =>
      rw [sum_range_succ,← ih,← tri_eq,← tri_eq,
          show min t (tri (h-i)) = t-(t-tri (h-i)) by omega]
      rfl
  rw [Z,forceN_eq,forceN_eq,e,Uo_eq,Zo,← sum_range_reflect (f := fun i => min (t:ℚ) (R 2 i) * min (x:ℚ) (R 2 (h-i)))]
  push_cast [cast_tsub]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [show h-(h-i)=i by omega,sub_min, mul_sub]

theorem Z_le (h t x y : ℕ) : Z h t x ≤ H x y h + t*y := by
  have e := Hodd_ge 2 h (Nat.cast_nonneg t) x y
  rw [← Z_eq h t x, ← H_eq] at e
  exact_mod_cast sub_le_iff_le_add.mp e

def Conv (f : ℕ → ℕ) := ∀ i, 2 * f (i+1) ≤ f i + f (i+2)

theorem Conv.sum {α : Type*} {f : α → ℕ → ℕ} {s : Finset α}
    (h : ∀ x ∈ s, Conv (f x)) : Conv (fun i => ∑ x ∈ s, f x i) := by
  intro i
  rw [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun x hx => h x hx i

theorem Conv.sub {f} (h : Conv f) (b : ℕ) : Conv (fun i => f i - b) := by
  intro i
  have := h i
  dsimp only
  omega

theorem Conv.add {f g} (h : Conv f) (e : Conv g) : Conv (fun i => f i + g i) := by
  intro i
  have := h i
  have := e i
  dsimp only
  omega

theorem convexH (h b y : ℕ) : Conv (fun x => H (x+b) y h) := by
  simp only [H_eq]
  change Conv (fun x => P (P (fun i => P (fun j => R 2 j - (x+b)) i - y)) h)
  unfold P
  refine Conv.sum (fun k _ => Conv.sum (fun i _ => Conv.sub (Conv.sum (fun j _ => ?_)) y))
  intro x
  dsimp only
  omega

def support (f : ℕ → ℕ) (t p m M : ℕ) : Prop :=
  (m = 0 ∨ (m ≤ M ∧ cap (m-1) < p) ∨ f m ≤ f (m-1)+t) ∧
  (m = M ∨ f m + t ≤ f (m+1))

theorem cap_mono {i j : ℕ} (h : i ≤ j) (he : j ≤ 91) : cap i ≤ cap j := by
  have e : ∀ i ∈ List.range 91, cap i ≤ cap (i+1) := by decide +kernel
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (e j (List.mem_range.mpr (by omega)))

theorem support_le (f : ℕ → ℕ) (hf : Conv f) {t p m M : ℕ} (hM : 0 < p → M ≤ 91)
    (h : support f t p m M) {x : ℕ} (hx : x ≤ M) (hp : x=M ∨ p ≤ cap x) :
    f m + t*x ≤ f x + t*m := by
  have plus (i j : ℕ) (hij : i ≤ j) (hi : f i + t ≤ f (i+1)) :
      f i + t*j ≤ f j + t*i ∧ f j + t ≤ f (j+1) := by
    induction j,hij using Nat.le_induction with
    | base => exact ⟨le_rfl,hi⟩
    | succ j _ ih =>
      have : 2*f (j+1) ≤ f j + f (j+1+1) := hf j
      rw [Nat.mul_succ]
      omega
  have minus (i j : ℕ) (hij : i ≤ j) (hj : f (j+1) ≤ f j + t) :
      f (j+1) + t*i ≤ f i + t*(j+1) := by
    induction j,hij using Nat.le_induction with
    | base => rw [Nat.mul_succ]; omega
    | succ j _ ih =>
      have : 2*f (j+1) ≤ f j + f (j+1+1) := hf j
      specialize ih (by omega)
      rw [Nat.mul_succ]
      omega
  rcases lt_trichotomy x m with e|e|e
  · have le : f m ≤ f (m-1) + t := by
      rcases h.1 with he|⟨he,he'⟩|he
      · omega
      · have hh := hM (by omega)
        have := cap_mono (show x ≤ m-1 by omega) (by omega)
        omega
      · exact he
    have e' := minus x (m-1) (by omega) (by rwa [Nat.sub_add_cancel (by omega)])
    rwa [Nat.sub_add_cancel (by omega)] at e'
  · rw [e]
  · exact (plus m x e.le (h.2.resolve_left (by omega))).1

end Myers.Payment.Charge

/-! A three-variable convex certificate. With a,b,c,d and r,s fixed,
split off the dependence on x, y and x+y. A common slope t reduces
minimization over the rectangle to three pairs of adjacent comparisons. -/
namespace Myers.Payment.Charge

def term (h r b d s x : ℕ) :=
  2*r*x + H x d h + H x s h + H (x+b) 0 h

def joint (h t z : ℕ) := H z 0 h + t*z

theorem convex_term (h r b d s) : Conv (term h r b d s) :=
  Conv.add (Conv.add (Conv.add (f := fun i => 2*r*i)
    (by intro i; ring_nf; omega) (convexH h 0 d)) (convexH h 0 s)) (convexH h b 0)

theorem convex_joint (h t) : Conv (joint h t) :=
  Conv.add (convexH h 0 0) (g := fun i => t*i) (by intro i; ring_nf; omega)

def test (f : ℕ → ℕ) (t p m M : ℕ) :=
  (Nat.beq m 0 || (Nat.ble m M && Nat.blt (cap (m-1)) p) || Nat.ble (f m) (f (m-1)+t)) &&
  (Nat.beq m M || Nat.ble (f m+t) (f (m+1)))

theorem test_ok (f : ℕ → ℕ) (t p m M) (he : test f t p m M = true) :
    support f t p m M := by
  simp only [test,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,Nat.blt_eq] at he
  unfold support
  tauto

def rawF (h a b c d : ℕ) :=
  a*c+b*d + H (a+b) 0 h + H 0 (c+d) h + H a d h + H b c h

theorem rawF_eq (h a b c d) : rawF h a b c d = raw h a b c d := by
  simp only [rawF,raw,H_eq]

def fixedPart (h a b c d r s : ℕ) :=
  rawF h a b c d + a*c+b*d + H 0 (d+r) h + H 0 (r+s) h + H 0 (s+c) h + H b r h + H a s h

def both (h a b r s : ℕ) :=
  min (bound ⟨a,b,r,s⟩ (table h)) (bound ⟨b,a,s,r⟩ (table h))

def checkPoint (h D M a b c d r s X Y t : ℕ) :=
  let f := term h r b d s
  let g := term h s a c r
  let z := X+Y
  let F := fixedPart h a b c d r s + f X + g Y + (bif Nat.beq t 0 then 0 else H z 0 h)
  test f t c X M && test g t d Y M &&
    (Nat.beq t 0 || test (joint h t) 0 0 z (2*M)) &&
    (Nat.ble (4*D) F || Nat.ble (4*D-F) (both h a b r s))

theorem point_ok {h D M a b c d r s X Y t : ℕ} (hD : D = w 6 h) (hM : M ≤ 91)
    (he : checkPoint h D M a b c d r s X Y t = true)
    {x y : ℕ} (hx : x ≤ M) (hxc : x = M ∨ c ≤ cap x)
    (hy : y ≤ M) (hyd : y = M ∨ d ≤ cap y) :
    4*w 6 h ≤ fixedPart h a b c d r s + term h r b d s x + term h s a c r y +
      H (x+y) 0 h + both h a b r s := by
  simp only [checkPoint,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at he
  obtain ⟨⟨⟨hf,hg⟩,hz⟩,hl⟩ := he
  have le1 := support_le _ (convex_term _ _ _ _ _) (fun _ => hM) (test_ok _ _ _ _ _ hf) hx hxc
  have le2 := support_le _ (convex_term _ _ _ _ _) (fun _ => hM) (test_ok _ _ _ _ _ hg) hy hyd
  by_cases ht : Nat.beq t 0 = true
  · rw [ht] at hl
    rw [Nat.beq_eq.mp ht] at le1 le2
    simp only [Bool.cond_true,zero_mul] at hl le1 le2
    omega
  · have e := Bool.eq_false_iff.mpr ht
    rw [e] at hl
    simp only [Bool.cond_false] at hl
    have le3 := support_le _ (convex_joint h t) (by omega)
      (test_ok _ _ _ _ _ (hz.resolve_left ht)) (x := x+y) (by omega) (Or.inr (Nat.zero_le _))
    simp only [joint,mul_add,zero_mul] at le3
    omega

theorem estimate_ok {h a b c d r s x y : ℕ}
    (ha : a ≤ R 2 h) (hb : b ≤ R 2 h)
    (hc : c ≤ R 3 h) (hd : d ≤ R 3 h) (hr : r ≤ R 3 h) (hs : s ≤ R 3 h)
    (hx : x ≤ R 2 h) (hy : y ≤ R 2 h)
    (hbound : 4*w 6 h ≤ fixedPart h a b c d r s + term h r b d s x + term h s a c r y +
      H (x+y) 0 h + both h a b r s) :
    estimate h ⟨a,b,r,s⟩ x y c d ≤ both h a b r s := by
  have e : fixedPart h a b c d r s + term h r b d s x + term h s a c r y + H (x+y) 0 h =
      raw h a b c d + raw h b x d r + raw h x y r s + raw h y a s c := by
    simp only [fixedPart,term,rawF,raw,H_eq,add_comm x b]
    ring
  rw [e] at hbound
  simp only [estimate,charge,clipped,min_eq_left ha,min_eq_left hb,min_eq_left hc,min_eq_left hd,
    min_eq_left hr,min_eq_left hs,min_eq_left hx,min_eq_left hy,defect]
  omega

theorem swap_estimate (h a b c d r s x y : ℕ) :
    estimate h ⟨b,a,s,r⟩ y x d c = estimate h ⟨a,b,r,s⟩ x y c d := by
  have eq (a b c d : ℕ) : defect h b a d c = defect h a b c d := by
    unfold defect raw; ac_rfl
  have e (a b c d : ℕ) : clipped h b a d c = clipped h a b c d := eq _ _ _ _
  dsimp only [estimate]
  rw [eq a b c d, e y a s c, e x y r s, e b x d r]
  ac_rfl

end Myers.Payment.Charge
namespace Myers.Payment.Charge

/-! Packed witnesses are untrusted. The search indices come entirely from
the profile's verified cap and not from the number of supplied witnesses. -/
def checkQuad (h D M Q a b c d payload : ℕ) :=
  Nat.ble D (rawF h a b c d) ||
    (Nat.blt a M && Nat.blt b M && Nat.blt c Q && Nat.blt d Q &&
     Nat.ble (cap a) Q && Nat.ble (cap b) Q &&
     (List.range (cap a+1)).all (fun r =>
      (List.range (cap b+1)).all (fun s =>
        let w := Nat.shiftRight payload (24*(r*(cap b+1)+s))
        checkPoint h D M a b c d r s (w%128) ((w/128)%128) ((w/16384)%1024) ||
        Nat.ble D (rawF h a b c d + both h a b r s))))

def Safe (h a b : ℕ) : Prop :=
  ∀ c d, c ≤ R 3 h → d ≤ R 3 h → raw h a b c d < w 6 h →
    Limits h a b c d ∧ Limits h b a d c

theorem quad_ok {h a b c d payload : ℕ} (hm : R 2 h ≤ 91)
    (hq : checkQuad h (w 6 h) (R 2 h) (R 3 h) a b c d payload = true)
    (hf : raw h a b c d < w 6 h) : Limits h a b c d ∧ Limits h b a d c := by
  simp only [checkQuad,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,
    List.all_eq_true,List.mem_range,rawF_eq] at hq
  obtain ⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,hr⟩,hs⟩,e⟩ := hq.resolve_left hf.not_ge
  have aux (r s x y : ℕ) (er : r ≤ cap a) (es : s ≤ cap b) (ex : x ≤ R 2 h) (ey : y ≤ R 2 h)
      (hx : x = R 2 h ∨ c ≤ cap x) (hy : y = R 2 h ∨ d ≤ cap y) :
      estimate h ⟨a,b,r,s⟩ x y c d ≤ both h a b r s := by
    rcases e r (by omega) s (by omega) with he|he
    · exact estimate_ok ha.le hb.le hc.le hd.le (er.trans hr) (es.trans hs) ex ey
        (point_ok rfl hm he ex hx ey hy)
    · simp only [estimate, charge, defect]
      omega
  simp only [Limits,List.mem_range,Nat.lt_succ_iff]
  refine ⟨⟨ha,hb,hc,hd,?_⟩, ⟨hb,ha,hd,hc,?_⟩⟩
  · intro r er s es x ex hx y ey hy
    exact (aux _ _ _ _ er es ex ey hx hy).trans (min_le_left _ _)
  · intro s es r er y ey hy x ex hx
    rw [swap_estimate h a b c d r s x y]
    exact (aux _ _ _ _ er es ex ey hx hy).trans (min_le_right _ _)

theorem assemble {h : ℕ}
    (he : ∀ a ≤ R 2 h, ∀ b ≤ a, Safe h a b) : Certificate h := by
  intro a ha b hb c hc d hd hf
  simp only [List.mem_range,Nat.lt_succ_iff] at ha hb hc hd
  rcases le_total b a with e|e
  · exact (he a ha b e c d hc hd hf).1
  · have eq : raw h b a d c = raw h a b c d := by unfold raw; ac_rfl
    exact (he b hb a e d c hd hc (eq.trans_lt hf)).2

end Myers.Payment.Charge
namespace Myers.Payment.Charge

/-! First use a common dual parameter to discard whole pairs (a,b).
Two additional supporting lines for each coordinate then confine all
remaining failures of E₁ to an explicitly checked rectangle. -/

theorem lower {h a b c d t p q : ℕ} :
    H (a+b) 0 h + Z h t 0 + Z h p b + Z h q a + a*c + b*d ≤
    raw h a b c d + t*(c+d) + p*c + q*d := by
  have h1 := Z_le h t 0 (c+d)
  have h2 := Z_le h p b c
  have h3 := Z_le h q a d
  rw [← rawF_eq,rawF]
  omega

def easy (h D a b t : ℕ) := Nat.ble t b &&
  Nat.ble D (H (a+b) 0 h + Z h t 0 + Z h (a-t) b + Z h (b-t) a)

theorem easy_ok {h a b t : ℕ} (hab : b ≤ a) (he : easy h (w 6 h) a b t = true) :
    Safe h a b := by
  intro c d _ _ hf
  simp only [easy,Bool.and_eq_true,Nat.ble_eq] at he
  have e := lower (h := h) (a := a) (b := b) (c := c) (d := d) (t := t) (p := a-t) (q := b-t)
  rw [mul_add t, Nat.sub_mul, Nat.sub_mul] at e
  have := Nat.mul_le_mul_right c (he.1.trans hab)
  have := Nat.mul_le_mul_right d he.1
  omega

structure Band where
  lo : ℕ
  hi : ℕ
  p : ℕ
  q : ℕ

def bandCheck (h D Q k x base : ℕ) (w : Band) :=
  (Nat.beq w.lo 0 || (Nat.ble k w.p &&
    Nat.ble (D+w.p*(w.lo-1)) (base+Z h w.p x+k*(w.lo-1)))) &&
  (Nat.ble Q w.hi || (Nat.ble w.q k &&
    Nat.ble (D+w.q*(w.hi+1)) (base+Z h w.q x+k*(w.hi+1))))

theorem band_ok {h D Q k x base j : ℕ} {w : Band}
    (he : bandCheck h D Q k x base w = true)
    (hj : j ≤ Q) (hf : ∀ p, base + Z h p x + k*j < D + p*j) :
    w.lo ≤ j ∧ j ≤ w.hi := by
  simp only [bandCheck,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at he
  constructor
  · by_contra! e
    obtain ⟨ep,le⟩ := he.1.resolve_left (by omega)
    have c := Nat.mul_le_mul_right ((w.lo-1)-j) ep
    rw [Nat.mul_sub k (w.lo-1) j,Nat.mul_sub w.p (w.lo-1) j] at c
    have := Nat.mul_le_mul_left k (show j ≤ w.lo-1 by omega)
    have := Nat.mul_le_mul_left w.p (show j ≤ w.lo-1 by omega)
    have := hf w.p
    omega
  · by_contra! e
    obtain ⟨eq,le⟩ := he.2.resolve_left (by omega)
    have c := Nat.mul_le_mul_right (j-(w.hi+1)) eq
    rw [Nat.mul_sub,Nat.mul_sub] at c
    have := Nat.mul_le_mul_left k (show w.hi+1 ≤ j by omega)
    have := Nat.mul_le_mul_left w.q (show w.hi+1 ≤ j by omega)
    have := hf w.q
    omega

def boxCheck (h D Q a b t : ℕ) (u v : Band) :=
  let z := H (a+b) 0 h + Z h t 0
  Nat.ble t a && Nat.ble t b &&
    bandCheck h D Q (a-t) b (z+Z h (b-t) a) u &&
    bandCheck h D Q (b-t) a (z+Z h (a-t) b) v

theorem box_ok {h a b c d t : ℕ} {u v : Band}
    (he : boxCheck h (w 6 h) (R 3 h) a b t u v = true)
    (hc : c ≤ R 3 h) (hd : d ≤ R 3 h) (hf : raw h a b c d < w 6 h) :
    (u.lo ≤ c ∧ c ≤ u.hi) ∧ (v.lo ≤ d ∧ d ≤ v.hi) := by
  simp only [boxCheck,Bool.and_eq_true,Nat.ble_eq] at he
  obtain ⟨⟨⟨ha,hb⟩,hu⟩,hv⟩ := he
  have := Nat.mul_le_mul_right c ha
  have := Nat.mul_le_mul_right d hb
  constructor
  · refine band_ok hu hc fun p => ?_
    have e := lower (h := h) (a := a) (b := b) (c := c) (d := d) (t := t) (p := p) (q := b-t)
    rw [mul_add t,Nat.sub_mul] at e
    rw [Nat.sub_mul]
    omega
  · refine band_ok hv hd fun p => ?_
    have e := lower (h := h) (a := a) (b := b) (c := c) (d := d) (t := t) (p := a-t) (q := p)
    rw [mul_add t,Nat.sub_mul] at e
    rw [Nat.sub_mul]
    omega

end Myers.Payment.Charge
namespace Myers.Payment.Charge

structure Box where
  h : ℕ
  a : ℕ
  b : ℕ
  t : ℕ
  u : Band
  v : Band

def Box.width (b : Box) := b.v.hi+1-b.v.lo
def Box.size (b : Box) := (b.u.hi+1-b.u.lo)*b.width
def Box.c (b : Box) (i : ℕ) := b.u.lo + i / b.width
def Box.d (b : Box) (i : ℕ) := b.v.lo + i % b.width

def Rect (b : Box) (l k : ℕ) : Prop :=
  ∀ i, l ≤ i → i < k → raw b.h b.a b.b (b.c i) (b.d i) < w 6 b.h →
    Limits b.h b.a b.b (b.c i) (b.d i) ∧ Limits b.h b.b b.a (b.d i) (b.c i)

theorem Rect.join {b : Box} {l k j} (hl : Rect b l k) (hr : Rect b k j) :
    Rect b l j := by
  intro i hi hj
  rcases lt_or_ge i k with h|h
  · exact hl i hi h
  · exact hr i h hj

def checkRect (b : Box) (l k : ℕ) (data : List ℕ) : Bool :=
  (List.range (k-l)).all fun i =>
    checkQuad b.h (w 6 b.h) (R 2 b.h) (R 3 b.h) b.a b.b
      (b.c (l+i)) (b.d (l+i)) (data.getD i 0)

theorem rect_ok (b : Box) (l k : ℕ) (data : List ℕ) (hm : R 2 b.h ≤ 91)
    (he : checkRect b l k data = true) : Rect b l k := by
  intro i hi hj
  have h := List.all_eq_true.mp he (i-l) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hi] at h
  exact quad_ok hm h

theorem complete (b : Box)
    (he : boxCheck b.h (w 6 b.h) (R 3 b.h) b.a b.b b.t b.u b.v = true)
    (hr : Rect b 0 b.size) : Safe b.h b.a b.b := by
  intro c d hc hd hf
  obtain ⟨⟨ul,ur⟩,⟨vl,vr⟩⟩ := box_ok he hc hd hf
  have hw : d-b.v.lo < b.width := by unfold Box.width; omega
  let i := (d-b.v.lo) + b.width*(c-b.u.lo)
  have hi : i < b.size := by
    have hl := Nat.mul_le_mul_left b.width (show c-b.u.lo+1 ≤ b.u.hi+1-b.u.lo by omega)
    rw [Box.size,mul_comm]
    rw [Nat.mul_succ] at hl
    unfold i
    omega
  have ec : b.c i = c := by
    unfold Box.c i
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hw]
    omega
  have ed : b.d i = d := by
    unfold Box.d i
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hw]
    omega
  specialize hr i (Nat.zero_le _) hi
  rw [ec,ed] at hr
  exact hr hf

def Proofs (h : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | z::l => Safe h z.1 z.2 ∧ Proofs h l

theorem Proofs.members {h : ℕ} {l : List (ℕ × ℕ)} (he : Proofs h l)
    {a b : ℕ} (hm : (a,b) ∈ l) : Safe h a b := by
  induction l with
  | nil => simp at hm
  | cons z l ih =>
    rw [Proofs] at he
    rcases List.mem_cons.mp hm with e|e
    · rw [← e] at he
      exact he.1
    · exact ih he.2 e

def regular (h : ℕ) (holes : List (ℕ × ℕ)) (ts : List ℕ) :=
  (List.range (R 2 h + 1)).all fun a =>
    (List.range (a+1)).all fun b =>
      easy h (w 6 h) a b (Nat.shiftRight (ts.getD a 0) (7*b)%128) || decide ((a,b) ∈ holes)

theorem certify (h : ℕ) (holes : List (ℕ × ℕ)) (ts : List ℕ)
    (he : regular h holes ts = true) (hp : Proofs h holes) : Certificate h := by
  apply assemble
  intro a ha b hb
  simp only [regular,List.all_eq_true,List.mem_range,Nat.lt_succ_iff,
    Bool.or_eq_true,decide_eq_true_eq] at he
  exact (he a ha b hb).elim (easy_ok hb) (Proofs.members hp)

end Myers.Payment.Charge
