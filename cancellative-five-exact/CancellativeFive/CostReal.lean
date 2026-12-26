module

public import CancellativeFive.Cost
public import CancellativeFive.LightTriple

@[expose] public section

/-! Real reading of `Light.endpoint` and `Light.cost`.

For a list of boxes `xs`, `F xs w` is the light-vertex upper estimate
minus `7w`, with each light vertex replaced by its box data:
left-end `b`, larger endpoint `c`, left distance `1-a` and right square
`(1-d)²`. Upward integer square roots dominate the real roots, so a passing
endpoint test gives `F < 0` at that endpoint, and convexity in `w` covers
the whole interval. -/
namespace CancellativeFive.Light

open Set

noncomputable section

/-- `z ↦ z^(3/2)` written with `Real.sqrt`. -/
def φ₃ (z : ℝ) : ℝ := z * Real.sqrt z
/-- `z ↦ z^(5/2)` written with `Real.sqrt`. -/
def φ₅ (z : ℝ) : ℝ := z^2 * Real.sqrt z

def sR (x : Box) : ℝ := (1 - ry x.2)^2
def pR (x : Box) : ℝ := (1 - ry x.2)^3
def bA (x : Box) : ℝ := (x.1.b:ℝ)/D
def cM (x : Box) : ℝ := max (x.1.c:ℝ) (x.2.c:ℝ)/D
def dl (x : Box) : ℝ := 1 - ry x.1

/-- Box term without the `-3w·b` part, which `endpoint` keeps on the right. -/
def tE (x : Box) (w : ℝ) : ℝ :=
  84*cM x*(w - sR x) + bA x*(15/100 + 28*dl x + 6*dl x^2
    + 784/100*φ₃ (w - sR x) + 17/10*(w - sR x)^2)

def SB (xs : List Box) : ℝ := (xs.map sR).sum
def PB (xs : List Box) : ℝ := (xs.map pR).sum

/-- The box upper estimate minus `7w`. -/
def F (xs : List Box) (w : ℝ) : ℝ :=
  46/100 + (φ₃ (w - SB xs) - PB xs)/2 + 3/10*φ₅ w
    + (xs.map fun x => tE x w - 3*w*bA x).sum - 7*w

theorem Q_pos : (0:ℝ) < (Q:ℝ) := by unfold Q; have := D_pos; push_cast; positivity

theorem Q_eq : (Q:ℝ) = 5400*(D:ℝ)^3 := by unfold Q; push_cast; ring

/-- Light boxes lie left of `1`. -/
def Lite (x : Box) : Prop := x.1.y ≤ x.2.y ∧ x.2.y ≤ D

theorem cast_s {x : Box} (h : x.2.y ≤ D) : ((s x : ℕ):ℝ) = (Q:ℝ) * sR x := by
  have hD := D_pos
  unfold s sR ry; rw [Q_eq]; push_cast [Nat.cast_sub h]; field_simp

theorem cast_p {x : Box} (h : x.2.y ≤ D) : ((p x : ℕ):ℝ) = (Q:ℝ) * pR x := by
  have hD := D_pos
  unfold p pR ry; rw [Q_eq]; push_cast [Nat.cast_sub h]; field_simp

theorem cast_scaled (a : ℕ) : ((scaled a : ℕ):ℝ) = (Q:ℝ) * ((a:ℝ)/D) := by
  have hD := D_pos
  unfold scaled; rw [Q_eq]; push_cast; field_simp

/-- The upward root dominates the real root, in `Q` units. -/
theorem up_ge (a : ℕ) : (Q:ℝ) * Real.sqrt ((a:ℝ)/Q) ≤ (up a : ℝ) := by
  have hQ := Q_pos
  have e : (Q:ℝ) * Real.sqrt ((a:ℝ)/Q) = Real.sqrt (((a*Q : ℕ)):ℝ) := by
    have : ((a*Q:ℕ):ℝ) = (Q:ℝ)^2 * ((a:ℝ)/Q) := by push_cast; field_simp
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hQ.le]
  rw [e]
  unfold up
  have h := Nat.lt_succ_sqrt (a*Q)
  have h' : ((a*Q : ℕ):ℝ) ≤ (((Nat.sqrt (a*Q) + 1 : ℕ)):ℝ)^2 := by
    rw [pow_two]; exact_mod_cast h.le
  calc Real.sqrt ((a*Q : ℕ):ℝ) ≤ Real.sqrt ((((Nat.sqrt (a*Q) + 1 : ℕ)):ℝ)^2) :=
        Real.sqrt_le_sqrt h'
    _ = _ := Real.sqrt_sq (Nat.cast_nonneg _)

theorem sR_le_S {xs : List Box} {x : Box} (hx : x ∈ xs) : sR x ≤ SB xs := by
  unfold SB
  exact List.single_le_sum (fun y hy => by obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy; unfold sR; positivity) _
    (List.mem_map_of_mem hx)

theorem s_le_S {xs : List Box} {x : Box} (hx : x ∈ xs) : s x ≤ (xs.map s).sum :=
  List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hx)

theorem bA_nonneg (x : Box) : 0 ≤ bA x := div_nonneg (Nat.cast_nonneg _) D_pos.le
theorem cM_nonneg (x : Box) : 0 ≤ cM x :=
  div_nonneg (le_max_of_le_left (Nat.cast_nonneg _)) D_pos.le

/-- One `extra` term dominates its real box term. -/
theorem extra_ge {W : ℕ} {x : Box} (hx : Lite x) (hW : s x ≤ W) :
    100*(Q:ℝ)^3 * tE x ((W:ℝ)/Q) ≤ ((extra W x : ℕ):ℝ) := by
  have hQ := Q_pos
  have hD := D_pos
  set w := (W:ℝ)/Q with hw
  have eW : (W:ℝ) = Q*w := by rw [hw]; field_simp
  have ev : ((W - s x : ℕ):ℝ) = Q*(w - sR x) := by
    rw [Nat.cast_sub hW, cast_s hx.2, eW]; ring
  have v0 : 0 ≤ w - sR x := by
    have : (0:ℝ) ≤ ((W - s x : ℕ):ℝ) := Nat.cast_nonneg _
    rw [ev] at this; exact nonneg_of_mul_nonneg_right (by linarith) hQ
  have hup := up_ge (W - s x)
  have esq : Real.sqrt (((W - s x : ℕ):ℝ)/Q) = Real.sqrt (w - sR x) := by
    rw [ev]; field_simp
  rw [esq] at hup
  have h1 : x.1.y ≤ D := hx.1.trans hx.2
  have ed : ((scaled (D - x.1.y) : ℕ):ℝ) = Q * dl x := by
    rw [cast_scaled, Nat.cast_sub h1]; unfold dl ry; field_simp
  have ec : ((scaled (max x.1.c x.2.c) : ℕ):ℝ) = Q * cM x := by
    rw [cast_scaled]; unfold cM; push_cast; rfl
  have eb : ((scaled x.1.b : ℕ):ℝ) = Q * bA x := by rw [cast_scaled]; rfl
  unfold extra
  dsimp only
  push_cast [ev, ed, ec, eb]
  have key := mul_nonneg (mul_nonneg (mul_nonneg (bA_nonneg x) v0) (sq_nonneg (Q:ℝ)))
    (sub_nonneg.mpr hup)
  unfold tE φ₃
  nlinarith [key]

theorem sum_sub_mul {xs : List Box} (f g : Box → ℝ) (c : ℝ) :
    (xs.map fun x => f x - c*g x).sum = (xs.map f).sum - c*(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem up_sqrt {a : ℕ} {z : ℝ} (h : (a:ℝ) = Q*z) : (Q:ℝ) * Real.sqrt z ≤ (up a : ℝ) := by
  have := up_ge a
  rwa [h, mul_div_cancel_left₀ _ Q_pos.ne'] at this

/-- **Endpoint domination.** A passing integer endpoint test gives `F < 0` there. -/
theorem endpoint_real {xs : List Box} {S P W : ℕ} (hx : ∀ x ∈ xs, Lite x)
    (hS : S = (xs.map s).sum) (hP : P = (xs.map p).sum) (hW : S ≤ W)
    (h : endpoint xs S P W = true) : F xs ((W:ℝ)/Q) < 0 := by
  have hQ := Q_pos
  unfold endpoint at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hlt := h.2
  set w := (W:ℝ)/Q with hw
  have eW : (W:ℝ) = Q*w := by rw [hw]; field_simp
  have hE : 100*(Q:ℝ)^3 * (xs.map fun x => tE x w).sum ≤
      (((xs.map (extra W)).sum : ℕ):ℝ) := by
    rw [Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    exact List.sum_le_sum fun x hx' => extra_ge (hx x hx') (le_trans (hS ▸ s_le_S hx') hW)
  have hB : (((xs.map fun x => scaled x.1.b).sum : ℕ):ℝ) = Q*(xs.map bA).sum := by
    rw [Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    congr 1; apply List.map_congr_left; intro x _; simp [cast_scaled, bA]
  have hSr : (S:ℝ) = Q * SB xs := by
    rw [hS, Nat.cast_list_sum, List.map_map, SB, ← List.sum_map_mul_left]
    congr 1; apply List.map_congr_left; intro x hx'; exact cast_s (hx x hx').2
  have hPr : (P:ℝ) = Q * PB xs := by
    rw [hP, Nat.cast_list_sum, List.map_map, PB, ← List.sum_map_mul_left]
    congr 1; apply List.map_congr_left; intro x hx'; exact cast_p (hx x hx').2
  have er : ((W - S : ℕ):ℝ) = Q*(w - SB xs) := by rw [Nat.cast_sub hW, hSr, eW]; ring
  have r0 : 0 ≤ w - SB xs := by
    have : (0:ℝ) ≤ ((W - S : ℕ):ℝ) := Nat.cast_nonneg _
    rw [er] at this; exact nonneg_of_mul_nonneg_right (by linarith) hQ
  have w0 : 0 ≤ w := div_nonneg (Nat.cast_nonneg _) hQ.le
  have ur := up_sqrt er
  have uw := up_sqrt eW
  generalize (xs.map (extra W)).sum = Es at hlt hE
  generalize (xs.map fun x => scaled x.1.b).sum = Bs at hlt hB
  have hlt' := (Nat.cast_lt (α := ℝ)).mpr hlt
  push_cast at hlt'
  rw [er, hPr, hB, eW] at hlt'
  have k1 := mul_le_mul_of_nonneg_left ur (by positivity : (0:ℝ) ≤ 50*(Q*(w - SB xs))*Q)
  have k2 := mul_le_mul_of_nonneg_left uw (by positivity : (0:ℝ) ≤ 30*(Q*w)^2)
  have key : 100*(Q:ℝ)^3 * F xs w < 0 := by
    unfold F φ₃ φ₅
    rw [sum_sub_mul]
    nlinarith
  exact neg_of_mul_neg_right key (by positivity)

theorem φ₃_conv {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    φ₃ ((1-t)*a+t*b) ≤ (1-t)*φ₃ a + t*φ₃ b :=
  Replay.chordOfTangent φ₃ (fun z => 3*Real.sqrt z/2)
    (fun x z hx hz => Replay.tangentThree x z hx hz) ha hb t0 t1

theorem φ₅_conv {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    φ₅ ((1-t)*a+t*b) ≤ (1-t)*φ₅ a + t*φ₅ b :=
  Replay.chordOfTangent φ₅ (fun z => 5*Real.sqrt z^3/2)
    (fun x z hx hz => Replay.tangentFive x z hx hz) ha hb t0 t1

theorem sq_conv (a b t : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    ((1-t)*a+t*b)^2 ≤ (1-t)*a^2 + t*b^2 := by
  nlinarith [mul_nonneg (mul_nonneg t0 (sub_nonneg.mpr t1)) (sq_nonneg (a-b))]

theorem SB_nonneg (xs : List Box) : 0 ≤ SB xs :=
  List.sum_nonneg fun y hy => by obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy; unfold sR; positivity

/-- Convexity of `F` in `w` above the light square sum. -/
theorem F_conv {xs : List Box} {lo hi t : ℝ} (hl : SB xs ≤ lo) (hh : SB xs ≤ hi)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    F xs ((1-t)*lo+t*hi) ≤ (1-t)*F xs lo + t*F xs hi := by
  have s0 := SB_nonneg xs
  have c1 := φ₃_conv (sub_nonneg.mpr hl) (sub_nonneg.mpr hh) t0 t1
  have c2 := φ₅_conv (s0.trans hl) (s0.trans hh) t0 t1
  have term : ∀ x ∈ xs, tE x ((1-t)*lo+t*hi) - 3*((1-t)*lo+t*hi)*bA x ≤
      (1-t)*(tE x lo - 3*lo*bA x) + t*(tE x hi - 3*hi*bA x) := by
    intro x hx
    have sl := (sR_le_S hx).trans hl
    have sh := (sR_le_S hx).trans hh
    have d1 := φ₃_conv (sub_nonneg.mpr sl) (sub_nonneg.mpr sh) t0 t1
    have d2 := sq_conv (lo - sR x) (hi - sR x) t t0 t1
    have e : (1-t)*lo+t*hi - sR x = (1-t)*(lo - sR x)+t*(hi - sR x) := by ring
    unfold tE
    rw [e]
    have b0 := bA_nonneg x
    nlinarith [mul_le_mul_of_nonneg_left d1 b0, mul_le_mul_of_nonneg_left d2 b0]
  have hs := List.sum_le_sum term
  have e1 : (xs.map fun x => (1-t)*(tE x lo - 3*lo*bA x) + t*(tE x hi - 3*hi*bA x)).sum =
      (1-t)*(xs.map fun x => tE x lo - 3*lo*bA x).sum +
        t*(xs.map fun x => tE x hi - 3*hi*bA x).sum := by
    rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left]
  rw [e1] at hs
  have e2 : (1-t)*lo+t*hi - SB xs = (1-t)*(lo - SB xs)+t*(hi - SB xs) := by ring
  unfold F
  rw [e2]
  nlinarith

theorem F_neg {xs : List Box} {lo hi w : ℝ} (hl : SB xs ≤ lo) (hlo : F xs lo < 0)
    (hhi : F xs hi < 0) (h1 : lo ≤ w) (h2 : w ≤ hi) : F xs w < 0 := by
  rcases eq_or_lt_of_le (h1.trans h2) with e | lt
  · have : w = lo := le_antisymm (e ▸ h2) h1
    rwa [this]
  have hd : 0 < hi - lo := sub_pos.mpr lt
  set t := (w - lo)/(hi - lo)
  have t0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr h1) hd.le
  have t1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have ew : w = (1-t)*lo + t*hi := by simp only [t]; field_simp; ring
  have c := F_conv hl (hl.trans lt.le) t0 t1
  rw [← ew] at c
  rcases eq_or_lt_of_le t0 with h | h
  · rw [← h] at c; linarith
  · nlinarith

theorem PB_nonneg {xs : List Box} (hx : ∀ x ∈ xs, Lite x) : 0 ≤ PB xs :=
  List.sum_nonneg fun y hy => by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    have : ry z.2 ≤ 1 := by
      unfold ry; rw [div_le_one D_pos]; exact_mod_cast (hx z hz).2
    unfold pR; exact pow_nonneg (by linarith) 3

theorem dvd54_s (x : Box) : 54 ∣ s x := Dvd.intro ((D-x.2.y)^2*(100*D)) (by unfold s; ring)
theorem dvd54_p (x : Box) : 54 ∣ p x := Dvd.intro ((D-x.2.y)^3*100) (by unfold p; ring)

/-- **Interval coverage of `cost`.** Every real `w` allowed by the light budget
for the box data lies in the certified interval, so `F xs w < 0`. -/
theorem cost_real {xs : List Box} (hx : ∀ x ∈ xs, Lite x) (h : cost xs = true) {w : ℝ}
    (h1 : 78/100 ≤ w) (h2 : SB xs ≤ w) (h3 : w ≤ 5/2)
    (h4 : 54*w ≤ 135 - 10*PB xs - 16*SB xs) : F xs w < 0 := by
  have hQ := Q_pos
  have hD := D_pos
  set S := (xs.map s).sum with hS
  set P := (xs.map p).sum with hP
  have hSr : (S:ℝ) = Q * SB xs := by
    rw [hS, Nat.cast_list_sum, List.map_map, SB, ← List.sum_map_mul_left]
    congr 1; apply List.map_congr_left; intro x hx'; exact cast_s (hx x hx').2
  have hPr : (P:ℝ) = Q * PB xs := by
    rw [hP, Nat.cast_list_sum, List.map_map, PB, ← List.sum_map_mul_left]
    congr 1; apply List.map_congr_left; intro x hx'; exact cast_p (hx x hx').2
  have p0 := PB_nonneg hx
  -- exact lower end
  have e78 : 78*Q/100 = 78*54*D^3 := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num); unfold Q; ring
  set lo := max (78*Q/100) S with hlo
  have lo_r : (lo:ℝ)/Q ≤ w := by
    rw [div_le_iff₀ hQ, hlo, Nat.cast_max, e78, hSr]
    apply max_le
    · push_cast; rw [Q_eq]; nlinarith [pow_pos hD 3]
    · nlinarith
  -- exact upper end
  have e52 : 5*Q/2 = 5*2700*D^3 := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num); unfold Q; ring
  have hle : 10*P + 16*S ≤ 135*Q := by
    have : (10*P + 16*S : ℝ) ≤ 135*Q := by rw [hPr, hSr]; nlinarith
    exact_mod_cast this
  have d54 : 54 ∣ 135*Q - 10*P - 16*S := by
    have a : 54 ∣ 135*Q := Dvd.intro (135*100*D^3) (by unfold Q; ring)
    have b : 54 ∣ 10*P := Dvd.dvd.mul_left (List.dvd_sum fun y hy => by
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy; exact dvd54_p z) _
    have c : 54 ∣ 16*S := Dvd.dvd.mul_left (List.dvd_sum fun y hy => by
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy; exact dvd54_s z) _
    exact Nat.dvd_sub (Nat.dvd_sub a b) c
  set hi := min (5*Q/2) ((135*Q - 10*P - 16*S)/54) with hhi
  have hi_r : w ≤ (hi:ℝ)/Q := by
    rw [le_div_iff₀ hQ, hhi, Nat.cast_min, e52]
    apply le_min
    · push_cast; rw [Q_eq]; nlinarith [pow_pos hD 3]
    · obtain ⟨k,hk⟩ := d54
      rw [hk, Nat.mul_div_cancel_left _ (by norm_num)]
      have hk' : ((135*Q - 10*P - 16*S : ℕ):ℝ) = 54*k := by exact_mod_cast hk
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hk'
      push_cast at hk'
      rw [hPr, hSr] at hk'
      nlinarith
  have lohi : lo ≤ hi := by
    have : (lo:ℝ) ≤ hi := by
      have := lo_r.trans hi_r
      rwa [div_le_div_iff_of_pos_right hQ] at this
    exact_mod_cast this
  unfold cost at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨el, eh⟩
  · omega
  have Fl := endpoint_real hx rfl rfl (le_max_right _ _) el
  have Fh := endpoint_real hx rfl rfl ((le_max_right _ _).trans lohi) eh
  have Sl : SB xs ≤ (lo:ℝ)/Q := by
    rw [le_div_iff₀ hQ, hlo, Nat.cast_max, hSr]; nlinarith [le_max_right ((78*Q/100 : ℕ):ℝ) (Q*SB xs)]
  exact F_neg Sl Fl Fh lo_r hi_r

end

end CancellativeFive.Light
