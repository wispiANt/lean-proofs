module
public import RadoSquare.Reach
public section
noncomputable section
namespace SquareSelection
open MeasureTheory Metric
variable {ι : Type} {c : ι → Pt} {r : ι → ℝ} {s : Finset ι}
  {F : Frame} {x y z m a b d e : ℝ}

@[expose] def loss (x : ℝ) := 2*x-x^2

theorem loss_mono (h : x ≤ y) (k : y ≤ 1) : loss x ≤ loss y := by
  unfold loss
  linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2-x-y by linarith)]

theorem loss_linear (h : 0 ≤ x) (k : x ≤ m) : (2-m)*x ≤ loss x := by
  unfold loss
  linarith only [mul_nonneg h (sub_nonneg.mpr k)]

theorem rest (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ux : x ≤ 1) (uy : y ≤ 1)
    (uz : z ≤ 1) (um : m ≤ 1) (h : m ≤ x+y+z) :
    loss m ≤ loss x + loss y + loss z := by
  have pos {v : ℝ} (l : 0 ≤ v) (k : v ≤ 1) : 0 ≤ loss v := by
    simpa [loss] using loss_mono l k
  rcases le_total m x with a|a
  · linarith [pos hy uy,pos hz uz,loss_mono a ux]
  rcases le_total m y with b|b
  · linarith [pos hx ux,pos hz uz,loss_mono b uy]
  rcases le_total m z with d|d
  · linarith [pos hx ux,pos hy uy,loss_mono d uz]
  have o : loss m = (2-m)*m := by unfold loss; ring
  linarith only [o,mul_le_mul_of_nonneg_left h (show 0 ≤ 2-m by linarith),
    loss_linear hx a,loss_linear hy b,loss_linear hz d]

theorem concentrated (hm : 0.525 ≤ m) (um : m ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ux : x ≤ 1) (uy : y ≤ 1) (uz : z ≤ 1)
    (h : 0.32 ≤ x+y+z) (k : 1.05 ≤ m+x+y+z) :
    1.4647 ≤ loss m + loss x + loss y + loss z := by
  rcases le_total 0.73 m with l|l
  · have p := rest hx hy hz ux uy uz (by norm_num) h
    have q := loss_mono l um
    unfold loss at *
    linarith only [p,q]
  have p := rest (m := 1.05-m) hx hy hz ux uy uz (by linarith) (by linarith)
  unfold loss at *
  linarith only [p,mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ m-0.32 by linarith)]

theorem corner_loss (H : Setup c r s) (no : ¬Progress c r s)
    (p : Reach c r s F 1 a) (q : Reach c r s F.turn 1 b)
    (u : Reach c r s F.turn.turn 1 d) (v : Reach c r s F.turn.turn.turn 1 e) :
    1.4647 ≤ loss a + loss b + loss d + loss e := by
  have sum := pay H no p q u v (w := 1.05) (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl
  have drop {G : Frame} {x y z : ℝ} (A : Reach c r s G 1 x) (B : Reach c r s G.turn 1 y)
      (C : Reach c r s G.turn.turn 1 z) : 0.32 ≤ x+y+z := by
    by_contra! h
    have h0 := A.lo
    have h1 := B.lo
    have h2 := C.lo
    obtain ⟨i,pi⟩ := A.pick (by linarith)
    obtain ⟨j,pj⟩ := B.pick (by linarith)
    obtain ⟨k,pk⟩ := C.pick (by linarith)
    exact no (triple H pi pj pk (g := x+y+z) (by linarith) (by linarith)
      (Or.inr ⟨rfl,h.le⟩) le_rfl (by linarith) (by linarith) (by linarith) le_rfl)
  have p' : Reach c r s F.turn.turn.turn.turn 1 a := by rw [cycle]; exact p
  have q' : Reach c r s F.turn.turn.turn.turn.turn 1 b := by rw [cycle]; exact q
  rcases le_total 0.525 a with h|ha
  · exact concentrated h p.hi q.lo u.lo v.lo q.hi u.hi v.hi (drop q u v) sum
  rcases le_total 0.525 b with h|hb
  · linarith only [concentrated h q.hi u.lo v.lo p.lo u.hi v.hi p.hi (drop u v p') (by linarith)]
  rcases le_total 0.525 d with h|hd
  · linarith only [concentrated h u.hi v.lo p.lo q.lo v.hi p.hi q.hi (drop v p' q') (by linarith)]
  rcases le_total 0.525 e with h|he
  · linarith only [concentrated h v.hi p.lo q.lo u.lo p.hi q.hi u.hi (drop p q u) (by linarith)]
  linarith only [sum,loss_linear p.lo ha,loss_linear q.lo hb,loss_linear u.lo hd,loss_linear v.lo he]

end SquareSelection
