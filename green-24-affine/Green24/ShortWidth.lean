module

public import Green24.Short

@[expose] public section

namespace Green24

theorem Profile.short_finite (checks : Short.Checks) {h : Profile} {e : Int} {w : Cell} (he : e=1 ∨ e=2)
    (ord : h.sum.d ≤ h.sum.c) (dp : 0 < h.sum.d)
    (big : 15 ≤ h.sum.mass)
    (crit : Critical h.sum.mass h.total w.mass (h.direct e w))
    (short : h.sum.mass-w.mass ≤ 5) :
    3*h.sum.d ≤ 2*(h.sum.mass-w.mass)+w.d ∧ 0 < w.c := by
  let m := h.sum.mass
  let k := m-w.mass
  let l := h.total-h.direct e w
  let D := m*m - 3*h.total
  have kt : 2 ≤ k := gap_size crit
  have tl : h.total ≤ m*m/3 := h.total_bound
  have dl := h.direct_total e w
  have eq : m*m = 3*h.total+D := by unfold D; omega
  have near : D+3*l ≤ k*k := by
    have a : m*m ≤ 3*h.direct e w + k*k := crit.2.2
    unfold l; omega
  have lt : l < H k := by
    have a : h.total < h.direct e w + H k := crit.2.1
    unfold l; omega
  have width : k+w.c+w.d = m := by
    have : w.mass=w.c+w.d := rfl
    unfold k at *; omega
  have em : k = 2 → ¬ h.full := by
    intro e2 f
    have cw : w.mass+2=h.sum.mass := by unfold k m at e2; omega
    have a := crit.2.1
    have b := crit.2.2
    change h.sum.mass - w.mass = 2 at e2
    rw [e2,show H 2 = 1 by rfl] at a
    unfold Profile.direct at a
    dsimp only at a
    rw [if_pos ⟨f,cw⟩] at a
    have := h.total_bound
    have : 0 < h.total := by
      unfold Profile.total Z
      have x : 0 < h.a.mass := Nat.add_pos_left f.1 _
      have y : 0 < h.b.mass := Nat.add_pos_left f.2.2.1 _
      have := Nat.mul_pos x y
      omega
    omega
  have r : h.a.mass+h.b.mass+h.c.mass=m := by
    simp [m,Profile.sum,Cell.mass,Cell.c]; omega
  have aux (a b c : Cell) (sum : a.mass+b.mass+c.mass=m)
      (d : a.d+b.d+c.d=h.sum.d) (z : Z a.mass b.mass c.mass=h.total)
      (o : h.direct e w ≤ joint b a w + joint c b w + joint a c w)
      (empty : k=2 → ¬(0<b.c ∧ 0<c.c ∧ 0<a.c ∧ 0<b.d ∧ 0<c.d ∧ 0<a.d)) :
      3*h.sum.d ≤ 2*k+w.d ∧ 0 < w.c := by
    have inp : Short.Input a.mass b.mass c.mass b.c c.c a.c b.d c.d a.d w.c w.d k m h.sum.d D l := by
      refine ⟨sum,rfl,rfl,rfl,by omega,⟨dp,?_⟩,big,⟨kt,short⟩,width,?_,near,lt,?_,empty⟩
      · change h.sum.d+h.sum.d ≤ h.sum.c+h.sum.d
        omega
      · rw [z]; exact eq
      · have := joint_loss b a w
        have := joint_loss c b w
        have := joint_loss a c w
        unfold losses l
        unfold Z at z
        simp only [Nat.mul_comm b.mass a.mass,Nat.mul_comm c.mass b.mass,Nat.mul_comm a.mass c.mass] at *
        omega
    exact inp.result checks
  rcases he with rfl|rfl
  · apply aux h.a h.b h.c r rfl rfl (Nat.min_le_right _ _)
    unfold Profile.full at em
    grind
  · apply aux h.a h.c h.b (by omega) (by simp [Profile.sum,Nat.add_right_comm])
    · unfold Profile.total Z; grind
    · unfold Profile.direct Profile.cycle
      simp only [Int.reduceEq,if_false]
      omega
    · unfold Profile.full at em; grind

theorem width_finite (gap : RealGap) (checks : Short.Checks) {h : Profile} {e : Int} {w : Cell} (he : e=1 ∨ e=2)
    (ord : h.sum.d ≤ h.sum.c) (dp : 0 < h.sum.d) (big : 15 ≤ h.sum.mass)
    (crit : Critical h.sum.mass h.total w.mass (h.direct e w)) :
    3*h.sum.d ≤ 2*(h.sum.mass-w.mass)+w.d ∧ 0 < w.c := by
  by_cases s : h.sum.mass-w.mass ≤ 5
  · exact Profile.short_finite checks he ord dp big crit s
  have g := long_gap gap he ord crit (by omega)
  refine ⟨by omega,?_⟩
  by_cases z : 0 < w.c
  · exact z
  have a : w.c = 0 := by omega
  have b : w.mass = w.d := by simp [Cell.mass,a]
  have ma := (main_cap h e w).1
  rw [a,Nat.mul_zero] at ma
  have := (cycle_parts h e w).1
  have := rest_cap h e w
  have q := crit.2.2
  let k := h.sum.mass-w.mass
  have sq : h.sum.mass*h.sum.mass = k*k + (h.sum.mass+k)*w.d := by
    have : h.sum.mass = k+w.d := by unfold k; omega
    grind
  have pos := crit.1
  have t := Nat.mul_le_mul_right w.d (show 3*h.sum.d+1 ≤ h.sum.mass+k by unfold k; omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at t
  unfold k at *
  omega

end Green24

namespace Green24

def Profile.mainPaid (h : Profile) (e : Int) (w : Cell) :=
  min (h.mainCap e w) (h.cross e w + allowance h.sum.c w.c)

def ReducedWindow (h : Profile) (m : Nat) (e : Int) (w : Cell) :=
  w.d=0 ∧ w.c ≤ cutoff m h ∧ 2*w.c+h.sum.d ≤ 2*h.sum.c ∧
    (w.c=0 ∨ (3*(h.cycle e fun i j => min i.c j.mass)+w.c ≥ 2*m ∧
      m*m ≤ 3*h.mainCap e w+(m-w.c)*(m-w.c)))

theorem reduce_window (gap : RealGap) (checks : Short.Checks) {h : Profile} {w : Cell}
    {e : Int} {m : Nat} (hm : h.sum.mass=m) (he : e=1 ∨ e=2)
    (dp : 0 < h.sum.d) (ord : h.sum.d ≤ h.sum.c) (big : 15 ≤ m)
    (win : Window h m e w) :
    ReducedWindow h m e w.main ∧
    h.direct e w + H (m-w.mass) ≤ h.mainCap e w.main + H (m-w.c) ∧
    h.adjusted e w + H (m-w.mass) ≤ h.mainPaid e w.main + H (m-w.c) := by
  subst m
  have wdef : w.mass=w.c+w.d := rfl
  have bound := rest_cap h e w
  obtain ⟨direct,other⟩ := cycle_parts h e w
  have cross : h.cross e w.main = h.cross e w := by
    have z (a b : Cell) : crossCap a b w.main = crossCap a b w := by
      have zero (y v : Nat) : kernel 0 y v = 0 := by have := kernel_product 0 y v; omega
      simp only [crossCap,joint,Cell.main,zero]
      rfl
    unfold Profile.cross Profile.cycle
    simp only [z]
  have main : h.mainCap e w.main=h.mainCap e w := rfl
  have cm : w.main.c=w.c := rfl
  have ma : w.main.d=0 := rfl
  obtain ⟨cut,cond⟩ := win
  have adj : h.adjusted e w = min (h.direct e w) (h.otherCap e w + allowance h.sum.c w.c) := rfl
  unfold ReducedWindow Profile.mainPaid
  rw [main,cross,cm]
  rcases cond with empty|crit
  · rw [show w.d=0 by omega,Nat.mul_zero] at bound
    rw [show w.mass=w.c by omega]
    omega
  obtain ⟨g,pos⟩ := width_finite gap checks he ord dp big crit
  have k := gap_size crit
  have r := remove_minor (show h.sum.c + h.sum.d=h.sum.mass from rfl)
    (show w.c+w.d ≤ h.sum.mass by omega) (by rw [← wdef]; exact g)
  rw [← wdef] at r
  obtain ⟨le,loss⟩ := r
  have a := crit.2.2
  have lower : h.sum.mass*h.sum.mass ≤ 3*h.mainCap e w +
      (h.sum.mass-w.c)*(h.sum.mass-w.c) := by omega
  have slope : 3*(h.cycle e fun i j => min i.c j.mass) + w.c ≥ 2*h.sum.mass := by
    have sl := (main_cap h e w).1
    let m := h.sum.mass
    let t := h.cycle e fun i j => min i.c j.mass
    have eq : m*m + w.c*w.c = (m-w.c)*(m-w.c)+2*m*w.c := by
      have q : m = m-w.c + w.c := by unfold m; omega
      grind
    by_cases ok : 3*t+w.c ≥ 2*m
    · exact ok
    have lt := Nat.mul_lt_mul_of_pos_right (show 3*t+w.c < 2*m by omega) pos
    rw [Nat.add_mul,Nat.mul_assoc 3] at lt
    unfold m t at *
    omega
  refine ⟨⟨ma,by omega,le,.inr ⟨slope,lower⟩⟩,?_⟩
  unfold H
  omega

def ReducedCase (m : Nat) : Prop :=
  ∀ h : Profile, h.sum.mass=m → 0 < h.sum.d → h.sum.d ≤ 26 →
    h.sum.d ≤ h.sum.c → ¬ Large h.sum.c h.sum.d → 0 < h.total →
    ∀ u v : Cell, ReducedWindow h m 1 u → ReducedWindow h m 2 v →
    0 < u.c+v.c →
    min h.directLimit h.sameCap + h.mainCap 1 u + h.mainCap 2 v + (H (m-u.c)+H (m-v.c)) ≤ m*m ∨
    h.paidCap + h.mainPaid 1 u + h.mainPaid 2 v + (H (m-u.c)+H (m-v.c)) ≤ m*m

theorem finite_reduced (gap : RealGap) (checks : Short.Checks) {m : Nat} (big : 15 ≤ m)
    (h : ReducedCase m) : FiniteCase m := by
  intro p hm dp small ord reg pos _ _ u v wu wv w
  obtain ⟨a,b,c⟩ := reduce_window gap checks hm (.inl rfl) dp ord big wu
  obtain ⟨d,e,f⟩ := reduce_window gap checks hm (.inr rfl) dp ord big wv
  have nonempty (x : Cell) (i : Int) (hi : i=1 ∨ i=2) (hx : Window p m i x) :
      x.mass=0 ∨ 0 < x.c := by
    subst m
    exact hx.2.imp_right fun t => (width_finite gap checks hi ord dp big t).2
  have := nonempty u 1 (.inl rfl) wu
  have := nonempty v 2 (.inr rfl) wv
  have cm (x : Cell) : x.main.c=x.c := rfl
  have t := h p hm dp small ord reg pos u.main v.main a d (by rw [cm,cm]; omega)
  rw [cm,cm] at t
  unfold Together
  dsimp only
  omega

end Green24
