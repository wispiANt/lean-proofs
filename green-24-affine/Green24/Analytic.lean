module

public import Green24.Gap

@[expose] public section

namespace Green24

/-- Four times the continuous kernel on integral arguments. -/
def G4 (a b w : Nat) :=
  if b+w ≤ a then 4*(b*w)
  else if a+w ≤ b then 4*(a*w)
  else 4*(a*b) - (a+b-w)*(a+b-w)

theorem rounding_kernel (a b w : Nat) :
    4*kernel a b w ≤ G4 a b w + if 0 < a then 1 else 0 := by
  unfold G4
  split
  · rename_i h
    rw [kernel_wide_left _ _ _ h]; omega
  split
  · rename_i h
    rw [kernel_wide_right _ _ _ h]; omega
  have k := kernel_loss a b w (by omega) (by omega)
  have rem (x : Nat) : x*x ≤ 4*(x*x/4)+1 := by
    let y := x/2
    rcases (show x=2*y ∨ x=2*y+1 by unfold y; omega) with e|e
    · rw [show x*x=4*(y*y) by grind]; omega
    · rw [show x*x=4*(y*y+y)+1 by grind]; omega
  have := rem (a+b-w)
  by_cases z : 0 < a
  · rw [if_pos z]; omega
  have : a = 0 := by omega
  rw [this] at k ⊢
  simp at k
  omega

def realSlot (i j w : Cell) := G4 i.c j.mass w.c + G4 i.d j.mass w.d

def RealGap : Prop :=
  ∀ (h : Profile) (w : Cell) (e : Int), (e=1 ∨ e=2) →
    let m := h.sum.mass
    let k := m-w.mass
    w.mass ≤ m → h.sum.d ≤ h.sum.c → 2*k ≤ 3*h.sum.d →
    27*(h.cycle e fun i j => realSlot i j w) + 40*(k*k) ≤ 36*(m*m)

theorem joint_rounding (i j w : Cell) :
    4*joint i j w ≤ realSlot i j w + (if 0<i.c then 1 else 0) + (if 0<i.d then 1 else 0) := by
  have := rounding_kernel i.c j.mass w.c
  have := rounding_kernel i.d j.mass w.d
  unfold realSlot joint
  rw [smaller_eq]
  omega

theorem full_slot (i j w : Cell) (a : 0 < i.c) (b : 0 < i.d) (c : 0 < j.mass) :
    joint i j w + i.mass + 2*j.mass ≤ i.mass*j.mass + w.mass + 2 := by
  have := joint_loss i j w
  have := loss_cap w.c a c
  have := loss_cap w.d b c
  have : i.mass=i.c+i.d := rfl
  have : w.mass=w.c+w.d := rfl
  omega

theorem full_cycle (h : Profile) (w : Cell) (e : Int) (he : e=1 ∨ e=2) (f : h.full) :
    h.direct e w + 3*h.sum.mass ≤ h.total + 3*w.mass+6 := by
  have sm : h.sum.mass = h.a.mass+h.b.mass+h.c.mass := by
    simp [Profile.sum,Cell.mass,Cell.c]; omega
  obtain ⟨a,b,c,d,g,k⟩ := f
  have ha : 0 < h.a.mass := Nat.add_pos_left a _
  have hb : 0 < h.b.mass := Nat.add_pos_left c _
  have hc : 0 < h.c.mass := Nat.add_pos_left g _
  have cap : h.direct e w ≤ h.cycle e (fun i j => joint i j w) := Nat.min_le_right _ _
  unfold Profile.total Z
  rcases he with rfl|rfl
  · have := full_slot h.b h.a w c d ha
    have := full_slot h.c h.b w g k hb
    have := full_slot h.a h.c w a b hc
    rw [Nat.mul_comm h.a.mass h.b.mass,Nat.mul_comm h.b.mass h.c.mass,Nat.mul_comm h.c.mass h.a.mass]
    simp [Profile.cycle] at cap
    omega
  · have := full_slot h.c h.a w g k ha
    have := full_slot h.a h.b w a b hb
    have := full_slot h.b h.c w c d hc
    simp [Profile.cycle] at cap
    omega

theorem round_cycle (h : Profile) (w : Cell) (e : Int) (he : e=1 ∨ e=2) :
    4*h.direct e w ≤ (h.cycle e fun i j => realSlot i j w) + (if h.full then 6 else 5) := by
  have cap : h.direct e w ≤ h.cycle e (fun i j => joint i j w) := Nat.min_le_right _ _
  have bound (a b c : Cell) (f : (0<a.c ∧ 0<a.d ∧ 0<b.c ∧ 0<b.d ∧ 0<c.c ∧ 0<c.d) → h.full) :
      (if 0<a.c then 1 else 0) + (if 0<a.d then 1 else 0) +
      (if 0<b.c then 1 else 0) + (if 0<b.d then 1 else 0) +
      (if 0<c.c then 1 else 0) + (if 0<c.d then 1 else 0) ≤ if h.full then 6 else 5 := by
    have ind (x : Nat) : (if 0<x then 1 else 0) ≤ 1 ∧ ((if 0<x then 1 else 0) = 1 → 0<x) := by split <;> omega
    have := ind a.c
    have := ind a.d
    have := ind b.c
    have := ind b.d
    have := ind c.c
    have := ind c.d
    by_cases q : h.full
    · rw [if_pos q]; omega
    rw [if_neg q]
    have : ¬ (0<a.c ∧ 0<a.d ∧ 0<b.c ∧ 0<b.d ∧ 0<c.c ∧ 0<c.d) := fun r => q (f r)
    omega
  have b := bound h.a h.b h.c (fun f => f)
  rcases he with rfl|rfl
  · have := joint_rounding h.b h.a w
    have := joint_rounding h.c h.b w
    have := joint_rounding h.a h.c w
    simp only [Profile.cycle,if_true] at cap ⊢
    omega
  · have := joint_rounding h.c h.a w
    have := joint_rounding h.a h.b w
    have := joint_rounding h.b h.c w
    simp [Profile.cycle] at cap ⊢
    omega

theorem long_gap (gap : RealGap) {h : Profile} {e : Int} {w : Cell}
    (he : e=1 ∨ e=2) (ord : h.sum.d ≤ h.sum.c)
    (crit : Critical h.sum.mass h.total w.mass (h.direct e w))
    (long : 6 ≤ h.sum.mass-w.mass) :
    3*h.sum.d < 2*(h.sum.mass-w.mass) := by
  by_cases bad : 2*(h.sum.mass-w.mass) ≤ 3*h.sum.d
  · have g := gap h w e he (by omega) ord bad
    have q := round_cycle h w e he
    have a := crit.2.2
    by_cases s : h.sum.mass-w.mass = 6
    · have z := crit.2.1
      rw [s,show H 6 = 12 by rfl] at z
      have nf : ¬ h.full := by
        intro f
        have := full_cycle h w e he f
        omega
      rw [if_neg nf] at q
      rw [s] at g a
      omega
    · have t : 7 ≤ h.sum.mass-w.mass := by omega
      have := Nat.mul_le_mul t t
      split at q <;> omega
  · omega

/-- Two elementary projections of the kernel, proved from the
peeling formula. -/
theorem kernel_slope (a b w : Nat) : kernel a b w ≤ min a b * w := by
  have small (a b : Nat) (h : a ≤ b) : kernel a b w ≤ a*w := by
    by_cases g : a+w ≤ b
    · rw [kernel_wide_right _ _ _ g]; exact Nat.le_refl _
    by_cases z : b ≤ w
    · exact Nat.le_trans (kernel_product _ _ _) (Nat.mul_le_mul_left _ z)
    have sq := kernel_loss a b w (by omega) (by omega)
    let t := b-w
    have f : 4*(a*t) ≤ (a+b-w)*(a+b-w) := by
      rw [show a+b-w = a+t by unfold t; omega]
      obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show t ≤ a by unfold t; omega)
      rw [e]
      have : (t+j+t)*(t+j+t) = 4*((t+j)*t) + j*j := by grind
      omega
    unfold t at f
    rw [Nat.mul_sub] at f
    omega
  rcases Nat.le_total a b with h|h
  · rw [Nat.min_eq_left h]; exact small a b h
  · rw [Nat.min_eq_right h]
    have eq : kernel a b w = kernel b a w := by
      have e : depth a b w = depth b a w := by unfold depth smaller; omega
      unfold kernel
      rw [e]; dsimp; rw [Nat.mul_comm (a-_)]
    rw [eq]; exact small b a h

def primary (i j w : Cell) :=
  smaller (kernel i.c j.mass w.c)
    (kernel i.x j.c w.x + kernel i.y j.c w.y +
     kernel i.x j.d w.y + kernel i.y j.d w.x)

def Profile.mainCap (h : Profile) (e : Int) (w : Cell) :=
  h.cycle e fun i j => primary i j w
def Profile.restCap (h : Profile) (e : Int) (w : Cell) :=
  h.cycle e fun i j => minorCap i j w
def Profile.cross (h : Profile) (e : Int) (w : Cell) :=
  h.cycle e fun i j => crossCap i j w

theorem cycle_parts (h : Profile) (e : Int) (w : Cell) :
    h.direct e w ≤ h.mainCap e w + h.restCap e w ∧
    h.otherCap e w = h.cross e w + h.restCap e w := by
  have cap : h.direct e w ≤ h.cycle e (fun i j => joint i j w) := Nat.min_le_right _ _
  unfold Profile.mainCap Profile.restCap Profile.otherCap Profile.cross
  unfold Profile.cycle at *
  have eq (i j : Cell) : joint i j w = primary i j w + minorCap i j w := rfl
  simp only [eq] at cap
  by_cases h1 : e=1 <;> simp [h1] at cap ⊢ <;> omega

theorem rest_cap (h : Profile) (e : Int) (w : Cell) :
    h.restCap e w ≤ h.sum.d*w.d := by
  have cap (i j : Cell) : minorCap i j w ≤ i.d*w.d :=
    Nat.le_trans (kernel_slope _ _ _) (Nat.mul_le_mul_right _ (Nat.min_le_left _ _))
  simp only [Profile.restCap,Profile.cycle,Profile.sum,Nat.add_mul]
  split
  · have := cap h.b h.a
    have := cap h.c h.b
    have := cap h.a h.c
    omega
  · have := cap h.c h.a
    have := cap h.a h.b
    have := cap h.b h.c
    omega

theorem main_cap (h : Profile) (e : Int) (w : Cell) :
    h.mainCap e w ≤ (h.cycle e fun i j => min i.c j.mass)*w.c ∧
    4*h.mainCap e w ≤ (h.cycle e fun i j => G4 i.c j.mass w.c)+3 := by
  have cap (i j : Cell) : primary i j w ≤ min i.c j.mass * w.c ∧
      4*primary i j w ≤ G4 i.c j.mass w.c + 1 := by
    have := kernel_slope i.c j.mass w.c
    have a := rounding_kernel i.c j.mass w.c
    unfold primary
    rw [smaller_eq]
    split at a <;> omega
  simp only [Profile.mainCap,Profile.cycle]
  split
  · have := cap h.b h.a
    have := cap h.c h.b
    have := cap h.a h.c
    rw [Nat.add_mul,Nat.add_mul]; omega
  · have := cap h.c h.a
    have := cap h.a h.b
    have := cap h.b h.c
    rw [Nat.add_mul,Nat.add_mul]; omega

theorem width_gap (gap : RealGap) {h : Profile} {e : Int} {w : Cell} (he : e=1 ∨ e=2)
    (ord : h.sum.d ≤ h.sum.c) (dp : 0 < h.sum.d) (reg : Large h.sum.c h.sum.d)
    (crit : Critical h.sum.mass h.total w.mass (h.direct e w)) :
    3*h.sum.d ≤ 2*(h.sum.mass-w.mass)+w.d ∧ 0 < w.c := by
  by_cases s : h.sum.mass-w.mass ≤ 5
  · exact Profile.short he ord dp reg crit s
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

/-- The one-column allocation in (8). No minority target or second
outside set remains. The hypotheses are precisely the numerical
conditions on the majority column in (6). -/
def CoreEstimates : Prop :=
  ∀ (h : Profile) (e : Int) (w : Cell), (e=1 ∨ e=2) →
    let m := h.sum.mass
    let c := h.sum.c
    let d := h.sum.d
    let u := w.c
    0 < d → d ≤ c → Large c d → 0 < u → 2*u+d ≤ 2*c →
    3*(h.cycle e fun i j => min i.c j.mass) + u ≥ 2*m →
    3*(h.cycle e fun i j => G4 i.c j.mass u)+9+4*((m-u)*(m-u)) ≥ 4*(m*m) →
    ∀ both, Charge m c d h.dot (h.shift e) (h.shift (3-e)) u (h.mainCap e w)
      (over c u (h.mainCap e w - h.cross e w)) both

theorem remove_minor {m c d u v : Nat} (sm : c+d=m) (le : u+v ≤ m)
    (gap : 3*d ≤ 2*(m-(u+v))+v) :
    2*u+d ≤ 2*c ∧ 3*(d*v)+(m-(u+v))*(m-(u+v)) ≤ (m-u)*(m-u) := by
  constructor
  · omega
  have h := Nat.mul_le_mul_right v gap
  rw [Nat.mul_assoc] at h
  have eq : (m-u)*(m-u) = (m-(u+v))*(m-(u+v)) + (2*(m-(u+v))+v)*v := by
    rw [show m-u = m-(u+v)+v by omega]
    grind
  omega

theorem core_to_large (gap : RealGap) (core : CoreEstimates) : LargeEstimates := by
  intro h e w he dp ord reg crit both
  obtain ⟨g,pos⟩ := width_gap gap he ord dp reg crit
  have k := gap_size crit
  have wdef : w.mass = w.c + w.d := rfl
  have l : w.mass ≤ h.sum.mass := by omega
  have r := remove_minor (show h.sum.c + h.sum.d=h.sum.mass from rfl)
    (show w.c+w.d ≤ h.sum.mass by omega) (by rw [← wdef]; exact g)
  rw [← wdef] at r
  obtain ⟨le,loss⟩ := r
  have bound := rest_cap h e w
  obtain ⟨direct,other⟩ := cycle_parts h e w
  have a := crit.2.2
  have lower : h.sum.mass*h.sum.mass ≤ 3*h.mainCap e w +
      (h.sum.mass-w.c)*(h.sum.mass-w.c) := by omega
  obtain ⟨sl,up⟩ := main_cap h e w
  have slope : 3*(h.cycle e fun i j => min i.c j.mass) + w.c ≥ 2*h.sum.mass := by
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
  have paid := core h e w he dp ord reg pos le slope (by omega) both
  unfold Allocation
  dsimp only
  rw [other]
  unfold Charge at *
  unfold over at paid ⊢
  cases both <;> simp only [Bool.false_eq_true,if_false,if_true] at paid ⊢ <;> omega

end Green24
