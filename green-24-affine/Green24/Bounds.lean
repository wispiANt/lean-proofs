module

public import Green24.Refine

@[expose] public section

namespace Green24

def Profile.rectangles (h : Profile) :=
  h.a.c*h.a.c+h.b.c*h.b.c+h.c.c*h.c.c + (h.a.d*h.a.d+h.b.d*h.b.d+h.c.d*h.c.d)
  + h.dot + h.sum.d*h.sum.d/2

theorem Data.rectangles {B U V : List Int} {P : List Copy}
    (D : Data B U V P) (p : Int) : cnt P 0 ≤ (profile p B).rectangles := by
  have a := cross_rows D p true true
  have b := cross_rows D p false false
  have c := cross_rows D p true false
  have d := cross_digits D p
  simp only [col_true,col_false] at a b c d
  unfold Profile.rectangles
  rw [profile_dot,profile_sum,blocks P p 0]
  have commute (i : Int) (f : Int → Bool) : row id i (B.filter f) = (row id i B).filter f := by
    simp only [row,List.filter_filter]
    exact List.filter_congr fun _ _ => Bool.and_comm _ _
  simp only [dot,size,profile,cell_c] at *
  simp only [cell,minor,major,commute] at *
  omega

/-- The width is positive in the critical column, even when the
other column is empty. -/
def positivePeak (m : Nat) (f : Cell → Nat) :=
  peak (m-3) fun j => H (m-(j+1)) +
    peak (j+1) fun x => peak (j+1-x) fun y => f ⟨x,y,j+1-x-y⟩

theorem positive_ok {m x z : Nat} {w : Cell} {f : Cell → Nat}
    (ct : Critical m z w.mass x) (cap : x ≤ z) (b : x ≤ f w) :
    x+H (m-w.mass) ≤ positivePeak m f := by
  have l : 2 ≤ m-w.mass := by
    have p := ct.2.1
    by_cases a : m-w.mass ≤ 1
    · rw [hsmall a] at p; omega
    omega
  obtain ⟨j,t⟩ := Nat.exists_eq_add_of_le ct.1
  rw [Nat.add_comm] at t
  rw [t,Nat.add_comm x]
  apply Nat.le_trans _ (peak_ok (show j ≤ m-3 by omega))
  apply Nat.add_le_add_left
  have e : w.x+w.y+w.d=w.mass := rfl
  apply Nat.le_trans _ (peak_ok (show w.x ≤ j+1 by omega))
  apply Nat.le_trans _ (peak_ok (show w.y ≤ j+1-w.x by omega))
  simpa [show j+1-w.x-w.y=w.d by omega] using b

def pairPeak (m x y : Nat) := max (x+y) (max x y + H m)

theorem pair_ok {m x y z u v a b : Nat} (hz : z ≤ H m)
    (eq : Critical m z u x ∨ Critical m z v y)
    (ux : x ≤ 0 ∨ 0 < u) (vy : y ≤ 0 ∨ 0 < v)
    (bx : Critical m z u x → x + H (m-u) ≤ a)
    (by' : Critical m z v y → y + H (m-v) ≤ b) :
    x+H (m-u)+(y+H (m-v)) ≤ pairPeak m a b := by
  unfold pairPeak
  rcases eq with h|h
  · have := bx h
    by_cases g : Critical m z v y
    · have := by' g; omega
    have := (noncritical hz vy g).1; omega
  · have := by' h
    by_cases g : Critical m z u x
    · have := bx g; omega
    have := (noncritical hz ux g).1; omega

def tightTest (m : Nat) (h : Profile) :=
  decide (min (min (H m+1) h.inner) h.rectangles +
    pairPeak m (positivePeak m h.left) (positivePeak m h.right) ≤ m*m)

theorem tight_ok {m : Nat} {B U V : List Int} {P : List Copy} (D : Data B U V P)
    (st : StrengthenedBelow m) (p : Int) (len : B.length=m) (ne : m ≠ 7)
    (crit : Critical m (Total B) U.length (cnt P 1) ∨ Critical m (Total B) V.length (cnt P 2))
    (h : tightTest m (profile p B) = true) : Budget m U.length V.length P.length := by
  obtain ⟨x,a⟩ := D.outside_cap (.inl rfl) (W := U) (fun _ => D.first)
  obtain ⟨y,b⟩ := D.outside_cap (.inr rfl) (W := V) (fun _ => D.second)
  have em {x w : Nat} (h : x ≤ Match B * w) : x ≤ 0 ∨ 0 < w := by
    cases w with
    | zero => simp at h; omega
    | succ w => omega
  obtain ⟨t,l,r⟩ := D.profile_caps p
  have z := total_le B
  rw [len] at z
  have q := pair_ok (a := positivePeak m (profile p B).left) (b := positivePeak m (profile p B).right) z crit (em a) (em b)
    (fun k => by simpa [cell_mass,negs] using positive_ok (m := m) (by simpa [cell_mass,negs] using k) x l)
    (fun k => by simpa [cell_mass,negs] using positive_ok (m := m) (by simpa [cell_mass,negs] using k) y r)
  have i := D.internal (by rw [len]; exact st)
  rw [len,K,if_neg ne] at i
  have := D.rectangles p
  have := of_decide_eq_true h
  have s : cnt P 0 + cnt P 1 + cnt P 2 = P.length := rows weight P
  unfold Budget
  omega

def coarsePositive (m : Nat) (a b c : Cell) :=
  peak (m-3) fun j => H (m-(j+1)) +
    peak (j+1) fun u => coarseSlot a b u (j+1-u) + coarseSlot b c u (j+1-u) + coarseSlot c a u (j+1-u)

theorem coarse_positive {m : Nat} {a b c : Cell} {f : Cell → Nat}
    (h : ∀ w, f w ≤ coarseSlot a b w.c w.d + coarseSlot b c w.c w.d + coarseSlot c a w.c w.d) :
    positivePeak m f ≤ coarsePositive m a b c := by
  apply peak_le
  intro j hj
  apply Nat.le_trans _ (peak_ok hj)
  apply Nat.add_le_add_left
  apply peak_le
  intro x hx
  apply peak_le
  intro y hy
  apply Nat.le_trans _ (peak_ok (show x+y ≤ j+1 by omega))
  simpa only [Cell.c,Nat.sub_sub] using h ⟨x,y,j+1-x-y⟩

def baseCheck (m : Nat) (h : Profile) :=
  decide (min (min (H m+1) (coarseInside h)) h.rectangles +
    pairPeak m (coarsePositive m h.a h.c h.b) (coarsePositive m h.a h.b h.c) ≤ m*m)

theorem sameGray (a b c : Cell) :
    (Profile.mk a b c).rectangles=(Profile.mk (gray a) (gray b) (gray c)).rectangles := by
  simp only [Profile.rectangles,Profile.dot,Profile.sum,gray,Cell.c,Nat.add_zero]

theorem tight_gray {m : Nat} {a b c : Cell}
    (h : baseCheck m ⟨gray a,gray b,gray c⟩ = true) : tightTest m ⟨a,b,c⟩ = true := by
  have x : positivePeak m (Profile.mk a b c).left ≤ coarsePositive m (gray a) (gray c) (gray b) := by
    apply coarse_positive
    intro w
    have := coarse_le (a := a) (i := gray a) (b := c) (j := gray c) rfl rfl rfl rfl w
    have := coarse_le (a := c) (i := gray c) (b := b) (j := gray b) rfl rfl rfl rfl w
    have := coarse_le (a := b) (i := gray b) (b := a) (j := gray a) rfl rfl rfl rfl w
    simp only [Profile.left]
    omega
  have y : positivePeak m (Profile.mk a b c).right ≤ coarsePositive m (gray a) (gray b) (gray c) := by
    apply coarse_positive
    intro w
    have := coarse_le (a := a) (i := gray a) (b := b) (j := gray b) rfl rfl rfl rfl w
    have := coarse_le (a := b) (i := gray b) (b := c) (j := gray c) rfl rfl rfl rfl w
    have := coarse_le (a := c) (i := gray c) (b := a) (j := gray a) rfl rfl rfl rfl w
    simp only [Profile.right]
    omega
  have z : (Profile.mk a b c).inner ≤ coarseInside ⟨gray a,gray b,gray c⟩ := by
    let w := (Profile.mk a b c).sum
    have aux (q : Cell) : joint q q w ≤ coarseSlot (gray q) (gray q) w.c w.d :=
      coarse_le rfl rfl rfl rfl w
    have g := Nat.add_le_add (Nat.add_le_add (aux a) (aux b)) (aux c)
    have u : w.c=(Profile.mk (gray a) (gray b) (gray c)).sum.c := by
      simp only [w,Profile.sum,Cell.c,gray]; omega
    rw [u] at g
    exact g
  have l := of_decide_eq_true h
  dsimp only at l
  unfold tightTest
  apply decide_eq_true
  rw [sameGray]
  unfold pairPeak at *
  omega

def tightRows (m : Nat) (a b c : Cell) :=
  let h := Profile.mk a b c
  if h.sum.d = 0 ∨ h.sum.c < h.sum.d then true else
  baseCheck m h || (secondRow a fun i => secondRow b fun j => secondRow c fun k =>
      tightTest m ⟨i,j,k⟩)

def tightBatch (m i j : Nat) :=
  coarseRow i fun a => coarseRow j fun b => coarseRow (m-i-j) fun c =>
    if a.key ≤ b.key ∧ b.key ≤ c.key then tightRows m a b c else true

def tightScreen (m : Nat) := every m fun i => every (m-i) (tightBatch m i)

theorem pair_swap (m a b : Nat) : pairPeak m a b = pairPeak m b a := by
  unfold pairPeak; omega

def checked (m : Nat) (h : Profile) :=
  if h.sum.d = 0 ∨ h.sum.c < h.sum.d then true else tightTest m h

theorem checked_gray {m : Nat} {a b c : Cell}
    (h : tightRows m (gray a) (gray b) (gray c) = true) : checked m ⟨a,b,c⟩ = true := by
  have s : (Profile.mk (gray a) (gray b) (gray c)).sum.c=(Profile.mk a b c).sum.c := by
    simp only [gray,Profile.sum,Cell.c]; omega
  unfold tightRows at h
  dsimp only at h
  rw [s] at h
  unfold checked
  split
  · rfl
  rename_i ne
  rw [if_neg (show ¬ ((Profile.mk (gray a) (gray b) (gray c)).sum.d=0 ∨
    (Profile.mk a b c).sum.c < (Profile.mk (gray a) (gray b) (gray c)).sum.d) from ne)] at h
  rcases (Bool.or_eq_true _ _).mp h with p|p
  · exact tight_gray p
  exact secondRow_ok (secondRow_ok (secondRow_ok p))

theorem tightSwap₁ (m : Nat) (a b c : Cell) :
    checked m ⟨a,b,c⟩ = checked m ⟨b,a,c⟩ := by
  have s : Profile.sum ⟨a,b,c⟩ = Profile.sum ⟨b,a,c⟩ := by
    simp [Profile.sum,Nat.add_comm]
  have i : Profile.inner ⟨a,b,c⟩ = Profile.inner ⟨b,a,c⟩ := by
    rw [Profile.inner,Profile.inner,s]; dsimp; omega
  have l : Profile.left ⟨a,b,c⟩ = Profile.right ⟨b,a,c⟩ := by
    funext w; unfold Profile.left Profile.right; dsimp; omega
  have r : Profile.right ⟨a,b,c⟩ = Profile.left ⟨b,a,c⟩ := by
    funext w; unfold Profile.left Profile.right; dsimp; omega
  have d : (Profile.mk a b c).rectangles=(Profile.mk b a c).rectangles := by
    unfold Profile.rectangles Profile.dot
    rw [s]
    dsimp only
    omega
  unfold checked tightTest
  rw [s,i,l,r,d,pair_swap]

theorem tightSwap₂ (m : Nat) (a b c : Cell) :
    checked m ⟨a,b,c⟩ = checked m ⟨a,c,b⟩ := by
  have s : Profile.sum ⟨a,b,c⟩ = Profile.sum ⟨a,c,b⟩ := by
    simp [Profile.sum,Nat.add_right_comm]
  have i : Profile.inner ⟨a,b,c⟩ = Profile.inner ⟨a,c,b⟩ := by
    rw [Profile.inner,Profile.inner,s]; dsimp; omega
  have l : Profile.left ⟨a,b,c⟩ = Profile.right ⟨a,c,b⟩ := by
    funext w; unfold Profile.left Profile.right; dsimp; omega
  have r : Profile.right ⟨a,b,c⟩ = Profile.left ⟨a,c,b⟩ := by
    funext w; unfold Profile.left Profile.right; dsimp; omega
  have d : (Profile.mk a b c).rectangles=(Profile.mk a c b).rectangles := by
    unfold Profile.rectangles Profile.dot
    rw [s]
    dsimp only
    omega
  unfold checked tightTest
  rw [s,i,l,r,d,pair_swap]

theorem tight_screen_ok {m : Nat} (proof : tightScreen m = true)
    (h : Profile) (e : h.sum.mass = m) : checked m h = true := by
  have aux (a b c : Cell) (s : a.mass+b.mass+c.mass = m)
      (ab : (gray a).key ≤ (gray b).key) (bc : (gray b).key ≤ (gray c).key) : checked m ⟨a,b,c⟩ = true := by
    have t := every_ok proof (show a.mass ≤ m by omega)
    have v := every_ok t (show b.mass ≤ m-a.mass by omega)
    have q := coarseRow_ok v a rfl
    have r := coarseRow_ok q b rfl
    have z := coarseRow_ok r c (by omega)
    apply checked_gray
    simpa only [if_pos (And.intro ab bc)] using z
  obtain ⟨a,b,c⟩ := h
  have s : a.mass+b.mass+c.mass=m := by
    simp only [Profile.sum,Cell.mass,Cell.c] at *
    omega
  rcases Nat.le_total (gray a).key (gray b).key with ab|ba
  · rcases Nat.le_total (gray b).key (gray c).key with bc|cb
    · exact aux a b c s ab bc
    rw [tightSwap₂]
    rcases Nat.le_total (gray a).key (gray c).key with ac|ca
    · exact aux a c b (by omega) ac cb
    rw [tightSwap₁]; exact aux c a b (by omega) ca ab
  · rw [tightSwap₁]
    rcases Nat.le_total (gray a).key (gray c).key with ac|ca
    · exact aux b a c (by omega) ba ac
    rw [tightSwap₂]
    rcases Nat.le_total (gray b).key (gray c).key with bc|cb
    · exact aux b c a (by omega) bc ca
    rw [tightSwap₁]; exact aux c b a (by omega) cb ba

theorem split_of_tight {m : Nat} (ne : m ≠ 7) (proof : tightScreen m = true) : SplitStep m := by
  intro st B U V P D len split _ crit
  obtain ⟨p,nep,le⟩ := choose_parity split
  have hs := tight_screen_ok proof (profile p B) (by rw [profile_sum,cell_mass,len])
  unfold checked at hs
  rw [if_neg (by rw [profile_sum]; omega)] at hs
  exact tight_ok D st p len ne (crit.resolve_left ne) hs

end Green24
