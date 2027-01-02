module

public import Green24.ThroughEight
public import Green24.Analytic

@[expose] public section

namespace Green24

def coarseSlot (i j : Cell) (u v : Nat) := kernel i.c j.mass u + kernel i.d j.mass v

def coarsePeak (m : Nat) (a b c : Cell) :=
  peak (m-2) fun w => H (m-w) +
    peak w fun u => coarseSlot a b u (w-u) + coarseSlot b c u (w-u) + coarseSlot c a u (w-u)

def coarseInside (h : Profile) :=
  let u := h.sum.c
  let v := h.sum.d
  coarseSlot h.a h.a u v + coarseSlot h.b h.b u v + coarseSlot h.c h.c u v

def coarseTest (m : Nat) (h : Profile) :=
  decide (min (H m+1) (coarseInside h) + max (H m) (coarsePeak m h.a h.c h.b)
    + max (H m) (coarsePeak m h.a h.b h.c) ≤ m*m)

theorem peak_le {n k : Nat} {f : Nat → Nat} (h : ∀ i, i ≤ n → f i ≤ k) : peak n f ≤ k := by
  induction n with
  | zero => exact h 0 (Nat.le_refl _)
  | succ n ih =>
    have := ih (fun i hi => h i (by omega))
    have := h (n+1) (Nat.le_refl _)
    rw [peak]
    omega

theorem coarse_le {a b i j : Cell} (ac : a.c=i.c) (ad : a.d=i.d)
    (bc : b.c=j.c) (bd : b.d=j.d) (w : Cell) :
    joint a b w ≤ coarseSlot i j w.c w.d := by
  unfold joint coarseSlot
  rw [smaller_eq, ac,ad,show b.mass=j.mass by unfold Cell.mass; omega]
  omega

theorem coarse_score {m : Nat} {a b c : Cell} {f : Cell → Nat}
    (h : ∀ w, f w ≤ coarseSlot a b w.c w.d + coarseSlot b c w.c w.d + coarseSlot c a w.c w.d) :
    score m f ≤ max (H m) (coarsePeak m a b c) := by
  apply Nat.max_le.mpr
  refine ⟨Nat.le_max_left _ _,Nat.le_trans ?_ (Nat.le_max_right _ _)⟩
  apply peak_le
  intro w hw
  apply Nat.le_trans _ (peak_ok hw)
  apply Nat.add_le_add_left
  apply peak_le
  intro x hx
  apply peak_le
  intro y hy
  apply Nat.le_trans _ (peak_ok (show x+y ≤ w by omega))
  simpa only [Cell.c,Nat.sub_sub] using h ⟨x,y,w-x-y⟩

theorem coarse_sound {m : Nat} {a b c A B C : Cell}
    (ac : a.c=A.c) (ad : a.d=A.d) (bc : b.c=B.c) (bd : b.d=B.d) (cc : c.c=C.c) (cd : c.d=C.d)
    (ht : coarseTest m ⟨A,B,C⟩ = true) : test m ⟨a,b,c⟩ = true := by
  have x : score m (Profile.mk a b c).left ≤ max (H m) (coarsePeak m A C B) := by
    apply coarse_score
    intro w
    have := coarse_le ac ad cc cd w
    have := coarse_le cc cd bc bd w
    have := coarse_le bc bd ac ad w
    simp only [Profile.left]
    omega
  have y : score m (Profile.mk a b c).right ≤ max (H m) (coarsePeak m A B C) := by
    apply coarse_score
    intro w
    have := coarse_le ac ad bc bd w
    have := coarse_le bc bd cc cd w
    have := coarse_le cc cd ac ad w
    simp only [Profile.right]
    omega
  have z : (Profile.mk a b c).inner ≤ coarseInside ⟨A,B,C⟩ := by
    let w := (Profile.mk a b c).sum
    have g := Nat.add_le_add (Nat.add_le_add (coarse_le ac ad ac ad w)
      (coarse_le bc bd bc bd w)) (coarse_le cc cd cc cd w)
    have u : w.c=(Profile.mk A B C).sum.c := by
      simp only [w,Profile.sum,Cell.c] at *; omega
    have v : w.d=(Profile.mk A B C).sum.d := by simp [w,Profile.sum,ad,bd,cd]
    rw [u,v] at g
    exact g
  have l := of_decide_eq_true ht
  dsimp only at l
  unfold test
  split
  · rfl
  apply decide_eq_true
  omega

def coarseRow (m : Nat) (f : Cell → Bool) := every m fun a => f ⟨a,0,m-a⟩
def secondRow (a : Cell) (f : Cell → Bool) := every a.x fun i => f ⟨i,a.x-i,a.d⟩

def refineTest (m : Nat) (a b c : Cell) :=
  let h := Profile.mk a b c
  if h.sum.d = 0 ∨ h.sum.c < h.sum.d then true else
  coarseTest m h || (secondRow a fun i => secondRow b fun j => secondRow c fun k =>
      test m ⟨i,j,k⟩)

def gray (a : Cell) : Cell := ⟨a.c,0,a.d⟩

def screened (m : Nat) :=
  every m fun i => every (m-i) fun j =>
    coarseRow i fun a => coarseRow j fun b => coarseRow (m-i-j) fun c =>
      if a.key ≤ b.key ∧ b.key ≤ c.key then refineTest m a b c else true

theorem coarseRow_ok {m : Nat} {f : Cell → Bool} (h : coarseRow m f = true)
    (a : Cell) (s : a.mass=m) : f (gray a) = true := by
  unfold Cell.mass at s
  have := every_ok h (show a.c ≤ m by omega)
  simpa only [gray,show m-a.c=a.d by omega] using this

theorem secondRow_ok {a : Cell} {f : Cell → Bool} (h : secondRow (gray a) f = true) :
    f a = true := by
  have p := every_ok h (show a.x ≤ (gray a).x by simp [gray,Cell.c])
  simpa [gray,Cell.c] using p

theorem refined {m : Nat} {a b c : Cell}
    (h : refineTest m (gray a) (gray b) (gray c) = true) : test m ⟨a,b,c⟩ = true := by
  have s : (Profile.mk (gray a) (gray b) (gray c)).sum.c=(Profile.mk a b c).sum.c := by
    simp only [gray,Profile.sum,Cell.c]; omega
  unfold refineTest at h
  dsimp only at h
  rw [s] at h
  split at h
  · rename_i z
    unfold test
    exact if_pos z
  rcases (Bool.or_eq_true _ _).mp h with p|p
  · exact coarse_sound (A := gray a) (B := gray b) (C := gray c) (by simp [gray,Cell.c]) rfl (by simp [gray,Cell.c]) rfl
      (by simp [gray,Cell.c]) rfl p
  exact secondRow_ok (secondRow_ok (secondRow_ok p))

theorem screened_ok {m : Nat} (proof : screened m = true)
    (h : Profile) (e : h.sum.mass = m) : test m h = true := by
  have aux (a b c : Cell) (s : a.mass+b.mass+c.mass = m)
      (ab : (gray a).key ≤ (gray b).key) (bc : (gray b).key ≤ (gray c).key) : test m ⟨a,b,c⟩ = true := by
    have t := every_ok proof (show a.mass ≤ m by omega)
    have v := every_ok t (show b.mass ≤ m-a.mass by omega)
    have q := coarseRow_ok v a rfl
    have r := coarseRow_ok q b rfl
    have z := coarseRow_ok r c (by omega)
    apply refined
    simpa only [if_pos (And.intro ab bc)] using z
  obtain ⟨a,b,c⟩ := h
  have s : a.mass+b.mass+c.mass=m := by
    simp only [Profile.sum,Cell.mass,Cell.c] at *
    omega
  rcases Nat.le_total (gray a).key (gray b).key with ab|ba
  · rcases Nat.le_total (gray b).key (gray c).key with bc|cb
    · exact aux a b c s ab bc
    rw [swap₂]
    rcases Nat.le_total (gray a).key (gray c).key with ac|ca
    · exact aux a c b (by omega) ac cb
    rw [swap₁]; exact aux c a b (by omega) ca ab
  · rw [swap₁]
    rcases Nat.le_total (gray a).key (gray c).key with ac|ca
    · exact aux b a c (by omega) ba ac
    rw [swap₂]
    rcases Nat.le_total (gray b).key (gray c).key with bc|cb
    · exact aux b c a (by omega) bc ca
    rw [swap₁]; exact aux c b a (by omega) cb ba

theorem split_of_screen {m : Nat} (ne7 : m ≠ 7) (proof : screened m = true) : SplitStep m := by
  intro st B U V P D len split _ _
  obtain ⟨p,ne,le⟩ := choose_parity split
  have hs := screened_ok proof (profile p B) (by rw [profile_sum,cell_mass,len])
  unfold test at hs
  rw [if_neg (by rw [profile_sum]; omega)] at hs
  have limit := of_decide_eq_true hs
  obtain ⟨t,a,b⟩ := D.profile_caps p
  have z := total_le B
  have i := D.internal (by rw [len]; exact st)
  rw [len] at z i
  rw [K,if_neg ne7,Nat.add_zero] at i
  have x := score_ok (Nat.le_trans (D.outside_cap (.inl rfl) (W := U) (fun _ => D.first)).1 z) a
  have y := score_ok (Nat.le_trans (D.outside_cap (.inr rfl) (W := V) (fun _ => D.second)).1 z) b
  simp only [cell_mass,negs,List.length_map] at x y
  have r : cnt P 0 + cnt P 1 + cnt P 2 = P.length := rows weight P
  have l := Nat.le_min.mpr (And.intro i t)
  unfold Budget
  omega

end Green24
