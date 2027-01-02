module

public import Green24.Finite
public import Green24.Saturation

@[expose] public section

namespace Green24

/-- Score of a nonempty target. A lone target may earn the bonus
when the entire outside width is one. -/
def price (m z : Nat) (allCells alone : Bool) (f : Cell → Nat) :=
  max z (peak (m-3) fun k =>
    let w := k+1
    if allCells && w+2 == m then z else
      H (m-w) + (peak w fun x => peak (w-x) fun y => f ⟨x,y,w-x-y⟩) -
        (if alone then bonus m w 0 else 0))

def paired (m t z : Nat) (allCells : Bool) (f g : Cell → Nat) :=
  let both := t + price m z allCells false f + price m z allCells false g
  let one := t + H m + max (price m z allCells true f) (price m z allCells true g)
  max both one

def check (m : Nat) (h : Profile) : Bool :=
  if h.sum.d = 0 ∨ h.sum.c < h.sum.d then true else
    decide (paired m (min (K m) h.inner) h.total (decide h.full)
      h.left h.right ≤ m*m)

def orderedCheck (m : Nat) (h : Profile) :=
  if h.a.key ≤ h.b.key ∧ h.b.key ≤ h.c.key then check m h else true

theorem paired_comm (m t z : Nat) (a : Bool) (f g : Cell → Nat) :
    paired m t z a f g = paired m t z a g f := by
  unfold paired
  rw [Nat.add_right_comm t, Nat.max_comm (price m z a true f)]

theorem checkSwap₁ (m : Nat) (a b c : Cell) :
    check m ⟨a,b,c⟩ = check m ⟨b,a,c⟩ := by
  have s : Profile.sum ⟨a,b,c⟩ = Profile.sum ⟨b,a,c⟩ := by
    simp [Profile.sum,Nat.add_comm]
  have i : Profile.inner ⟨a,b,c⟩ = Profile.inner ⟨b,a,c⟩ := by
    rw [Profile.inner,Profile.inner,s]; dsimp; omega
  have l : Profile.left ⟨a,b,c⟩ = Profile.right ⟨b,a,c⟩ := by
    funext w; unfold Profile.left Profile.right; dsimp; omega
  have r : Profile.right ⟨a,b,c⟩ = Profile.left ⟨b,a,c⟩ := by
    funext w; unfold Profile.left Profile.right; dsimp; omega
  have z : Profile.total ⟨a,b,c⟩ = Profile.total ⟨b,a,c⟩ := by
    simp only [Profile.total,Z]; grind
  have u : Profile.full ⟨a,b,c⟩ = Profile.full ⟨b,a,c⟩ := by
    simp only [Profile.full]; apply propext; omega
  have d : decide (Profile.full ⟨a,b,c⟩) = decide (Profile.full ⟨b,a,c⟩) := by
    simp [u]
  unfold check
  rw [s,i,z,d,l,r,paired_comm]

theorem checkSwap₂ (m : Nat) (a b c : Cell) :
    check m ⟨a,b,c⟩ = check m ⟨a,c,b⟩ := by
  have s : Profile.sum ⟨a,b,c⟩ = Profile.sum ⟨a,c,b⟩ := by
    simp [Profile.sum,Nat.add_right_comm]
  have i : Profile.inner ⟨a,b,c⟩ = Profile.inner ⟨a,c,b⟩ := by
    rw [Profile.inner,Profile.inner,s]; dsimp; omega
  have l : Profile.left ⟨a,b,c⟩ = Profile.right ⟨a,c,b⟩ := by
    funext w; unfold Profile.left Profile.right; dsimp; omega
  have r : Profile.right ⟨a,b,c⟩ = Profile.left ⟨a,c,b⟩ := by
    funext w; unfold Profile.left Profile.right; dsimp; omega
  have z : Profile.total ⟨a,b,c⟩ = Profile.total ⟨a,c,b⟩ := by
    simp only [Profile.total,Z]; grind
  have u : Profile.full ⟨a,b,c⟩ = Profile.full ⟨a,c,b⟩ := by
    simp only [Profile.full]; apply propext; omega
  have d : decide (Profile.full ⟨a,b,c⟩) = decide (Profile.full ⟨a,c,b⟩) := by
    simp [u]
  unfold check
  rw [s,i,z,d,l,r,paired_comm]

theorem ordered_ok {m : Nat} (proof : profiles m (orderedCheck m) = true)
    (h : Profile) (e : h.sum.mass = m) : check m h = true := by
  have aux (a b c : Cell) (s : a.mass+b.mass+c.mass = m)
      (ab : a.key ≤ b.key) (bc : b.key ≤ c.key) : check m ⟨a,b,c⟩ = true := by
    have z : (Profile.mk a b c).sum.mass = m := by
      simp only [Profile.sum,Cell.mass,Cell.c] at *
      omega
    have q := profiles_ok proof _ z
    simpa [orderedCheck,ab,bc] using q
  obtain ⟨a,b,c⟩ := h
  have s : a.mass+b.mass+c.mass=m := by
    simp only [Profile.sum,Cell.mass,Cell.c] at *
    omega
  rcases Nat.le_total a.key b.key with ab|ba
  · rcases Nat.le_total b.key c.key with bc|cb
    · exact aux a b c s ab bc
    rw [checkSwap₂]
    rcases Nat.le_total a.key c.key with ac|ca
    · exact aux a c b (by omega) ac cb
    rw [checkSwap₁]; exact aux c a b (by omega) ca ab
  · rw [checkSwap₁]
    rcases Nat.le_total a.key c.key with ac|ca
    · exact aux b a c (by omega) ba ac
    rw [checkSwap₂]
    rcases Nat.le_total b.key c.key with bc|cb
    · exact aux b c a (by omega) bc ca
    rw [checkSwap₁]; exact aux c b a (by omega) cb ba

theorem price_ok {m z x : Nat} {w : Cell} {a : Bool} {f : Cell → Nat}
    (pos : 0 < w.mass) (baseCap : x ≤ z)
    (sharp : a = true → w.mass+2=m → x < z)
    (digitCap : x ≤ f w) (alone : Bool) :
    x + H (m-w.mass) ≤ price m z a alone f + (if alone then bonus m w.mass 0 else 0) := by
  unfold price
  by_cases h : w.mass ≤ m-2 ∧ 2 ≤ m
  · have eq : w.mass-1+1 = w.mass := by omega
    have p := peak_ok (f := fun k =>
      let t := k+1
      if a && t+2 == m then z else
        H (m-t) + (peak t fun i => peak (t-i) fun j => f ⟨i,j,t-i-j⟩) -
          (if alone then bonus m t 0 else 0)) (show w.mass-1 ≤ m-3 by omega)
    dsimp only at p
    rw [eq] at p
    split at p
    · rename_i cond
      simp only [Bool.and_eq_true,beq_iff_eq] at cond
      have := sharp cond.1 cond.2
      rw [show m-w.mass = 2 by omega, show H 2 = 1 by rfl]
      exact Nat.le_trans (by omega : x+1 ≤ z) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _))
    · have k : x ≤ peak w.mass (fun i => peak (w.mass-i) fun j => f ⟨i,j,w.mass-i-j⟩) := by
        have e : w.x+w.y+w.d=w.mass := rfl
        apply Nat.le_trans _ (peak_ok (show w.x ≤ w.mass by omega))
        apply Nat.le_trans _ (peak_ok (show w.y ≤ w.mass-w.x by omega))
        simpa [show w.mass-w.x-w.y=w.d by omega] using digitCap
      apply Nat.le_trans _ (Nat.add_le_add_right (Nat.le_max_right _ _) _)
      apply Nat.le_trans _ (Nat.add_le_add_right p _)
      omega
  · rw [hsmall (show m-w.mass ≤ 1 by omega)]
    exact Nat.le_trans baseCap (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _))

theorem split_of_check {m : Nat} (proof : profiles m (orderedCheck m) = true) : SplitStep m := by
  intro st B U V P D len split _ _
  obtain ⟨p,ne,le⟩ := choose_parity split
  have hs := ordered_ok proof (profile p B) (by rw [profile_sum,cell_mass,len])
  unfold check at hs
  rw [if_neg (by rw [profile_sum]; omega)] at hs
  have limit := of_decide_eq_true hs
  obtain ⟨t,a,b⟩ := D.profile_caps p
  have i := D.internal (by rw [len]; exact st)
  rw [len] at i
  have r : cnt P 0 + cnt P 1 + cnt P 2 = P.length := rows weight P
  have l := Nat.le_min.mpr (And.intro i t)
  have aux (e : Int) (he : e=1 ∨ e=2) (W : List Int)
      (toW : ∀ q ∈ Slice P e, weight q ∈ W)
      (f : Cell → Nat) (cap : cnt P e ≤ f (cell p (negs W))) (alone : Bool)
      (pos : 0 < W.length) :
      cnt P e + H (m-W.length) ≤ price m (profile p B).total (decide (profile p B).full)
        alone f + (if alone then bonus m W.length 0 else 0) := by
    have eW : (cell p (negs W)).mass = W.length := by simp [negs]
    have pr := price_ok (m := m) (z := (profile p B).total) (a := decide (profile p B).full)
      (by rw [eW]; exact pos) (by rw [profile_total]; exact (D.outside_cap he toW).1)
      (by
        intro eq width
        rw [profile_total]
        exact D.strict (of_decide_eq_true eq) he toW (by omega)) cap alone
    rw [eW] at pr
    exact pr
  have u := aux 1 (.inl rfl) U (fun _ => D.first) _ a
  have v := aux 2 (.inr rfl) V (fun _ => D.second) _ b
  have w := D.nonempty
  unfold paired at limit
  dsimp only at limit
  have both := (Nat.max_le.mp limit).1
  have onlyOne := (Nat.max_le.mp limit).2
  unfold Budget
  by_cases eu : U.length = 0
  · have x := (D.outside_cap (.inl rfl) (W := U) (fun _ => D.first)).2
    have y := v true (by omega)
    simp only [eu,Nat.mul_zero,Nat.sub_zero,if_true] at x y ⊢
    have eq : bonus m 0 V.length = bonus m V.length 0 := by simp [bonus]
    omega
  by_cases ev : V.length = 0
  · have x := u true (by omega)
    have y := (D.outside_cap (.inr rfl) (W := V) (fun _ => D.second)).2
    simp only [ev,Nat.mul_zero,Nat.sub_zero,if_true] at x y ⊢
    omega
  have x := u false (by omega)
  have y := v false (by omega)
  simp at x y
  omega

set_option maxHeartbeats 12000000 in
theorem test6 : profiles 6 (orderedCheck 6) = true := by
  simp only [profiles, every, Bool.and_eq_true, Nat.reduceSub]
  repeat' apply And.intro
  all_goals decide +kernel


theorem base_seven : StrengthenedBelow 7 :=
  next_size (by decide : 4 ≤ 6) base_six (split_of_check test6)

theorem maximum_seven (n : Nat) (hn : 1 ≤ n) (h : n ≤ 7) : Maximum n (target n) :=
  maximum_of_strengthened n (shorter h base_seven) hn

theorem exceptional : Maximum 7 11 := maximum_seven 7 (by decide) (by decide)

end Green24
