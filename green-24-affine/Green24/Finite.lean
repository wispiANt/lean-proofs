module

public import Green24.Digits

@[expose] public section

namespace Green24

def every : Nat → (Nat → Bool) → Bool
  | 0, f => f 0
  | n+1, f => f (n+1) && every n f

def cells (n : Nat) (f : Cell → Bool) :=
  every n fun x => every (n-x) fun y => f ⟨x,y,n-x-y⟩

def profiles (m : Nat) (f : Profile → Bool) :=
  every m fun a => every (m-a) fun b =>
    cells a fun i => cells b fun j => cells (m-a-b) fun k => f ⟨i,j,k⟩

def peak : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | n+1, f => (f (n+1)) + (peak n f - f (n+1))

def score (m : Nat) (f : Cell → Nat) :=
  max (H m) (peak (m-2) fun w => H (m-w) +
    peak w fun x => peak (w-x) fun y => f ⟨x,y,w-x-y⟩)

def test (m : Nat) (h : Profile) : Bool :=
  if h.sum.d = 0 ∨ h.sum.c < h.sum.d then true else
  decide (min (H m + 1) h.inner + score m h.left + score m h.right ≤ m*m)

theorem every_ok {n x : Nat} {f : Nat → Bool} (h : every n f = true) (le : x ≤ n) :
    f x = true := by
  induction n with
  | zero => simpa [every,show x=0 by omega] using h
  | succ n ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp h
    by_cases e : x=n+1
    · exact e.symm ▸ a
    · exact ih b (by omega)

theorem cells_ok {n : Nat} {f : Cell → Bool} (h : cells n f = true)
    (a : Cell) (e : a.mass = n) : f a = true := by
  obtain ⟨x,y,d⟩ := a
  change x+y+d = n at e
  have h₁ := every_ok h (show x ≤ n by omega)
  have h₂ := every_ok h₁ (show y ≤ n-x by omega)
  simpa [show n-x-y = d by omega] using h₂

theorem profiles_ok {m : Nat} {f : Profile → Bool} (h : profiles m f = true)
    (a : Profile) (e : a.sum.mass = m) : f a = true := by
  have s : a.a.mass + a.b.mass + a.c.mass = m := by
    unfold Profile.sum Cell.mass Cell.c at *
    dsimp at e
    omega
  have h₁ := every_ok h (show a.a.mass ≤ m by omega)
  have h₂ := every_ok h₁ (show a.b.mass ≤ m-a.a.mass by omega)
  have h₃ := cells_ok h₂ a.a rfl
  have h₄ := cells_ok h₃ a.b rfl
  exact cells_ok h₄ a.c (by omega)

theorem peak_ok {n x : Nat} {f : Nat → Nat} (le : x ≤ n) : f x ≤ peak n f := by
  induction n with
  | zero => simp [peak,show x=0 by omega]
  | succ n ih =>
    rw [peak]
    by_cases e : x=n+1
    · rw [e]; omega
    · have := ih (by omega); omega

theorem score_ok {m x : Nat} {f : Cell → Nat} {w : Cell}
    (cap : x ≤ H m) (jointCap : x ≤ f w) : x + H (m-w.mass) ≤ score m f := by
  unfold score
  by_cases h : w.mass ≤ m-2
  · apply Nat.le_trans _ (Nat.le_max_right _ _)
    apply Nat.le_trans _ (peak_ok h)
    rw [Nat.add_comm]
    apply Nat.add_le_add_left
    have e : w.x+w.y+w.d=w.mass := rfl
    apply Nat.le_trans _ (peak_ok (show w.x ≤ w.mass by omega))
    apply Nat.le_trans _ (peak_ok (show w.y ≤ w.mass-w.x by omega))
    simpa [show w.mass-w.x-w.y=w.d by omega] using jointCap
  · rw [hsmall (show m-w.mass ≤ 1 by omega)]
    exact Nat.le_trans cap (Nat.le_max_left _ _)

theorem choose_parity {B : List Int} (split : ¬ ∃ p, ∀ x ∈ B, x%2 = p) :
    ∃ p, (cell p B).d ≠ 0 ∧ (cell p B).d ≤ (cell p B).c := by
  have pos (p : Int) : (cell p B).d ≠ 0 := by
    intro e
    have h := cell_mass p B
    rw [Cell.mass,e,cell_c] at h
    have eq := List.length_filter_eq_length_iff.mp (show (major p B).length = B.length by omega)
    exact split ⟨p,fun x hx => of_decide_eq_true (eq _ hx)⟩
  have sw (p : Int) (h : p=0 ∨ p=1) : (cell p B).d = (cell (1-p) B).c := by
    rw [cell_c]
    change (minor p B).length = _
    unfold minor major
    congr 1
    apply List.filter_congr
    intro x _
    by_cases he : x%2=p
    · simp [parity,he]; omega
    · have : x%2=1-p := by omega
      simp [parity,this]; omega
  by_cases h : (cell 0 B).d ≤ (cell 0 B).c
  · exact ⟨0,pos _,h⟩
  · have a := sw 0 (.inl rfl)
    have b := sw 1 (.inr rfl)
    change (cell 0 B).d = (cell 1 B).c at a
    change (cell 1 B).d = (cell 0 B).c at b
    exact ⟨1,pos _,by omega⟩

def Cell.key (a : Cell) := 100*a.x + 10*a.y + a.d

def orderedTest (m : Nat) (h : Profile) :=
  if h.a.key ≤ h.b.key ∧ h.b.key ≤ h.c.key then test m h else true

theorem swap₁ (m : Nat) (a b c : Cell) :
    test m ⟨a,b,c⟩ = test m ⟨b,a,c⟩ := by
  have s : Profile.sum ⟨a,b,c⟩ = Profile.sum ⟨b,a,c⟩ := by
    simp [Profile.sum,Nat.add_comm]
  have i : Profile.inner ⟨a,b,c⟩ = Profile.inner ⟨b,a,c⟩ := by
    rw [Profile.inner,Profile.inner,s]; dsimp; omega
  have l : Profile.left ⟨a,b,c⟩ = Profile.right ⟨b,a,c⟩ := by
    funext w; unfold Profile.left Profile.right; dsimp; omega
  have r : Profile.right ⟨a,b,c⟩ = Profile.left ⟨b,a,c⟩ := by
    funext w; unfold Profile.left Profile.right; dsimp; omega
  unfold test
  rw [s,i,l,r,Nat.add_right_comm]

theorem swap₂ (m : Nat) (a b c : Cell) :
    test m ⟨a,b,c⟩ = test m ⟨a,c,b⟩ := by
  have s : Profile.sum ⟨a,b,c⟩ = Profile.sum ⟨a,c,b⟩ := by
    simp [Profile.sum,Nat.add_right_comm]
  have i : Profile.inner ⟨a,b,c⟩ = Profile.inner ⟨a,c,b⟩ := by
    rw [Profile.inner,Profile.inner,s]; dsimp; omega
  have l : Profile.left ⟨a,b,c⟩ = Profile.right ⟨a,c,b⟩ := by
    funext w; unfold Profile.left Profile.right; dsimp; omega
  have r : Profile.right ⟨a,b,c⟩ = Profile.left ⟨a,c,b⟩ := by
    funext w; unfold Profile.left Profile.right; dsimp; omega
  unfold test
  rw [s,i,l,r,Nat.add_right_comm]

theorem sorted_ok {m : Nat} (proof : profiles m (orderedTest m) = true)
    (h : Profile) (e : h.sum.mass = m) : test m h = true := by
  have aux (a b c : Cell) (s : a.mass+b.mass+c.mass = m)
      (ab : a.key ≤ b.key) (bc : b.key ≤ c.key) : test m ⟨a,b,c⟩ = true := by
    have z : (Profile.mk a b c).sum.mass = m := by
      simp only [Profile.sum,Cell.mass,Cell.c] at *
      omega
    have q := profiles_ok proof _ z
    simpa [orderedTest,ab,bc] using q
  obtain ⟨a,b,c⟩ := h
  have s : a.mass+b.mass+c.mass=m := by
    simp only [Profile.sum,Cell.mass,Cell.c] at *
    omega
  rcases Nat.le_total a.key b.key with ab|ba
  · rcases Nat.le_total b.key c.key with bc|cb
    · exact aux a b c s ab bc
    rw [swap₂]
    rcases Nat.le_total a.key c.key with ac|ca
    · exact aux a c b (by omega) ac cb
    rw [swap₁]; exact aux c a b (by omega) ca ab
  · rw [swap₁]
    rcases Nat.le_total a.key c.key with ac|ca
    · exact aux b a c (by omega) ba ac
    rw [swap₂]
    rcases Nat.le_total b.key c.key with bc|cb
    · exact aux b c a (by omega) bc ca
    rw [swap₁]; exact aux c b a (by omega) cb ba

theorem split_of_test {m : Nat} (ne7 : m ≠ 7) (proof : profiles m (orderedTest m) = true) : SplitStep m := by
  intro st B U V P D len split _ _
  obtain ⟨p,ne,le⟩ := choose_parity split
  have hs := sorted_ok proof (profile p B) (by rw [profile_sum,cell_mass,len])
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

set_option maxHeartbeats 2000000 in
theorem test4 : profiles 4 (orderedTest 4) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem test5 : profiles 5 (orderedTest 5) = true := by decide +kernel

theorem base_six : StrengthenedBelow 6 :=
  next_size (by decide : 4 ≤ 5)
    (next_size (by decide : 4 ≤ 4) base_four (split_of_test (by decide) test4)) (split_of_test (by decide) test5)

theorem maximum_six (n : Nat) (hn : 1 ≤ n) (h : n ≤ 6) : Maximum n (target n) :=
  maximum_of_strengthened n (shorter h base_six) hn

end Green24
