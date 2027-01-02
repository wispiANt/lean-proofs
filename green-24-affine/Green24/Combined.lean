module

public import Green24.JointTest

@[expose] public section

namespace Green24

theorem best_cycle (a b c : Cell) (m : Nat) (p : Bool) :
    best a b c m p = best b c a m p := by
  have e : rowMain a b c p = rowMain b c a p := by
    funext x y
    simp only [rowMain,partScore,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
  have f : tailScore a b c m = tailScore b c a m := by
    funext u v
    unfold tailScore
    omega
  unfold best
  rw [e,f]

def jointCheck (m : Nat) (h : Profile) :=
  if h.sum.d=0 ∨ h.sum.c<h.sum.d then true else
    checked m h || testBoth m h

theorem comboSwap₁ (m : Nat) (a b c : Cell) :
    jointCheck m ⟨a,b,c⟩ = jointCheck m ⟨b,a,c⟩ := by
  have s : Profile.sum ⟨a,b,c⟩ = Profile.sum ⟨b,a,c⟩ := by
    simp [Profile.sum,Nat.add_comm]
  have i : Profile.inner ⟨a,b,c⟩ = Profile.inner ⟨b,a,c⟩ := by
    rw [Profile.inner,Profile.inner,s]; dsimp; omega
  have u : (Profile.mk a b c).sameCap=(Profile.mk b a c).sameCap ∧
      (Profile.mk a b c).paidCap=(Profile.mk b a c).paidCap := by
    unfold Profile.sameCap Profile.paidCap Profile.dCost Profile.opposite
    rw [s]
    simp only [and_self,Profile.cSquares,Profile.dSquares,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  have v (p : Bool) : overall m ⟨a,b,c⟩ p = overall m ⟨b,a,c⟩ p := by
    simp only [overall]
    rw [best_cycle b a c m p,best_cycle b c a m p,best_cycle c a b m p,pair_swap]
  unfold jointCheck testBoth
  rw [tightSwap₁,s,i,u.1,u.2,v,v]


theorem comboSwap₂ (m : Nat) (a b c : Cell) :
    jointCheck m ⟨a,b,c⟩ = jointCheck m ⟨a,c,b⟩ := by
  have s : Profile.sum ⟨a,b,c⟩ = Profile.sum ⟨a,c,b⟩ := by
    simp [Profile.sum,Nat.add_right_comm]
  have i : Profile.inner ⟨a,b,c⟩ = Profile.inner ⟨a,c,b⟩ := by
    rw [Profile.inner,Profile.inner,s]; dsimp; omega
  have u : (Profile.mk a b c).sameCap=(Profile.mk a c b).sameCap ∧
      (Profile.mk a b c).paidCap=(Profile.mk a c b).paidCap := by
    unfold Profile.sameCap Profile.paidCap Profile.dCost Profile.opposite
    rw [s]
    simp only [and_self,Profile.cSquares,Profile.dSquares,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  have v (p : Bool) : overall m ⟨a,b,c⟩ p = overall m ⟨a,c,b⟩ p := by
    simp only [overall]
    rw [pair_swap]
  unfold jointCheck testBoth
  rw [tightSwap₂,s,i,u.1,u.2,v,v]

def comboRows (m : Nat) (a b c : Cell) :=
  let h := Profile.mk a b c
  if h.sum.d = 0 ∨ h.sum.c < h.sum.d then true else
  baseCheck m h || (secondRow a fun i => secondRow b fun j => secondRow c fun k =>
      testBoth m ⟨i,j,k⟩)

def comboBatch (m i j : Nat) :=
  coarseRow i fun a => coarseRow j fun b => coarseRow (m-i-j) fun c =>
    if a.key ≤ b.key ∧ b.key ≤ c.key then comboRows m a b c else true

def comboScreen (m : Nat) := every m fun i => every (m-i) (comboBatch m i)

theorem combo_gray {m : Nat} {a b c : Cell}
    (h : comboRows m (gray a) (gray b) (gray c) = true) : jointCheck m ⟨a,b,c⟩ = true := by
  have s : (Profile.mk (gray a) (gray b) (gray c)).sum.c=(Profile.mk a b c).sum.c := by
    simp only [gray,Profile.sum,Cell.c]; omega
  unfold comboRows at h
  dsimp only at h
  rw [s] at h
  unfold jointCheck
  split
  · rfl
  rename_i ne
  rw [if_neg (show ¬ ((Profile.mk (gray a) (gray b) (gray c)).sum.d=0 ∨
    (Profile.mk a b c).sum.c < (Profile.mk (gray a) (gray b) (gray c)).sum.d) from ne)] at h
  rcases (Bool.or_eq_true _ _).mp h with p|p
  · apply (Bool.or_eq_true _ _).mpr
    left
    unfold checked
    rw [if_neg ne]
    exact tight_gray p
  apply (Bool.or_eq_true _ _).mpr
  right
  exact secondRow_ok (secondRow_ok (secondRow_ok p))

theorem combo_screen_ok {m : Nat} (proof : comboScreen m = true)
    (h : Profile) (e : h.sum.mass = m) : jointCheck m h = true := by
  have aux (a b c : Cell) (s : a.mass+b.mass+c.mass = m)
      (ab : (gray a).key ≤ (gray b).key) (bc : (gray b).key ≤ (gray c).key) : jointCheck m ⟨a,b,c⟩ = true := by
    have t := every_ok proof (show a.mass ≤ m by omega)
    have v := every_ok t (show b.mass ≤ m-a.mass by omega)
    have q := coarseRow_ok v a rfl
    have r := coarseRow_ok q b rfl
    have z := coarseRow_ok r c (by omega)
    apply combo_gray
    simpa only [if_pos (And.intro ab bc)] using z
  obtain ⟨a,b,c⟩ := h
  have s : a.mass+b.mass+c.mass=m := by
    simp only [Profile.sum,Cell.mass,Cell.c] at *
    omega
  rcases Nat.le_total (gray a).key (gray b).key with ab|ba
  · rcases Nat.le_total (gray b).key (gray c).key with bc|cb
    · exact aux a b c s ab bc
    rw [comboSwap₂]
    rcases Nat.le_total (gray a).key (gray c).key with ac|ca
    · exact aux a c b (by omega) ac cb
    rw [comboSwap₁]; exact aux c a b (by omega) ca ab
  · rw [comboSwap₁]
    rcases Nat.le_total (gray a).key (gray c).key with ac|ca
    · exact aux b a c (by omega) ba ac
    rw [comboSwap₂]
    rcases Nat.le_total (gray b).key (gray c).key with bc|cb
    · exact aux b c a (by omega) bc ca
    rw [comboSwap₁]; exact aux c b a (by omega) cb ba

theorem split_of_combo {m : Nat} (ne : m ≠ 7) (proof : comboScreen m = true) : SplitStep m := by
  intro st B U V P D len split _ crit
  obtain ⟨p,nep,le⟩ := choose_parity split
  have hs := combo_screen_ok proof (profile p B) (by rw [profile_sum,cell_mass,len])
  unfold jointCheck at hs
  rw [if_neg (by rw [profile_sum]; omega)] at hs
  rcases (Bool.or_eq_true _ _).mp hs with t|t
  · unfold checked at t
    rw [if_neg (by rw [profile_sum]; omega)] at t
    exact tight_ok D st p len ne (crit.resolve_left ne) t
  have dp : 0 < (minor p B).length := Nat.pos_of_ne_zero nep
  have cp : 0 < (major p B).length := by rw [← cell_c]; omega
  rw [← len] at t crit ⊢
  exact D.testBoth_ok (by rw [len]; exact st) p cp dp (crit.resolve_left (by omega)) t

end Green24
