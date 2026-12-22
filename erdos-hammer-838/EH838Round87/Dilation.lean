module

public import EH838Round87.Portfolio

/-! Replace each letter of each binary path by d copies of that letter.
Stage costs at a new index j can be read at the old index j/d. -/

@[expose] public section
namespace EH838Upper.Dilation
open Half Half.Tr EH25.Opt Erdos838.Core EH25.Opt.Log

def stretch (d : Nat) (c : Nat → Nat) (t : Nat) : Nat :=
  min (d * c (t/d+1)) (d * c (t/d) + t%d)

variable {d L a b : Nat} {c : Nat → Nat}

theorem at_multiple (hd : 0 < d) (p : Path L a c) (k : Nat) :
    stretch d c (d*k) = d*c k := by
  rw [stretch,Nat.mul_div_cancel_left k hd,Nat.mul_mod_right,Nat.add_zero]
  exact Nat.min_eq_right (Nat.mul_le_mul_left _ (p.up k))

theorem steps (hd : 0 < d) (p : Path L a c) (t : Nat) :
    stretch d c t ≤ stretch d c (t+1) ∧ stretch d c (t+1) ≤ stretch d c t + 1 := by
  have ht := Nat.div_add_mod t d
  have hr := Nat.mod_lt t hd
  by_cases e : t%d + 1 < d
  · have u := Nat.div_mod_unique hd |>.mpr
      (show (t%d+1) + d * (t/d) = t+1 ∧ t%d+1 < d from ⟨by omega,e⟩)
    simp only [stretch,u.1,u.2]
    omega
  · have h : t+1 = d*(t/d+1) := by rw [Nat.mul_succ]; omega
    have eq : stretch d c (t+1) = d*c (t/d+1) := by rw [h,at_multiple hd p]
    have le := Nat.mul_le_mul_left d (p.one (t/d))
    rw [Nat.mul_succ] at le
    rw [eq,stretch]
    omega

theorem path (hd : 0 < d) (p : Path L a c) : Path (d*L) (d*a) (stretch d c) := by
  refine ⟨?_,fun t => (steps hd p t).1,fun t => (steps hd p t).2,?_⟩
  · simpa only [Nat.mul_zero,p.zero] using at_multiple hd p 0
  · intro t ht
    have q : L ≤ t/d := (Nat.le_div_iff_mul_le hd).2 (by rw [Nat.mul_comm]; exact ht)
    rw [stretch,p.tot _ q,p.tot _ (by omega)]
    omega

def payload (d : Nat) (x : Lf) : Lf := ⟨stretch d x.c, x.p⟩

def dilate (d : Nat) : Tr Lf → Tr Lf
  | leaf x => leaf (payload d x)
  | node s t l r => node (d*s) (d*t) (dilate d l) (dilate d r)

theorem leaves_dilate (d : Nat) : ∀ T, (dilate d T).leaves = T.leaves.map (payload d)
  | leaf _ => rfl
  | node _ _ l r => by simp only [dilate,leaves,leaves_dilate d l,leaves_dilate d r,List.map_append]

theorem mass_dilate (d : Nat) : ∀ T, (dilate d T).mass = T.mass
  | leaf _ => rfl
  | node _ _ l r => by simp only [dilate, Tr.mass, mass_dilate d l,mass_dilate d r]

theorem legal (hd : 0 < d) {T : Tr Lf} (w : T.Wf Lf.c L b)
    (p : ∀ x ∈ T.leaves, Path L a x.c) : (dilate d T).Wf Lf.c (d*L) (d*b) := by
  induction T generalizing b with
  | leaf => trivial
  | node s t l r ih jh =>
    obtain ⟨s1,sb,tl,wl,wr,gap⟩ := w
    have u : ∀ x ∈ l.leaves, Path L a x.c := fun x hx => p x (List.mem_append_left _ hx)
    have v : ∀ x ∈ r.leaves, Path L a x.c := fun x hx => p x (List.mem_append_right _ hx)
    refine ⟨Nat.mul_pos hd s1, Nat.mul_le_mul_left d sb, Nat.mul_le_mul_left d tl,
      ih wl u,jh wr v,?_⟩
    intro x hx y hy
    rw [leaves_dilate,List.mem_map] at hx hy
    obtain ⟨i,hi,rfl⟩ := hx
    obtain ⟨k,hk,rfl⟩ := hy
    simp only [payload,at_multiple hd (u i hi),at_multiple hd (v k hk)]
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (gap i hi k hk)

theorem good (hd : 0 < d) {T : Tr Lf} (g : Good L a b T) :
    Good (d*L) (d*a) (d*b) (dilate d T) := by
  refine ⟨legal hd g.wf g.path,?_,(mass_dilate d T).trans g.unit,?_⟩
  · intro x hx
    rw [leaves_dilate,List.mem_map] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact path hd (g.path y hy)
  · intro x hx
    rw [leaves_dilate,List.mem_map] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact g.pos y hy

theorem blocks_dilate (hd : 0 < d) (j : Nat) :
    ∀ T, (dilate d T).blocks j = T.blocks (j/d)
  | leaf _ => rfl
  | node s t l r => by
    have eq : d*s ≤ j ↔ s ≤ j/d := by rw [Nat.le_div_iff_mul_le hd,Nat.mul_comm]
    simp only [dilate,blocks,eq,mass_dilate,blocks_dilate hd j l,blocks_dilate hd j r]

theorem entropy (hd : 0 < d) (T : Tr Lf) (j : Nat) :
    E j (dilate d T) = E (j/d) T := by
  unfold E
  rw [blocks_dilate hd]

end EH838Upper.Dilation
