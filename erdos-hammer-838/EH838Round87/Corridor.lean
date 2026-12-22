module

public import EH26.Half86.GraphEnt

/-! A local checker for corridor scripts, with times and totals relative to
each segment. The input table supplies already legal smaller trees. This
checks separation and stage order only. Entropy accounting is separate. -/

@[expose] public section
namespace EH838Upper.Corridor
open Half Half.Tr

inductive Script where
  | use
  | pin (d x : Nat) (l r : Script)
  | test (s t c : Nat) (q : Rat) (l r : Script)

open Script

/-- Prefix bounds at t for a segment of length L with a ones. After
a pin the two prefix counts add, including when t is outside a segment. -/
def bounds (L a t : Nat) : Script → Nat × Nat
  | use => (a - (L-t), min a t)
  | pin d x l r =>
    let u := bounds d x t l
    let v := bounds (L-d) (a-x) (t-d) r
    (u.1 + v.1, u.2 + v.2)
  | test _ _ _ _ l r =>
    let u := bounds L a t l
    let v := bounds L a t r
    (min u.1 v.1, max u.2 v.2)

/-- A decision must separate every word in the two supports. -/
def check (L a b : Nat) : Script → Bool
  | use => decide (a ≤ L)
  | pin d x l r =>
    decide (0 < d ∧ d < L ∧ x ≤ a) && check d x b l && check (L-d) (a-x) b r
  | test s t c q l r =>
    decide (1 ≤ s ∧ s ≤ b ∧ t ≤ L ∧ 0 < q ∧ q < 1 ∧
      (bounds L a t l).2 ≤ c ∧ c+s ≤ (bounds L a t r).1) &&
    check L a s l && check L a s r

/-- Time 6 alone does not fix the count at 3. -/
theorem rejects : check 9 4 2
    (test 2 3 1 (1/2) (pin 6 4 use use) (pin 3 3 use use)) = false := by decide +kernel

theorem accepts : check 9 4 2
    (test 2 3 1 (1/2) (pin 3 1 use (pin 3 3 use use)) (pin 3 3 use use)) = true := by
  decide +kernel

abbrev Table := Nat → Nat → Nat → Tr Lf

def scale (q : Rat) (x : Lf) : Lf := ⟨x.c,q*x.p⟩

def tree (τ : Table) (L a b : Nat) : Script → Tr Lf
  | use => τ L a b
  | pin d x l r => join d 1 (tree τ d x b l) (tree τ (L-d) (a-x) b r)
  | test s t _ q l r =>
    node s t ((tree τ L a s l).remap 0 (scale q)) ((tree τ L a s r).remap 0 (scale (1-q)))

def InRange (L a : Nat) (p : Script) (T : Tr Lf) : Prop :=
  ∀ z ∈ T.leaves, ∀ t, (bounds L a t p).1 ≤ z.c t ∧ z.c t ≤ (bounds L a t p).2

theorem at_use {L a b : Nat} {T : Tr Lf} (g : Good L a b T) : InRange L a use T := by
  intro z hz t
  have h := g.path z hz
  have h1 := h.rate (t:=0) (u:=t) (Nat.zero_le t)
  have h2 := h.zero
  have h3 := h.top t
  simp only [bounds]
  rcases Nat.le_total t L with le|le
  · have := h.rate le
    have := h.tot L (Nat.le_refl _)
    omega
  · have := h.tot t le
    omega

theorem pin_good {d e x y b : Nat} {A B : Tr Lf}
    (u : Good d x b A) (v : Good e y b B) : Good (d+e) (x+y) b (join d 1 A B) := by
  refine ⟨wf_join 1 A B u.path v.path u.wf v.wf, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨i,hi,j,hj,rfl⟩ := leaves_join d 1 A B z hz
    exact path_glue (u.path i hi) (v.path j hj)
  · rw [mass_join,u.unit,v.unit,Rat.one_mul,Rat.one_mul]
  · intro z hz
    obtain ⟨i,hi,j,hj,rfl⟩ := leaves_join d 1 A B z hz
    simp only [glue,Rat.one_mul]
    exact Rat.mul_pos (u.pos i hi) (v.pos j hj)

theorem scaled {L a s : Nat} {T : Tr Lf} (u : Good L a s T) (q : Rat) :
    (T.remap 0 (scale q)).Wf Lf.c L s :=
  wf_remap (b:=s) (Nat.le_refl L) (fun _ _ _ => Nat.le_refl _) (fun _ _ _ _ h => h) u.wf

theorem test_good {L a s b t c : Nat} {q : Rat} {A B : Tr Lf}
    (u : Good L a s A) (v : Good L a s B)
    (s1 : 1 ≤ s) (sb : s ≤ b) (tl : t ≤ L) (q0 : 0 < q) (q1 : q < 1)
    (lo : ∀ x ∈ A.leaves, x.c t ≤ c) (hi : ∀ y ∈ B.leaves, c+s ≤ y.c t) :
    Good L a b (node s t (A.remap 0 (scale q)) (B.remap 0 (scale (1-q)))) := by
  refine ⟨⟨s1,sb,tl,scaled u q,scaled v (1-q),?_⟩,?_,?_,?_⟩
  · intro x hx y hy
    rw [leaves_remap, List.mem_map] at hx hy
    obtain ⟨i,h,rfl⟩ := hx
    obtain ⟨j,k,rfl⟩ := hy
    exact Nat.le_trans (Nat.add_le_add_right (lo i h) _) (hi j k)
  · intro z hz
    simp only [Tr.leaves,leaves_remap,List.mem_append,List.mem_map] at hz
    rcases hz with ⟨i,h,rfl⟩|⟨i,h,rfl⟩
    · exact u.path i h
    · exact v.path i h
  · rw [mass,mass_remap 0 (scale q) q (fun _ => rfl),
        mass_remap 0 (scale (1-q)) (1-q) (fun _ => rfl),u.unit,v.unit]
    grind
  · intro z hz
    simp only [Tr.leaves,leaves_remap,List.mem_append,List.mem_map] at hz
    rcases hz with ⟨i,h,rfl⟩|⟨i,h,rfl⟩
    · exact Rat.mul_pos q0 (u.pos i h)
    · exact Rat.mul_pos (by grind : 0 < 1-q) (v.pos i h)

/-- Soundness of local corridor checks for any table of legal child trees. -/
theorem sound {τ : Table} (ready : ∀ L a b, a ≤ L → Good L a b (τ L a b))
    {L a b : Nat} {p : Script} (ok : check L a b p = true) :
    Good L a b (tree τ L a b p) ∧ InRange L a p (tree τ L a b p) := by
  induction p generalizing L a b with
  | use =>
    simp only [check,decide_eq_true_eq] at ok
    exact ⟨ready L a b ok,at_use (ready L a b ok)⟩
  | pin d x l r ih jh =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨_,dl,xa⟩,hl⟩,hr⟩ := ok
    obtain ⟨u,il⟩ := ih hl
    obtain ⟨v,ir⟩ := jh hr
    rw [tree]
    constructor
    · have h := pin_good u v
      rw [Nat.add_sub_of_le (Nat.le_of_lt dl),Nat.add_sub_of_le xa] at h
      exact h
    · intro z hz t
      obtain ⟨i,hi,j,hj,rfl⟩ := leaves_join d 1 _ _ z hz
      have A := il i hi t
      have B := ir j hj (t-d)
      simp only [bounds,glue]
      exact ⟨Nat.add_le_add A.1 B.1,Nat.add_le_add A.2 B.2⟩
  | test s t c q l r ih jh =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨s1,sb,tl,q0,q1,lo,hi⟩,hl⟩,hr⟩ := ok
    obtain ⟨u,il⟩ := ih hl
    obtain ⟨v,ir⟩ := jh hr
    rw [tree]
    constructor
    · exact test_good u v s1 sb tl q0 q1 (fun i h => Nat.le_trans (il i h t).2 lo)
        (fun j h => Nat.le_trans hi (ir j h t).1)
    · intro z hz w
      simp only [Tr.leaves,leaves_remap,List.mem_append,List.mem_map] at hz
      rcases hz with ⟨i,h,rfl⟩|⟨i,h,rfl⟩
      · have := il i h w
        simp only [bounds,scale]
        omega
      · have := ir i h w
        simp only [bounds,scale]
        omega

open EH25.Opt Erdos838.Core EH25.Opt.Log

/-- Proposed entropy of the blocks before stage j, using only smaller records
and the branch weights. A pin incurs no decision cost. -/
def predicted (τ : Table) (L a b j : Nat) : Script → Seq
  | use => E j (τ L a b)
  | pin d x l r => fun n =>
      predicted τ d x b j l n + predicted τ (L-d) (a-x) b j r n
  | test s _ _ q l r => fun n =>
      if j < s then q * predicted τ L a s j l n + (1-q) * predicted τ L a s j r n +
        atom n q + atom n (1-q)
      else 0

/-- Open target for entropy transfer, using the same asymptotic equality as
GraphEnt. The checker above establishes only the geometric input. -/
def EntropyLaw : Prop :=
  ∀ {τ : Table}, (∀ L a b, a ≤ L → Good L a b (τ L a b)) →
    ∀ {L a b : Nat} {p : Script}, check L a b p = true →
      ∀ j, Same (E j (tree τ L a b p)) (predicted τ L a b j p)

end EH838Upper.Corridor
