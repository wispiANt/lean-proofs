module

public import EH26.BandPath

/-! Cut the paths at a common sequence of diagonal levels and keep
a large class with the same bin number at each cut. -/

@[expose] public section
namespace EH26.Band
open Erdos838.Geometry Geo Splice

structure Grid where
  p : Path
  w : Nat
  m : Nat
  hw : 0 < w
  hm : 0 < m

namespace Grid
variable (G : Grid)

def span := 2*G.m^3
def stride := G.span * G.w
def q := G.p.top / G.stride + 1
def time (r : Nat) := min (r * G.stride) G.p.top

theorem positive : 0 < G.stride :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos G.hm)) G.hw

theorem time_zero : G.time 0 = 0 := by simp [time]

theorem time_end : G.time G.q = G.p.top := by
  have h : G.p.top < G.q * G.stride := (Nat.div_lt_iff_lt_mul G.positive).mp (Nat.lt_succ_self _)
  exact Nat.min_eq_right (Nat.le_of_lt h)

theorem advance (r : Nat) :
    G.time r ≤ G.time (r+1) ∧ G.time (r+1) ≤ G.time r + G.stride := by
  simp only [time,Nat.succ_mul]
  omega

noncomputable def bin (v : Point) (r : Nat) := G.p.cut v (G.time r) / G.w
noncomputable def base (v : Point) (r : Nat) := G.bin v r * G.w

theorem fits (v : Point) (r : Nat) :
    G.base v r ≤ G.p.cut v (G.time r) ∧ G.p.cut v (G.time r) < G.base v r + G.w := by
  unfold base bin
  refine ⟨Nat.div_mul_le_self ..,?_⟩
  rw [← Nat.succ_mul]
  exact (Nat.div_lt_iff_lt_mul G.hw).mp (Nat.lt_succ_self _)

theorem move (v : Point) (r : Nat) :
    G.bin v r ≤ G.bin v (r+1) ∧ G.bin v (r+1) ≤ G.bin v r + G.span := by
  obtain ⟨a,b⟩ := G.advance r
  obtain ⟨c,d⟩ := G.p.step v _ _ a
  refine ⟨Nat.div_le_div_right c,?_⟩
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul G.hw).mpr
  rw [Nat.succ_mul,Nat.add_mul]
  have h := (G.fits v r).2
  unfold base at h
  unfold stride at b
  omega

noncomputable def code (v : Point) :=
  (List.range G.q).map fun i => G.bin v (i+1) - G.bin v i

theorem covered (v : Point) : G.code v ∈ words (G.span+1) G.q := by
  have w := word_mem (D:=G.span+1) (G.code v) (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    have := G.move v i
    omega)
  simpa only [code,List.length_map,List.length_range] using w

def Same (ys : List Point) :=
  ∀ u ∈ ys, ∀ v ∈ ys, ∀ r ≤ G.q, G.base u r = G.base v r

theorem agree {u v : Point} (eq : G.code u = G.code v) (r : Nat) (hr : r ≤ G.q) :
    G.bin u r = G.bin v r := by
  induction r with
  | zero =>
    have a := G.p.le u 0
    have b := G.p.le v 0
    simp [bin,G.time_zero,show G.p.cut u 0 = 0 by omega,show G.p.cut v 0 = 0 by omega]
  | succ r ih =>
    have a := G.move u r
    have b := G.move v r
    have e := List.map_inj_left.mp eq r (List.mem_range.mpr hr)
    specialize ih (by omega)
    omega

theorem common (xs : List Point) (hp : 0 < xs.length) :
    ∃ ys, ys.Sublist xs ∧ xs.length ≤ (G.span+1)^G.q*ys.length ∧ G.Same ys := by
  obtain ⟨c,_,b⟩ := frequent xs G.code (words (G.span+1) G.q) (fun v _ => G.covered v) hp
  rw [word_count] at b
  refine ⟨_,List.filter_sublist,b,?_⟩
  intro u hu v hv r hr
  have a : G.code u = c := eq_of_beq (List.mem_filter.mp hu).2
  have b' : G.code v = c := eq_of_beq (List.mem_filter.mp hv).2
  unfold base
  rw [G.agree (a.trans b'.symm) r hr]

end Grid
end EH26.Band
