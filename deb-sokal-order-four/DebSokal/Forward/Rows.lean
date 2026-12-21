module

public import DebSokal.Certificate.Action
public import DebSokal.OrderFour.Seed

/-!
# Reducing four forward rows

Apply the forward update at offsets `y`, `y + t` and `y + 2*t`. Subtract earlier rows to
express the determinant using the product vector and three explicit combinations of
shifted root vectors.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four
open Three (Vec S T)

def stepF (n : ℕ) (y : ℝ) (f : Vec) : Vec := f + T n f + y • S f

namespace Forward
def first (X : Frame) (b : ℝ) : Vec := b • X 4 + X 5

def second (X : Frame) (b t : ℝ) : Vec :=
  (1+t) • X 4 + (b*(b+t)) • X 8 + (2*b+1+t) • X 9 + (2:ℝ) • X 10

def third (X : Frame) (b t : ℝ) : Vec :=
  (-2*(1+t)) • X 4 + ((1+t)*(4*b+1+2*t)) • X 8 + (4*(1+t)) • X 9 +
  (b*(b+t)*(b+2*t)) • X 12 + (b*(b+t)+(2*b+1+t)*(b+1+2*t)) • X 13 +
  (2*(2*b+1+t)+2*(b+2+2*t)) • X 14 + (6:ℝ) • X 15

variable (l : List ℝ) (y t : ℝ)
lemma x0 : frame l 0 = G l 0 := by funext k; norm_num [frame,S,sub_sub]
lemma x4 : frame l 4 = S (G l 0) := by funext k; norm_num [frame,S,sub_sub]
lemma x5 : frame l 5 = S (G l 1) := by funext k; norm_num [frame,S,sub_sub]
lemma x8 : frame l 8 = S (S (G l 0)) := by funext k; norm_num [frame,S,sub_sub]
lemma x9 : frame l 9 = S (S (G l 1)) := by funext k; norm_num [frame,S,sub_sub]
lemma x10 : frame l 10 = S (S (G l 2)) := by funext k; norm_num [frame,S,sub_sub]
lemma x12 : frame l 12 = S (S (S (G l 0))) := by funext k; norm_num [frame,S,sub_sub]
lemma x13 : frame l 13 = S (S (S (G l 1))) := by funext k; norm_num [frame,S,sub_sub]
lemma x14 : frame l 14 = S (S (S (G l 2))) := by funext k; norm_num [frame,S,sub_sub]
lemma x15 : frame l 15 = S (S (S (G l 3))) := by funext k; norm_num [frame,S,sub_sub]

lemma one : stepF l.length y (G l 0) = G l 0 + first (frame l) (1+y) := by
  rw [stepF,T_root,first,x4,x5]
  funext i
  norm_num [S]
  ring

lemma two : stepF (l.length+1) (y+t) (G l 0 + first (frame l) (1+y)) =
    G l 0 + (3:ℝ) • first (frame l) (1+y) + second (frame l) (1+y) t := by
  simp only [stepF,first,second,x4,x5,x8,x9,x10,T_add,T_mul,T_S]
  simp only [T_next,T_root]
  funext i
  norm_num [S]
  ring

lemma three : stepF (l.length+2) (y+2*t)
      (G l 0 + (3:ℝ) • first (frame l) (1+y) + second (frame l) (1+y) t) =
    G l 0 + (7:ℝ) • first (frame l) (1+y) + (6:ℝ) • second (frame l) (1+y) t +
      third (frame l) (1+y) t := by
  simp only [stepF,first,second,third,x4,x5,x8,x9,x10,x12,x13,x14,x15,T_add,T_mul,T_S]
  simp only [T_next,T_root]
  funext i
  norm_num [S]
  ring

lemma rows :
    let n := l.length
    let f := Three.seed l
    let g := stepF n y f
    let h := stepF (n+1) (y+t) g
    let w := stepF (n+2) (y+2*t) h
    det f g h w = det (frame l 0) (first (frame l) (1+y)) (second (frame l) (1+y) t)
      (third (frame l) (1+y) t) := by
  dsimp only
  rw [seed_eq,one,two,three,reduce_seed,x0]

end Forward
end DebSokal.Four
