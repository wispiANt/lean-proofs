module

public import LowGridColumns

@[expose] public section

namespace AllColours.Bounded.Grid
open Pack
set_option maxHeartbeats 1200000

structure Totals where
  u : ℕ
  x : ℕ
  m : ℕ

variable (G : Grid)

def before : ℕ → Totals
  | 0 => ⟨0,0,0⟩
  | i+1 =>
    let p := before i
    ⟨p.u + G.o i * G.hi i,p.x + G.x i * G.hi i,p.m + G.lo i⟩

def column (j : ℕ) : Col :=
  let p := G.before j
  let d := p.u+p.x*G.terminal j
  ⟨d,d+G.cost j j*G.hi j,p.m,p.m+G.hi j,G.terminal j,1⟩

def columns (j : ℕ) : ℕ → Col
  | 0 => ⟨0,0,0,0,0,0⟩
  | l+1 => (G.column j).prepend (columns (j+1) l)

/-- The two choices correspond to including or excluding the
initial endpoint. Each has two tests, one per final endpoint choice. -/
def omitStart (i : ℕ) : Coeff :=
  let p := G.before (i+1)
  ⟨G.room i,p.u,p.x,G.room i*p.m⟩

def takeStart (i : ℕ) : Coeff :=
  let p := G.before i
  ⟨G.room i,p.u+G.room i*G.hi i,p.x,G.room i*(G.before (i+1)).m⟩

def fastRow (i : ℕ) : Bool :=
  let cols := G.columns (i+1) (G.n-(i+1))
  decide (G.lo i ≤ G.hi i) && decide (G.late i ≤ G.suffix i) &&
  decide (i+1 < G.n → G.suffix (i+1) ≤ G.suffix i) &&
  decide (G.cost i i + G.suffix i ≤ G.cap) &&
  (G.column i).small && (G.omitStart i).small && (G.takeStart i).small &&
  (G.omitStart i).check cols && (G.takeStart i).check cols

def fastCheck := (List.range G.n).all G.fastRow

private lemma clipped {x y a b c d : ℕ}
    (h1 : x ≤ y) (h2 : x+c ≤ y+d) (h3 : x+a ≤ y+b) (h4 : x+a+c ≤ y+b+d) :
    x+(a-b)+(c-d) ≤ y := by omega

variable {G} {i j u x m : ℕ}

lemma slot (hu : (G.before j).u = (G.before (i+1)).u + u)
    (hx : (G.before j).x = (G.before (i+1)).x + x)
    (hm : (G.before j).m = (G.before (i+1)).m + m)
    (a : (G.omitStart i).holds (G.column j))
    (b : (G.takeStart i).holds (G.column j)) :
    u+x*G.terminal j + G.endpoint i j i + G.endpoint i j j ≤ G.room i*m := by
  simp only [Coeff.holds,omitStart,takeStart,column,hu,hx,hm,before,cost] at a b
  simp only [endpoint,cost,Nat.sub_mul]
  apply clipped
  · linarith only [a.1]
  · linarith only [a.2]
  · linarith only [b.1]
  · linarith only [b.2]

lemma scan_of_columns (l : ℕ) (ha : (G.omitStart i).small) (hb : (G.takeStart i).small)
    (hc : ∀ k < G.n, (G.column k).small) (hj : j+l ≤ G.n)
    (hu : (G.before j).u = (G.before (i+1)).u + u)
    (hx : (G.before j).x = (G.before (i+1)).x + x)
    (hm : (G.before j).m = (G.before (i+1)).m + m)
    (a : (G.omitStart i).check (G.columns j l))
    (b : (G.takeStart i).check (G.columns j l)) : G.scan i j u x m l := by
  induction l generalizing j u x m with
  | zero => rfl
  | succ l ih =>
    rw [columns] at a b
    have h := hc j (by omega)
    obtain ⟨ha',a⟩ := Pack.split ha h a
    obtain ⟨hb',b⟩ := Pack.split hb h b
    rw [scan,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨slot hu hx hm ha' hb',ih (by omega) ?_ ?_ ?_ a b⟩
    all_goals simp only [before,hu,hx,hm,Nat.add_assoc]

theorem fast_ok (G : Grid) (ok : G.fastCheck) : G.check := by
  simp only [fastCheck,List.all_eq_true,List.mem_range,fastRow,Bool.and_eq_true] at ok
  simp only [check,List.all_eq_true,List.mem_range,row,Bool.and_eq_true]
  intro i hi
  obtain ⟨⟨⟨⟨⟨pre,_⟩,ha⟩,hb⟩,a⟩,b⟩ := ok i hi
  exact ⟨pre,scan_of_columns _ ha hb (fun j hj => (ok j hj).1.1.1.1.2)
    (by omega) rfl rfl rfl a b⟩

end AllColours.Bounded.Grid
