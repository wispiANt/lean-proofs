module

public import EH26.GeoRealHull

/-! Rational Cauchy sequences from the planar model. -/

@[expose] public section
noncomputable section
namespace EH26.Sweep.Scalar.Field.Uni
open EH26.Geo.RealPlane
open scoped Classical

structure Seq where
  val : Nat → Rat
  ok : Cauchy val

namespace Seq

instance : CoeFun Seq (fun _ => Nat → Rat) := ⟨Seq.val⟩
def const (r : Rat) : Seq := ⟨fun _ => r,Cauchy.const _⟩
def add (a b : Seq) : Seq := ⟨fun n => a n + b n,a.ok.add b.ok⟩
def neg (a : Seq) : Seq := ⟨fun n => -a n,a.ok.neg⟩

theorem half {e : Rat} (he : 0 < e) : 0 < e/2 ∧ e/2 + e/2 = e := by
  have := Rat.div_mul_cancel (a:=e) (show (2:Rat) ≠ 0 by decide)
  grind

theorem mul_ok (a b : Seq) : Cauchy (fun n => a n * b n) := by
  obtain ⟨M,m,N,f⟩ := a.ok.bound
  obtain ⟨L,l,K,g⟩ := b.ok.bound
  intro e he
  let d := e/(M+L)
  have den : 0 < M+L := by grind
  have pos : 0 < d := (Rat.lt_div_iff den).mpr (by grind)
  have t : d*(M+L) = e := Rat.div_mul_cancel (by grind)
  obtain ⟨U,u⟩ := a.ok d pos
  obtain ⟨V,v⟩ := b.ok d pos
  refine ⟨N+K+U+V,fun i hi j hj => ?_⟩
  have ai := f i (by omega)
  have bj := g j (by omega)
  have ab := u i (by omega) j (by omega)
  have ba := u j (by omega) i (by omega)
  have cd := v i (by omega) j (by omega)
  have dc := v j (by omega) i (by omega)
  have := small_product m ai.1 ai.2 (show -d < b i - b j by grind) cd
  have := small_product l bj.1 bj.2 (show -d < a i - a j by grind) ab
  grind

def mul (a b : Seq) : Seq := ⟨fun n => a n * b n,mul_ok a b⟩

def Less (a b : Seq) := Pos (fun n => b n - a n)
def Same (a b : Seq) := ¬Less a b ∧ ¬Less b a

variable {a b c d : Seq}
theorem irrefl (a : Seq) : ¬Less a a := by
  intro h; obtain ⟨n,t⟩ := h.strict.some; grind

theorem trans (h : Less a b) (k : Less b c) : Less a c := by
  have e : (fun n => c n - a n) = (fun n => b n - a n + (c n - b n)) := by funext n; grind
  unfold Less; rw [e]; exact Pos.add h k

theorem small (h : ¬Less a b) {e : Rat} (he : 0 < e) :
    Eventually (fun n => b n - a n < e) := by
  obtain ⟨d,t⟩ := half he
  obtain ⟨N,u⟩ := (b.ok.sub a.ok) _ d
  refine ⟨N,fun i hi => ?_⟩
  apply Classical.byContradiction
  intro k
  apply h
  refine ⟨_,d,N,fun j hj => ?_⟩
  have := u i hi j hj
  grind

theorem cotrans (h : Less a c) (b : Seq) : Less a b ∨ Less b c := by
  obtain ⟨e,he,t⟩ := h
  obtain ⟨d,u⟩ := half he
  by_cases k : Less a b
  · exact .inl k
  · right; exact ⟨_,d,(t.and (small k d)).mono (fun n z => by grind)⟩

theorem same_trans (h : Same a b) (k : Same b c) : Same a c :=
  ⟨fun t => (cotrans t b).elim h.1 k.1,fun t => (cotrans t b).elim k.2 h.2⟩

def equiv : Setoid Seq where
  r := Same
  iseqv := ⟨fun x => ⟨irrefl x,irrefl x⟩,fun h => ⟨h.2,h.1⟩,same_trans⟩

theorem less_congr (h : Same a b) (k : Same c d) : Less a c ↔ Less b d := by
  constructor
  · intro t; exact (cotrans ((cotrans t b).resolve_left h.1) d).resolve_right k.2
  · intro t; exact (cotrans ((cotrans t a).resolve_left h.2) c).resolve_right k.1

theorem same_of_event (h : Eventually (fun n => a n = b n)) : Same a b := by
  constructor <;> intro t <;> obtain ⟨n,e,w⟩ := (h.and (Pos.strict t)).some <;> grind

theorem add_lt (a b c : Seq) : Less (add a c) (add b c) ↔ Less a b := by
  unfold Less
  have k : (fun n => add b c n - add a c n) = (fun n => b n - a n) := by
    funext n; simp only [add]; grind
  rw [k]

theorem add_comm (a b : Seq) : add a b = add b a := by
  have h : ∀ a b : Seq, (∀ n, a n = b n) → a = b := by
    rintro ⟨a,u⟩ ⟨b,v⟩ h; simp only [mk.injEq]; exact funext h
  apply h; intro; exact Rat.add_comm _ _

theorem add_congr (h : Same a b) (k : Same c d) : Same (add a c) (add b d) := by
  apply same_trans (b:=add b c)
  · unfold Same; rw [add_lt,add_lt]; exact h
  · rw [add_comm b c,add_comm b d]; unfold Same; rw [add_lt,add_lt]; exact k

theorem neg_congr (h : Same a b) : Same (neg a) (neg b) := by
  have w (a b : Seq) : Less (neg a) (neg b) ↔ Less b a := by
    unfold Less
    rw [show (fun n => neg b n - neg a n) = (fun n => a n - b n) by
      funext n; simp only [neg]; grind]
  unfold Same; rw [w,w]; exact ⟨h.2,h.1⟩

theorem mul_not_lt (h : Same a b) (c : Seq) : ¬Less (mul a c) (mul b c) := by
  rintro ⟨e,he,t⟩
  obtain ⟨M,m,f⟩ := c.ok.bound
  let d := e/M
  have pos : 0 < d := (Rat.lt_div_iff m).mpr (by grind)
  have w : d*M = e := Rat.div_mul_cancel (by grind)
  obtain ⟨n,u,v,i,j⟩ := (t.and (f.and ((small h.1 pos).and (small h.2 pos)))).some
  have := small_product m v.1 v.2 (show -d < b n - a n by grind) i
  simp only [mul] at u; grind

theorem mul_congr (h : Same a b) (k : Same c d) : Same (mul a c) (mul b d) := by
  have one {a b : Seq} (h : Same a b) (c : Seq) : Same (mul a c) (mul b c) :=
    ⟨mul_not_lt h c,mul_not_lt ⟨h.2,h.1⟩ c⟩
  have comm (a b : Seq) : Same (mul a b) (mul b a) :=
    same_of_event ⟨0,fun _ _ => Rat.mul_comm _ _⟩
  exact same_trans (one h c) (same_trans (comm b c) (same_trans (one k b) (comm d b)))

theorem inv_ok (a : Seq) (h : Pos a.val) : Cauchy (fun n => (a n)⁻¹) := by
  obtain ⟨d,hd,N,t⟩ := h
  intro e he
  obtain ⟨K,k⟩ := a.ok _ (Rat.mul_pos (Rat.mul_pos he hd) hd)
  refine ⟨N+K,fun i hi j hj => ?_⟩
  have u := t i (by omega)
  have v := t j (by omega)
  have m : 0 < a i := by grind
  have l : 0 < a j := by grind
  have ui := Rat.mul_inv_cancel (a i) (by grind)
  have vj := Rat.mul_inv_cancel (a j) (by grind)
  have w := k j (by omega) i (by omega)
  have r := Rat.mul_le_mul_of_nonneg_left u (Rat.le_of_lt he)
  have s := Rat.mul_le_mul_of_nonneg_right r (Rat.le_of_lt hd)
  have q := Rat.mul_le_mul_of_nonneg_left v (Rat.le_of_lt (Rat.mul_pos he m))
  apply (Rat.mul_lt_mul_right m).mp
  apply (Rat.mul_lt_mul_right l).mp
  rw [show ((a i)⁻¹ - (a j)⁻¹) * a i * a j = a j - a i by grind]
  grind

end Seq
end EH26.Sweep.Scalar.Field.Uni
