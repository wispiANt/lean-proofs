module

public import EH26.ProductKraft
public import EH26.PruneBound

/-! Clearing denominators and accounting in slope order. A stock has an
entry label for each copy. Its order is irrelevant to all weighted totals. -/

@[expose] public section
namespace EH26.Geo.Words
open Erdos838.Core EH25.Opt EH25.Geo

structure Stock (u : Menu) (p : EH25.Opt.Point) (R : Rat) (is : List Nat) : Prop where
  support : is ⊆ u.d.entries
  sum : ∀ F : Nat → Rat, total is F = R * weighted u.d.entries p.w F

private theorem denominator (x : Rat) (hx : 0 ≤ x) :
    (x.num.toNat:Rat) = (x.den:Rat)*x := by
  have hz := Rat.num_nonneg.mpr hx
  have e := Rat.divInt_eq_div x.num x.den
  rw [Rat.num_divInt_den,Rat.intCast_natCast,← Int.toNat_of_nonneg hz,Rat.intCast_natCast] at e
  have hp := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero x.den_nz)
  have t := Rat.div_mul_cancel (a:=(x.num.toNat:Rat)) (Rat.ne_of_gt hp)
  rw [← e] at t
  exact t.symm.trans (Rat.mul_comm _ _)

private theorem fill (is : List Nat) (w : Nat → Rat) (h : ∀ i ∈ is, 0 ≤ w i) :
    ∃ s : Nat, 0 < s ∧ ∀ d : Nat, ∃ xs : List Nat, xs ⊆ is ∧
      ∀ F : Nat → Rat, total xs F = (d:Rat)*s*weighted is w F := by
  induction is with
  | nil =>
    exact ⟨1,by decide,fun _ => ⟨[],by simp,fun _ => by rw [weighted,total,total,Rat.mul_zero]⟩⟩
  | cons i is ih =>
    obtain ⟨s,ps,c⟩ := ih (fun a ha => h a (by simp [ha]))
    let x := w i
    have e := denominator x (h i (by simp))
    refine ⟨s*x.den,Nat.mul_pos ps (Nat.pos_of_ne_zero x.den_nz),fun d => ?_⟩
    obtain ⟨ys,y,t⟩ := c (d*x.den)
    let n := d*s*x.num.toNat
    refine ⟨List.replicate n i ++ ys,?_,fun F => ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with m|m
      · rw [List.eq_of_mem_replicate m]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (y m)
    · have r : total (List.replicate n i) F = (n:Rat)*F i := by
        rw [total_eq _ _ (fun _ => F i) (fun j hj => congrArg F (List.eq_of_mem_replicate hj)),
          total_const,List.length_replicate]
      rw [total_append,r,t,weighted,weighted,total]
      simp only [n,Rat.natCast_mul,e]
      unfold x
      grind

variable {u : Menu} {p : EH25.Opt.Point} {R B : Rat} {is : List Nat}
  {i : Nat → Nat} {c : Nat}

theorem stocks (hp : u.Domain p) :
    ∃ s : Nat, 0 < s ∧ ∀ d : Nat, ∃ is, Stock u p ((d:Rat)*s) is := by
  obtain ⟨s,h,v⟩ := fill _ _ hp.1.1
  refine ⟨s,h,fun d => ?_⟩
  obtain ⟨xs,a,b⟩ := v d
  exact ⟨xs,a,b⟩

def OrderedStock (u : Menu) (p : EH25.Opt.Point) (R : Rat) (c : Nat) (i : Nat → Nat) :=
  Stock u p R ((List.range c).map i)

theorem Stock.permute (st : Stock u p R is) (e : ((List.range c).map i).Perm is) :
    OrderedStock u p R c i :=
  ⟨fun _ m => st.support (e.subset m),fun f => (Cutting.total_perm _ e).trans (st.sum f)⟩

namespace OrderedStock
variable (st : OrderedStock u p R c i)
include st

theorem mem (r : Nat) (hr : r ∈ List.range c) : i r ∈ u.d.entries :=
  Stock.support st (List.mem_map_of_mem hr)

theorem sum (F : Nat → Rat) :
    total (List.range c) (fun r => F (i r)) = R * weighted u.d.entries p.w F := by
  rw [← Stock.sum st,← total_map _ F,List.map_map,total_map]
  rfl

theorem length (hp : u.Domain p) (pr : 0 < R) : (c:Rat) ≤ R := by
  have g := st.sum (fun _ => 1)
  simp only [total_const,List.length_range,weighted,Rat.mul_one] at g
  have := Rat.mul_le_mul_of_nonneg_left hp.1.2.1 (Rat.le_of_lt pr)
  grind

theorem expected_total (hu : u.Regular B) (hp : u.Domain p)
    (j : Nat) {n : Nat} (hn : 0 < n) :
    total (List.range c) (fun r => weighted (alphabet u) (data u p i r)
      (info (alphabet u) (data u p i) (obs u i j) n r)) =
      R*u.d.charge (atom n) p j*norm n := by
  rw [total_eq _ _ (fun r => u.d.suffixH (atom n) p j (i r)*norm n)
    (fun r hr => expected hu hp st.mem _ hr j hn),total_right,
    st.sum (u.d.suffixH (atom n) p j)]
  rfl

end OrderedStock

def varianceRate (u : Menu) (p : EH25.Opt.Point) :=
  weighted u.d.entries p.w (magnitude (alphabet u) (inputs u p))

theorem OrderedStock.rate (st : OrderedStock u p R c i) :
    total (List.range c) (magnitude (alphabet u) (data u p i)) = R*varianceRate u p :=
  st.sum (magnitude (alphabet u) (inputs u p))

theorem charge_pos (hu : u.Regular B) (hp : u.Domain p) {n : Nat} (hn : 0 < n) (j : Nat) :
    0 ≤ u.d.charge (atom n) p j :=
  total_nonneg _ _ fun i hi => Rat.mul_nonneg (hp.1.1 i hi) (Prune.suffix_nonneg hu hp hn j i hi)

end EH26.Geo.Words
