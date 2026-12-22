module

public import EH26.SpliceJoin

/-! Four rooted chains give one convex subset and two independent choices
from the directional decoder lists. This proves the bridge count,
following the comparison in HHKK Proposition 2 and Davis Theorem 1. -/

@[expose] public section
namespace EH26.Splice
open EH26.Geo Erdos838.Geometry EH25.Geo.Cutting Classical

variable {xs a b : List Point} {p q : Point} {d : Dir}

noncomputable def inputs (a b : List Point) (p q : Point) (d : Dir) :=
  pairs Prod.mk ((chains a d).filter fun l => decide (first l = p))
    ((chains b d).filter fun r => decide (last r = q))

theorem inputs_nd (o : Ordered (a++b)) (p q : Point) (d : Dir) :
    (inputs a b p q d).Nodup :=
  pair_nd ((chains_nd (List.pairwise_append.mp o).1 d).filter _)
    ((chains_nd (List.pairwise_append.mp o).2.1 d).filter _)

theorem inputs_size (a b : List Point) (p q : Point) (d : Dir) :
    (inputs a b p q d).length = rooted a first d p * rooted b last d q :=
  length_pairs ..

theorem join_input (h : Valid xs) (ab : (a++b).Sublist xs)
    {i} (m : i ∈ inputs a b p q d) :
    ∃ c, c.Sublist xs ∧ Boundary d p q c ∧ i ∈ decode xs a b d c := by
  rcases i with ⟨L,R⟩
  obtain ⟨l,r⟩ := pair_iff.mp m
  obtain ⟨le,f⟩ := List.mem_filter.mp l
  obtain ⟨ri,e⟩ := List.mem_filter.mp r
  rw [← of_decide_eq_true f,← of_decide_eq_true e]
  exact join_pair h ab le ri

noncomputable def candidates (xs a b : List Point) (p q : Point) (c : List Point) :=
  pairs Prod.mk (decode xs a b .cup (readSide .cup p q c))
    (decode xs a b .cap (readSide .cap p q c))

theorem bridge_count (h : Valid xs) (ab : (a++b).Sublist xs)
    {s : Nat} (g : ClosePairs (heights xs .cup) (heights xs .cap) s (a++b))
    (p q : Point) :
    (inputs a b p q .cup).length * (inputs a b p q .cap).length ≤
      convexCount xs * (cost xs * 2^(2*s)) := by
  have o := (h.sub ab).order
  rw [← length_pairs Prod.mk]
  apply Nat.le_trans _ (union_bound (candidates xs a b p q) (xs:=convex xs) ?_)
  · apply cover (pair_nd (inputs_nd o p q .cup) (inputs_nd o p q .cap))
    rintro ⟨i,j⟩ m
    obtain ⟨u,v⟩ := pair_iff.mp m
    obtain ⟨l,sl,bl,il⟩ := join_input h ab u
    obtain ⟨r,sr,br,jr⟩ := join_input h ab v
    obtain ⟨c,mc,left,right⟩ := boundary_union h.order sl sr bl br
    refine List.mem_flatMap.mpr ⟨c,mc,?_⟩
    unfold candidates
    rw [left,right]
    exact mem_pairs Prod.mk il jr
  · intro c _
    unfold candidates cost
    rw [length_pairs,Nat.two_mul,Nat.pow_add,Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul (decode_bound h ab g _ _) (decode_bound h ab g _ _)

private theorem root_pos {r : List Point → Point} (hp : p ∈ a) (f : r [p] = p)
    (d : Dir) : 0 < rooted a r d p := by
  unfold rooted
  exact List.length_pos_of_mem (a:=[p]) (List.mem_filter.mpr
    ⟨mem_chains.mpr ⟨List.singleton_sublist.mpr hp,by simp,by simp [Homogeneous]⟩,
      decide_eq_true f⟩)

private theorem inputs_power (hp : p ∈ a) (hq : q ∈ b) (d : Dir) :
    2^(rank a first d p + rank b last d q) ≤ (inputs a b p q d).length := by
  rw [inputs_size,Nat.pow_add]
  exact Nat.mul_le_mul
    (Nat.log2_self_le (Nat.ne_of_gt (root_pos (r:=first) hp rfl d)))
    (Nat.log2_self_le (Nat.ne_of_gt (root_pos (r:=last) hq rfl d)))

theorem bridge_proved : Bridge := by
  intro xs h a b ab s _ g p hp q hq
  have low := Nat.mul_le_mul (inputs_power hp hq .cup) (inputs_power hp hq .cap)
  rw [← Nat.pow_add] at low
  have le := log_large (Nat.le_trans low (bridge_count h ab g p q))
  have up := log_product (convexCount xs) (cost xs * 2^(2*s))
  have shift := log_product (cost xs) (2^(2*s))
  rw [Nat.log2_two_pow] at shift
  unfold bill
  omega

theorem local_proved : Local := local_of_bridge bridge_proved

end EH26.Splice
