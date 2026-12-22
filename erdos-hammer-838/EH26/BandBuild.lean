module

public import EH26.BandSizes
public import EH26.ExtractIntervals

/-! Produce the finite band certificate from a configuration attaining
the dyadic minimum. All counts refer to the unrestricted configuration. -/

@[expose] public section
namespace EH26.Band
open Erdos838.Geometry Erdos838.Core EH25.Geo.Cutting Geo Alt Splice
open EH25.Opt (mBase)

theorem Grid.summed (G : Grid) (v : Point) :
    total (List.range G.q) (fun i => ((G.charge v i true + G.charge v i false : Nat):Rat)) =
    (G.p.top:Rat) + (G.q:Rat)*(2*G.w) := by
  let t := fun i => (G.time i:Rat)
  have eq (i : Nat) : ((G.charge v i true + G.charge v i false : Nat):Rat) =
      Extract.increment t i + 2*G.w := by
    have h := congrArg (fun n : Nat => (n:Rat)) (G.combined v i)
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at h
    unfold Extract.increment t
    rw [Rat.natCast_add]
    grind
  simp only [eq,total_add,total_const,List.length_range]
  rw [List.range_eq_range', Extract.telescope, Nat.zero_add]
  unfold t
  rw [G.time_zero, G.time_end]
  simp; grind

variable {xs ys : List Point} {d : Nat}

theorem directional (xs : List Point) (s : Dir) : Bounded (heights xs s) (count xs s).log2 := by
  intro v t
  apply log_mono
  unfold ends Geo.count
  exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq (List.length_map ..))

theorem combined (h : Valid xs) (pos : 0 < xs.length) :
    (count xs .cup).log2 + (count xs .cap).log2 ≤ (cost xs).log2 := by
  apply log_large
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (Nat.log2_self_le (Nat.ne_of_gt (Nat.lt_of_lt_of_le pos
    (count_lower h.order .cup)))) (Nat.log2_self_le (Nat.ne_of_gt
      (Nat.lt_of_lt_of_le pos (count_lower h.order .cap))))

noncomputable def path (h : Valid xs) (pos : 0 < xs.length) : Path where
  X := heights xs .cap
  Y v t := (count xs .cup).log2 - heights xs .cup v (-t)
  mx := heights_mono h .cap
  my _ _ _ le := Nat.sub_le_sub_left (heights_mono h .cup _ _ _ (by grind)) _
  top := (cost xs).log2 + 1
  bound v t := by
    have := directional xs .cap v t
    have := combined h pos
    omega

theorem placed (h : Valid xs) (pos : 0 < xs.length) (G : Grid) (eg : G.p = path h pos)
    (sub : ys.Sublist xs) (same : G.Same ys)
    (dist : ∀ u ∈ ys, ∀ v ∈ ys, u.x < v.x → G.w ≤ gap xs u v) :
    G.Placed ys (gap xs) := by
  refine ⟨same,dist,?_⟩
  intro u hu v hv lt
  have c := rise h (sub.subset hu) (sub.subset hv) lt .cap
  have b := rise h (sub.subset hu) (sub.subset hv) lt .cup
  have t := directional xs .cup v (slope u v)
  rw [eg]
  simp only [path,gap,gain,height,val,show - -slope u v = slope u v by grind] at *
  omega

theorem from_minimizer (k : Nat) (hd : threshold (mBase k) ≤ d) (h : Valid xs)
    (len : xs.length = 2^d) (cost_eq : cost xs = g (2^d)) :
    ∃ F : Frame k d, F.pts.Sublist xs ∧ F.gap = gap xs ∧ F.width = d/(2*mBase k) ∧
      F.q = ((g (2^d)).log2 + 1) / (2*(mBase k)^3*F.width) + 1 := by
  have hm : 256 ≤ mBase k := Nat.le_max_left ..
  have pos : 0 < xs.length := by rw [len]; exact Nat.pow_pos (by decide)
  have b : (cost xs).log2 ≤ d^2 + 3*d := by rw [cost_eq]; exact log_power d
  obtain ⟨pw,bw,_⟩ := width_bounds hm hd
  let G : Grid := ⟨path h pos,d/(2*mBase k),mBase k,pw,by omega⟩
  have top : G.p.top = (g (2^d)).log2+1 := by change (cost xs).log2+1 = _; rw [cost_eq]
  have sm : G.q*mBase k*mBase k ≤ 2*d :=
    small G hm hd (Nat.succ_le_succ b) rfl
  obtain ⟨ys,sy,cy,light⟩ := Band.thin h b (w:=G.w)
    (Nat.le_trans (Nat.div_le_self ..) (by omega)) pos
  have py : 0 < ys.length := by
    by_cases e : ys.length = 0
    · rw [e,Nat.mul_zero] at cy; omega
    omega
  obtain ⟨zs,sz,cz,same⟩ := G.common ys py
  have pz : 0 < zs.length := by
    by_cases e : zs.length = 0
    · rw [e,Nat.mul_zero] at cz; omega
    omega
  obtain ⟨v,hv⟩ := List.exists_mem_of_length_pos pz
  have sub := sz.trans sy
  have P := placed h pos G rfl sub same (fun u hu z hz lt =>
    Band.apart (light z (sz.subset hz)) (Nat.le_trans (Nat.div_le_self ..) (by omega))
      (sz.subset hu) lt)
  have up : zs.length.log2 ≤ d := by
    have a := log_mono sub.length_le
    rwa [len,Nat.log2_two_pow] at a
  rw [len] at cy
  have large := kept hm hd sm (w:=G.w) rfl cy (z:=zs.length) cz
  have light' (z) (hz : z ∈ zs) (j : Nat) : (earlier zs (gap xs) z j).length ≤ 2^j :=
    Nat.le_trans (List.Sublist.length_le (List.Sublist.filter _ sz))
      (Band.sparse (light z (sz.subset hz)) j)
  have sum : total (List.range G.q) (fun i => ((G.charge v i true + G.charge v i false : Nat):Rat)) ≤
      ((g (2^d)).log2:Rat) + 1 + (G.q:Rat)*((d:Rat)/mBase k+4) := by
    rw [G.summed,top,Rat.natCast_add,Rat.natCast_ofNat]
    have a : 2*(G.w:Rat) ≤ (d:Rat)/mBase k := by
      have pm : 0 < (mBase k:Rat) := Rat.natCast_pos.mpr (by omega)
      apply Rat.le_of_mul_le_mul_right _ pm
      rw [Rat.div_mul_cancel (Rat.ne_of_gt pm)]
      have e := Rat.natCast_le_natCast.mpr bw
      rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at e
      change 2*(mBase k:Rat)*G.w ≤ d at e
      grind
    have := Rat.mul_le_mul_of_nonneg_left a (Rat.natCast_nonneg (a:=G.q))
    have := Rat.natCast_nonneg (a:=G.q)
    grind
  refine ⟨⟨zs,h.sub sub,up,large,G.q,Nat.succ_pos _,sm,G.edge,G.symm,
    fun u _ z _ _ => Nat.lt_of_le_of_lt (Nat.min_le_left ..) (G.inside u _),
    P.slopes,gap xs,light',G.w,pw,P.apart,G.charge v,fun i _ => G.localBound v i,
    fun i _ => P.runs hv i,sum⟩,sub,rfl,rfl,?_⟩
  change G.p.top / G.stride + 1 = ((g (2^d)).log2+1) / G.stride + 1
  rw [top]

end EH26.Band
