module
public import KSUrectStats
public import KSUlocalOrient
public import KSUex
@[expose] public section
namespace URect
open Finset KS KSWarning KSLocal KSRandom KSScalar KSAttachment U ULocal Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [LinearOrder V]
variable {E : V → V → Prop} {P I W : Finset V} {K u t R L : ℕ} {a : Clock E P}
variable {δ ε ρ ζ c : ℝ}

omit [Fintype V] in
theorem Packet.far (h : Packet a t R L I) : Far E (span a I) L := by
  intro Y sub ne cl
  have iw (i) (hi : i ∈ I) : i ∈ span a I := mem_union_left _ hi
  have aw (i) (hi : i ∈ I) : a.activator i ∈ span a I :=
    mem_union_right _ (mem_image_of_mem _ hi)
  have iff' (i) (hi : i ∈ I) := cl _ (aw _ hi) _ (iw _ hi)
    (a.step i (Nat.zero_lt_of_lt (h.clos.1 i hi))).1
  refine le_trans (h.components (I ∩ Y) inter_subset_left ?_ ?_)
    (card_le_card inter_subset_right)
  · obtain ⟨x,hx⟩ := ne
    rcases mem_union.mp (sub hx) with xi | xa
    · exact ⟨x,mem_inter.mpr ⟨xi,hx⟩⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp xa
    exact ⟨i,mem_inter.mpr ⟨hi,(iff' i hi).mp hx⟩⟩
  intro i hi j hj d
  simp only [mem_inter,hi,hj,true_and]
  exact (iff' i hi).symm.trans (cl _ (aw _ hi) _ (iw _ hj) d.2.2)

omit [Fintype V] in
theorem Far.large (sym : rev E = E) (f : Far E W L) (hl : 0 < L) (l : 1 ≤ ρ*L) :
    (1-ρ)*W.card ≤ ((inside W E).card:ℝ) := by
  obtain ⟨_,b⟩ := color_bound E sym W L f
  have e : L*W.card ≤ L*(inside W E).card + W.card :=
    (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans b
  have g : (L:ℝ)*W.card ≤ L*((inside W E).card:ℝ) + W.card := by exact_mod_cast e
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<L by exact_mod_cast hl)
  linarith [mul_le_mul_of_nonneg_right l (Nat.cast_nonneg W.card : (0:ℝ) ≤ W.card)]

theorem small_product {x y z : ℕ} (hr : 0 < R) (large : 1 ≤ δ*R)
    (h : x*R ≤ y+z*R) :
    (x:ℝ) ≤ δ*y + z := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<R by exact_mod_cast hr)
  have g : (x:ℝ)*R ≤ y+z*(R:ℝ) := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_right large (Nat.cast_nonneg y : (0:ℝ) ≤ y)]

theorem Packet.ex {K' : ℕ} (h : Packet a t R L I) (sym : rev E = E) (irr : ∀ i, ¬ E i i)
    (hr : 0 < R) (ut : u+R ≤ t) (rl : R ≤ L)
    (hd : 0 < δ) (small : δ ≤ 1) (rd : 1 ≤ δ*R)
    (w : W = span a I)
    (reg : Regular δ u t K (Fintype.card V) W E)
    (pc : ((P.card * volume K (radius t) : ℕ):ℝ) ≤ δ*W.card)
    (enough : 300*δ ≤ ε) (ll : K' ≤ L)
    (low : (alpha c - ε)*Fintype.card V ≤ (active (root (2*u+1)) (ext E W) \ W).card)
    (high : (beta c - ε)*Fintype.card V ≤ (active (root (2*u+1+1)) (ext E W) \ W).card) :
    exEvent c ε K' u W E := by
  classical
  have f : Far E W L := w.symm ▸ h.far
  obtain ⟨D,ds,d,ok⟩ := excuse E P W K u t
    (fun x hx => span_np h.clos (w ▸ hx))
  have ds' : (D.card:ℝ) ≤ (errors E W K u t).card +
      (((P.card * volume K (radius t)) : ℕ):ℝ) := by exact_mod_cast d
  have dn : (D.card:ℝ) ≤ 2*δ*W.card := by linarith [reg.2]
  obtain ⟨B,C,un,eq,b,g,target,row⟩ := roles h sym hr ut w ok
  have z := mul_le_mul_of_nonneg_right enough (Nat.cast_nonneg W.card : (0:ℝ) ≤ W.card)
  have nz : 0 ≤ δ*W.card := by positivity
  have b' := small_product (z := 0) hr rd (by simpa using b :
    (B.filter (fun v => ¬highDeg C E v)).card * R ≤ W.card + 0*R)
  have g' := small_product hr rd g
  have lp : 0 < L := hr.trans_le rl
  have ls : 1 ≤ 3*δ*L := by
    linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr rl : (R:ℝ) ≤ L) hd.le]
  obtain ⟨bad,S,sw,half,sc,bb,mono⟩ := assign (δ := 3*δ) (by positivity) E sym irr
    W B C un eq (by linarith [reg.1]) (by simp only [Nat.cast_zero] at b'; linarith)
      (by linarith) L lp ls f
  have e : (inside W E).card ≤ 2*W.card := by
    have e' : ((inside W E).card:ℝ) ≤ 2*W.card := by
      linarith [reg.1,mul_le_mul_of_nonneg_right small (Nat.cast_nonneg W.card : (0:ℝ) ≤ W.card)]
    exact_mod_cast e'
  refine ⟨low,high,fun Y ys ne cl => ll.trans (f Y ys ne cl),e,by linarith,
    S,sw,half,by linarith,D,ds,by linarith,?_,?_⟩
  · exact fun x hx => row x (sc hx)
  exact fun x hx ns => target x (bb (mem_sdiff.mpr ⟨hx,ns⟩))
end
end URect
