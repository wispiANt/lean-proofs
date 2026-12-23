module
public import FourHoles.Sharp.Rays
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
variable {n u v : Nat} {p : Drawing n} {a d : Drawing u} {b e : Drawing v}
  {D E X Y : Finset Point} {x y : Point}

def Before (E D : Finset Point) := ∀ q ∈ E, ∀ r ∈ D, q 0 < r 0

theorem Warp.cross (g : Ray p a d D X y 1) (h : Ray p b e E Y x (-1))
    (s : Siblings D E) (hx : x ∈ D) (hy : y ∈ E) (ord : Before Y X)
    (cl : LowerClosed (p.R ∪ p.B) (Y ∪ X)) : Nonempty (Cross d e p) := by
  let l := fun i => p.index (b.p i)
  let r := fun j => p.index (a.p j)
  have lr : ∀ i j, i < v → j < u → l i < r j := by
    intro i j vi uj
    obtain ⟨f,z⟩ := h.u.atIndex vi
    obtain ⟨k,w⟩ := g.u.atIndex uj
    unfold l r
    rw [←p.ordered f k,z,w]
    exact ord _ (h.u.mem vi) _ (g.u.mem uj)
  refine ⟨⟨l,r,fun _ _ a b => h.u.less a b,
    fun i j vi uj => ⟨lr i j vi uj,(g.u.atIndex uj).1⟩,
    fun _ hi => (h.u.red hi).trans (h.w.color _ hi).symm,
    fun _ hi => (g.u.red hi).trans (g.w.color _ hi).symm,?_,?_,?_⟩⟩
  · rintro i j vi uj ⟨k,ik,kj,t⟩
    obtain ⟨f,z⟩ := h.u.atIndex vi.1
    obtain ⟨w,o⟩ := g.u.atIndex uj.1
    have kn := kj.trans w
    have q := p.sorted ik kn
    have r' := p.sorted kj w
    unfold l at q t
    unfold r at r' t
    unfold Drawing.up at t
    rw [z] at q t
    rw [o] at r' t
    have mem := cl _ (Finset.mem_union_left _ (h.u.mem vi.1)) _ (Finset.mem_union_right _ (g.u.mem uj.1))
      _ (p.mem kn) q r' t
    rcases Finset.mem_union.mp mem with m|m
    · obtain ⟨k',k'v,eq⟩ := (h.u.cov _).mp m
      rw [←eq] at q t
      have next := (b.ordered vi.1 k'v).mp q
      have pr := (h.right rfl vi.1 k'v).mp (vi.2 _ next k'v)
      exact lt_asymm t (pr.change s.ba (h.mem vi.1) (h.mem k'v) hx (g.mem uj.1))
    · obtain ⟨k',k'u,eq⟩ := (g.u.cov _).mp m
      rw [←eq] at r' t
      have prev := (a.ordered k'u uj.1).mp r'
      have pr := (g.left rfl uj.1 k'u).mp (uj.2 _ prev)
      unfold Turn at t
      rw [←rotate] at t
      exact lt_asymm t (pr.change s.ab (g.mem k'u) (g.mem uj.1) hy (h.mem vi.1))
  · intro i k ik kv no
    apply mt (h.w.hiddenIff (ik.trans kv) kv).mpr no ∘ h.u.inherited _ (ik.trans kv) kv
    intro q qy z zy t ts a b' turn
    have t' := cl _ (Finset.mem_union_left _ qy) _ (Finset.mem_union_left _ zy) _ ts a b' turn
    exact (Finset.mem_union.mp t').resolve_right (fun tx => lt_asymm b' (ord _ zy _ tx))
  · intro i k j ik kv ju yik
    have pr := (h.right rfl (ik.trans kv) kv).mp yik
    have t := pr.change s.ba (h.mem (ik.trans kv)) (h.mem kv) hx (g.mem ju)
    unfold l r Drawing.up
    rw [(h.u.atIndex (ik.trans kv)).2,(h.u.atIndex kv).2,(g.u.atIndex ju).2]
    exact not_lt.mpr t.le
end FourHoles.CornerGeometry
