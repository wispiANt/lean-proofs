module

public import Spanning.Secondary
public import Spanning.Separation

@[expose] public section
namespace Spanning
variable {n : Nat} {T D : Digraph n} {s : List (Fin n)} {X : Fin n → Prop}
  {x y a b c w z : Fin n}

private theorem miss_third {r : List (Fin n)} (hr : r.length < 3)
    (ha : a ∈ r) (hb : b ∈ r) (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b) : c ∉ r := by
  intro hc
  have nd : [c,a,b].Nodup := by simp [ca,cb,ab]
  have sub : [c,a,b] ⊆ r := by simp [ha,hb,hc]
  have := nd.length_le_of_subset sub
  simp at this
  omega

/-- Blocking both short routes through a and b leaves w,z,c untouched. -/
theorem last_path (t : Tournament T) (cut : Sep T s X)
    (hx : x ∉ s) (xx : X x) (hy : y ∉ s) (yy : ¬ X y)
    (ha : a ∉ s) (xa : X a) (xa' : T x a)
    (hb : b ∉ s) (yb : ¬ X b) (by' : T b y)
    (hc : c ∉ s) (xc : X c) (cx : T c x)
    (hw : w ∉ s) (yw : ¬ X w) (yw' : T y w)
    (hz : z ∈ s) (wz : T w z) (zc : T z c)
    (r : List (Fin n)) (hr : r.length < 3) (u : Fin n)
    (p : Reach (flip T x y) r u x) (alive : y ∉ r) :
    Reach (flip T x y) r u y := by
  have loops := t.1.1
  have asymm := t.2
  by_cases ar : a ∈ r
  · by_cases br : b ∈ r
    · have ab : a ≠ b := by grind
      have wr : w ∉ r := miss_third hr ar br ab (by grind) (by grind)
      have zr : z ∉ r := miss_third hr ar br ab (by grind) (by grind)
      have cr : c ∉ r := miss_third hr ar br ab (by grind) (by grind)
      have p₁ := p.step (.inr ⟨cut x w hx hw xx yw,by grind⟩) wr
      have p₂ := p₁.step (.inr ⟨wz,by grind⟩) zr
      have p₃ := p₂.step (.inr ⟨zc,by grind⟩) cr
      exact p₃.step (.inr ⟨cut c y hc hy xc yy,by grind⟩) alive
    · have pb := p.step (.inr ⟨cut x b hx hb xx yb,by grind⟩) br
      exact pb.step (.inr ⟨by',by grind⟩) alive
  · have pa := p.step (.inr ⟨xa',by grind⟩) ar
    exact pa.step (.inr ⟨cut a y ha hy xa yy,by grind⟩) alive

/-- A cost-neutral flip preserving every old connection restores a
missing connection across the original cut, contradicting optimality. -/
theorem no_repair {k : Nat} (opt : OptimalAt k T D) (nd : s.Nodup) (hs : s.length < k)
    (cut : Sep T s X) (hx : x ∉ s) (xx : X x) (hy : y ∉ s) (yy : ¬ X y)
    (back : D y x) (eq : indeg T y = indeg T x + 1)
    (route : ∀ r : List (Fin n), r.length < k → ∀ u, Reach (flip T x y) r u x →
      y ∉ r → Reach (flip T x y) r u y) : False := by
  have m := opt.1
  have e : Flex T D x y := ⟨cut x y hx hy xx yy,back⟩
  obtain ⟨t,sub,tr,_⟩ := flip_spec m.1 m.2.1 e
  have cost := transfer_potential tr
  have mu : Minimum (flip T x y) D := by
    refine ⟨t,sub,?_⟩
    intro V tv sv
    have := m.2.2 V tv sv
    omega
  have keep (r : List (Fin n)) (_ : r.Nodup) (hr : r.length < k) (u v)
      (p : Reach T r u v) : Reach (flip T x y) r u v := by
    induction p with
    | refl a => exact .refl a
    | @step i j _ arc aj ih =>
      by_cases lost : i = x ∧ j = y
      · obtain ⟨rfl,rfl⟩ := lost
        exact route r hr u ih aj
      · exact ih.step (.inr ⟨arc,lost⟩) aj
  have blocked (v) (p : Reach T s y v) : ¬ X v := by
    induction p with
    | refl => exact yy
    | @step i j p arc aj ih =>
      exact fun xj => m.1.2 i j arc (cut j i aj p.alive xj ih)
  exact blocked x (opt.2 _ mu keep s nd hs y x
    (.step (.refl hy) (.inl ⟨rfl,rfl⟩) hx)) xx

end Spanning
