module

public import Green24.Subdivision

@[expose] public section

namespace Green24.Cone

def dot (v p : Ray) := v.a*p.a+v.x*p.x+v.y*p.y+v.b*p.b+v.f*p.f+v.g*p.g+v.u*p.u

def feasible (H : List Ray) (p : Ray) := ∀ v ∈ H, 0 ≤ dot v p

def vanish (F : List Ray) (p : Ray) := ∀ v ∈ F, dot v p = 0

def boundary (H : List Ray) (p q : Ray) := ∃ v ∈ H, 0 < dot v p ∧ dot v q = 0

private theorem ratio_aux {a b c d e f : Int} (hd : 0 < d)
    (a1 : a*d ≤ b*c) (a2 : c*f ≤ d*e) (hb : 0 ≤ b) (hf : 0 ≤ f) :
    a*f ≤ b*e := by
  apply Int.le_of_mul_le_mul_left _ hd
  have := Int.mul_le_mul_of_nonneg_right a1 hf
  have := Int.mul_le_mul_of_nonneg_left a2 hb
  grind

/-- Choose the least of the finitely many ratios with positive denominator. -/
theorem min_ratio (H : List Ray) (p q : Ray) (pos : ∃ v ∈ H, 0 < dot v p) :
    ∃ w ∈ H, 0 < dot w p ∧
      ∀ v ∈ H, 0 < dot v p → dot w q*dot v p ≤ dot w p*dot v q := by
  induction H with
  | nil => simp at pos
  | cons a H ih =>
    by_cases t : ∃ v ∈ H, 0 < dot v p
    · obtain ⟨w,hw,wp,ok⟩ := ih t
      by_cases g : 0 < dot a p ∧ dot a q*dot w p ≤ dot a p*dot w q
      · refine ⟨a,by simp,g.1,?_⟩
        intro v hv vp
        rcases List.mem_cons.mp hv with rfl|hv
        · exact Int.le_of_eq (Int.mul_comm _ _)
        exact ratio_aux wp g.2 (ok v hv vp) (by omega) (by omega)
      refine ⟨w,by simp [hw],wp,?_⟩
      intro v hv vp
      rcases List.mem_cons.mp hv with rfl|hv
      · rw [Int.mul_comm,Int.mul_comm (dot w p)]
        omega
      exact ok v hv vp
    have e (v : Ray) (h : v ∈ a::H) (k : 0 < dot v p) : v=a := by
      rcases List.mem_cons.mp h with rfl|h
      · rfl
      exact (t ⟨v,h,k⟩).elim
    obtain ⟨v,hv,vp⟩ := pos
    rw [e v hv vp] at vp
    refine ⟨a,by simp,vp,?_⟩
    intro w hw wp
    rw [e w hw wp,Int.mul_comm]; omega

def residual (p x : Ray) (d n : Int) := add (scale d x) (scale (-n) p)

theorem dot_residual (v p x : Ray) (d n : Int) :
    dot v (residual p x d n) = d*dot v x - n*dot v p := by
  simp only [dot,residual,add,scale]
  grind

theorem peel {H F : List Ray} {p x : Ray} (hp : vanish F p) (hx : vanish F x)
    (pos : ∃ v ∈ H, 0 < dot v p) (feas : feasible H x) :
    ∃ d n q, 0 < d ∧ 0 ≤ n ∧ feasible H q ∧ vanish F q ∧ boundary H p q ∧
      scale d x=add (scale n p) q := by
  obtain ⟨w,hw,d,ok⟩ := min_ratio H p x pos
  have n := feas w hw
  refine ⟨_,_,residual p x (dot w p) (dot w x),d,n,?_,?_,⟨w,hw,d,?_⟩,?_⟩
  · intro v hv
    rw [dot_residual]
    have h := feas v hv
    by_cases g : 0 < dot v p
    · have := ok v hv g; omega
    have := Int.mul_nonneg (Int.le_of_lt d) h
    have := Int.mul_nonneg n (show 0 ≤ -dot v p by omega)
    grind
  · intro v hv
    rw [dot_residual,hp v hv,hx v hv]
    simp
  · rw [dot_residual,Int.mul_comm]; omega
  · simp only [residual,scale,add,Ray.mk.injEq]
    grind

def Within (T : List (List Ray)) (p : Ray) := ∃ R ∈ T, Span R p

theorem within_cons {T : List (List Ray)} {p x q : Ray} {d n : Int}
    (hd : 0 < d) (hn : 0 ≤ n) (eq : scale d x=add (scale n p) q)
    (h : Within T q) : Within (T.map (p :: ·)) x := by
  obtain ⟨R,hR,hr⟩ := h
  refine ⟨p::R,List.mem_map.mpr ⟨R,hR,rfl⟩,.cancel hd ?_⟩
  rw [eq]
  exact .plus (.mul hn (.ray (by simp))) (hr.mono (by intro v hv; simp [hv]))

def Region (H F : List Ray) (T : List (List Ray)) :=
  ∀ x, feasible H x → vanish F x → Within T x

theorem pivot {H F : List Ray} {T : List (List Ray)} (p : Ray)
    (hp : vanish F p) (pos : ∃ v ∈ H, 0 < dot v p)
    (sub : ∀ q, feasible H q → vanish F q → boundary H p q → Within T q) :
    Region H F (T.map (p :: ·)) := by
  intro x hs hx
  obtain ⟨_,_,q,hd,hn,hg,hf,hb,eq⟩ := peel hp hx pos hs
  exact within_cons hd hn eq (sub q hg hf hb)

theorem within_append {T U : List (List Ray)} (q : Ray) :
    Within (T++U) q ↔ Within T q ∨ Within U q := by
  simp only [Within,List.mem_append]
  grind

end Green24.Cone
