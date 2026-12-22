module

public import EH26.GeoConvex
public import EH26.GeoES

/-!
A rational extreme point has a strict exposing functional built from
the order type alone. At an endpoint use ±x. At an interior point add
two signed determinant functionals along support edges, one to each side.
-/

@[expose] public section
namespace EH26.Geo
open Erdos838.Geometry Erdos838.Extraction.Plane EH25.Geo.Cutting

variable {xs : List Point} {p q r s : Point} {d : Dir}

/- Pointwise adaptation of EH25.Geo.Cutting.vertical. -/
private theorem point_eq {a b : Point} (hx : a.x = b.x) (hy : a.y = b.y) : a = b := by
  cases a;cases b;congr

private theorem verticalAt {xs : List Point} {p v : Point} (h : ¬ Hull (Others xs p) p)
    (hv : Hull (Others xs p) v) (x : v.x = p.x) :
    (Above xs p → p.y < v.y) ∧ (¬Above xs p → v.y < p.y) := by
  have ne : v.y ≠ p.y := by
    intro e
    have eq := point_eq x e
    exact h (eq ▸ hv)
  constructor
  · rintro ⟨u,hu,ux,uy⟩
    apply Classical.byContradiction
    intro no
    have lo : v.y < p.y := by grind
    let t := (p.y-v.y)/(u.y-v.y)
    have d : 0 < u.y-v.y := by grind
    have a : 0 < t := (Rat.lt_div_iff d).mpr (by grind)
    have b : t < 1 := (Rat.div_lt_iff d).mpr (by grind)
    have eq : mix t v u = p := by
      apply point_eq
      · simp only [mix,x,ux];grind
      · have : t*(u.y-v.y) = p.y-v.y := Rat.div_mul_cancel (Rat.ne_of_gt d)
        simp only [mix];grind
    have w := Hull.join hv hu a b
    rw [eq] at w
    exact h w
  · intro no
    have n : ¬p.y < v.y := fun e => no ⟨v,hv,x,e⟩
    grind

theorem extreme_sign (v : ¬ Hull (Others xs p) p) :
    ∃ d, ∀ q ∈ xs, ∀ r ∈ xs, q.x < p.x → p.x < r.x → 0 < signed d q p r := by
  by_cases e : Above xs p
  · refine ⟨.cup,?_⟩
    intro q hq r hr l u
    obtain ⟨z,hz,eq,detz⟩ := bridge hq hr l u
    have lt := (verticalAt v hz eq).1 e
    rw [signed,detz]
    exact Rat.mul_pos (by grind) (by grind)
  · refine ⟨.cap,?_⟩
    intro q hq r hr l u
    obtain ⟨z,hz,eq,detz⟩ := bridge hq hr l u
    have lt := (verticalAt v hz eq).2 e
    rw [signed,detz]
    have := Rat.mul_pos (show 0 < r.x-q.x by grind) (show 0 < p.y-z.y by grind)
    grind

private theorem compare_frac {a b c e : Rat} (hb : 0 < b) (he : 0 < e)
    (le : a/b ≤ c/e) : a*e ≤ c*b := by
  have u := Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt hb)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hb)] at u
  have v := Rat.mul_le_mul_of_nonneg_right u (Rat.le_of_lt he)
  rw [Rat.mul_assoc,Rat.mul_comm b e,← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt he)] at v
  exact v

private theorem left_weak (sp : s.x < p.x) (qp : q.x < p.x)
    (le : slant d s p ≤ slant d q p) : 0 ≤ signed d q p s := by
  have u := compare_frac (show 0 < p.x-s.x by grind) (show 0 < p.x-q.x by grind) le
  cases d <;> simp only [height,signed,det] at u ⊢ <;> grind

private theorem right_weak (ps : p.x < s.x) (pr : p.x < r.x)
    (le : slant d p r ≤ slant d p s) : 0 ≤ signed d p r s := by
  have u := compare_frac (show 0 < r.x-p.x by grind) (show 0 < s.x-p.x by grind) le
  cases d <;> simp only [height,signed,det] at u ⊢ <;> grind

theorem cone (o : Ordered xs) (v : ¬ Hull (Others xs p) p) (hp : p ∈ xs) :
    First xs p ∨ Last xs p ∨
    ∃ d, ∃ q ∈ xs, ∃ r ∈ xs, ∀ s ∈ xs, s ≠ p →
      (0 < signed d q p s ∧ 0 ≤ signed d p r s) ∨
      (0 ≤ signed d q p s ∧ 0 < signed d p r s) := by
  by_cases left : ∃ a ∈ xs, a.x < p.x
  · obtain ⟨a,ha,ap⟩ := left
    by_cases right : ∃ b ∈ xs, p.x < b.x
    · obtain ⟨b,hb,pb⟩ := right
      obtain ⟨d,h⟩ := extreme_sign v
      let L := xs.filter (fun x => decide (x.x < p.x))
      let R := xs.filter (fun x => decide (p.x < x.x))
      have al : a ∈ L := List.mem_filter.mpr ⟨ha,decide_eq_true ap⟩
      have br : b ∈ R := List.mem_filter.mpr ⟨hb,decide_eq_true pb⟩
      obtain ⟨q,hq,hi⟩ := maximum L (fun x => slant d x p) (by intro e; simp [e] at al)
      obtain ⟨r,hr,lo⟩ := maximum R (fun x => -slant d p x) (by intro e; simp [e] at br)
      obtain ⟨mq,lq⟩ := List.mem_filter.mp hq
      obtain ⟨mr,lr⟩ := List.mem_filter.mp hr
      have qp := of_decide_eq_true lq
      have pr := of_decide_eq_true lr
      refine .inr (.inr ⟨d,q,mq,r,mr,?_⟩)
      intro s hs ne
      rcases o.compare hs hp ne with sp|ps
      · have u := hi s (List.mem_filter.mpr ⟨hs,decide_eq_true sp⟩)
        have t := h s hs r mr sp pr
        refine .inr ⟨left_weak sp qp u,?_⟩
        have eq : signed d p r s = signed d s p r := by
          cases d <;> simp only [signed,det] <;> grind
        rwa [eq]
      · have u := lo s (List.mem_filter.mpr ⟨hs,decide_eq_true ps⟩)
        exact .inl ⟨h q mq s hs qp ps,right_weak ps pr (by grind)⟩
    · exact .inr (.inl ⟨hp,fun x hx ne =>
        (o.compare hx hp ne).resolve_right (fun a => right ⟨x,hx,a⟩)⟩)
  · exact .inl ⟨hp,fun x hx ne =>
      (o.compare hx hp ne).resolve_left (fun a => left ⟨x,hx,a⟩)⟩

end EH26.Geo
