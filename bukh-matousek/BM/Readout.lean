module

public import BM.ScaleParts
public import BM.Leader
public import BM.ScaleDirections

@[expose] public section

/-! A single sample provides directions for all occurrences. Each test
may inspect its coefficients only up to the first surviving scale. -/
noncomputable section
namespace BM.Scale
open Std Lean.Grind EH26.Frame EH26.Frame.Linear EH26.Trajectory BM.Compile
open scoped Classical
variable {G M : Type} [IntModule G] [LT G] [LE G] [LawfulOrderLT G]
  [IsLinearOrder G] [OrderedAdd G] [IntModule M] [LT M] [LE M]
  [LawfulOrderLT M] [IsLinearOrder M] [OrderedAdd M] {c r d k : Nat}
  {s : Sample G} {ps : Fin r → Row} {ts : List Test}
  (h : Homogeneous s d k ts) (H : Anchors (fun b => delta s (ps b)))

include h in
omit [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem transport {i j : Index}  (a : Row) :
    let xs := [H.l,i,H.r]
    let ys := [H.l,j,H.r]
    Linked (context s xs) (context s ys)
      (residual s H.l H.r a i) (residual s H.l H.r a j) := by
  dsimp only
  unfold residual base
  split
  · exact h.diff (is:=[H.l,i,H.r]) (js:=[H.l,j,H.r]) rfl (by simp) (by simp) a
  exact h.diff (is:=[H.l,i,H.r]) (js:=[H.l,j,H.r]) rfl (by simp) (by simp) a

include h in
theorem move_snap {i j : Index} (hi : H.Inside i) (hj : H.Inside j) (a : Row) (b : Fin r) :
    snap (H.rep b i) (residual s H.l H.r a i) =
      snap (H.rep b j) (residual s H.l H.r a j) := by
  have x : Increasing [H.l,i,H.r] := by simp [Increasing,H.room,hi.1,hi.2]
  have y : Increasing [H.l,j,H.r] := by simp [Increasing,H.room,hj.1,hj.2]
  have e := h.uniform _ _ x y rfl
  have u := transport h H (i:=i) (j:=j) a
  have z := Linked.zero (context s [H.l,i,H.r]) (context s [H.l,j,H.r])
  have lo := u.lt z e
  have high := z.lt u e
  have eq := ((u.mag e).alike
    (h.link_rep H x y rfl (by simp) (by simp) b (i:=i) (j:=j) (by simp)) e).lt
  unfold snap sgn
  simp only [eq,lo]
  have same : residual s H.l H.r a i = 0 ↔ residual s H.l H.r a j = 0 := by grind
  simp only [same]

include h in
theorem move_tiny {i j : Index} (hi : H.Inside i) (hj : H.Inside j) (a : Row) (q : Test) :
    Tiny (magnitude (residual s H.l H.r a i)) (magnitude (fixed s H.l H.r q)) ↔
    Tiny (magnitude (residual s H.l H.r a j)) (magnitude (fixed s H.l H.r q)) := by
  have x : Increasing [H.l,i,H.r] := by simp [Increasing,H.room,hi.1,hi.2]
  have y : Increasing [H.l,j,H.r] := by simp [Increasing,H.room,hj.1,hj.2]
  have e := h.uniform _ _ x y rfl
  exact (((transport h H (i:=i) (j:=j) a).mag e).alike
    ((h.link_fixed (is:=[H.l,i,H.r]) (js:=[H.l,j,H.r]) (l:=H.l) (r:=H.r)
      rfl (by simp) (by simp) q).mag e) e).lt

theorem readout (div : Divisible M) (nz : Nonzero M) (e : Divisible G)
    (hh : Homogeneous s d k ts) (A : Anchors (fun b => delta s (ps b)))
    (cs : Fin c → Test) (good : ∀ a, 0 < magnitude (fixed s A.l A.r (cs a))) :
    ∃ D : Dir M c r, D.Sized d k ∧ ∀ t ∈ ts, ∀ f : Nat → Index,
      (∀ i, i < t.each.length → A.Inside (f i)) →
      let u := piece s A.l A.r t f
      let size := sizeAt A (fun a => magnitude (fixed s A.l A.r (cs a))) f
      ∀ a, Inside t.each.length a →
        (∀ j ∈ parts t.each.length, j ≠ atName a → Tiny (magnitude (u j)) (size a)) →
        Bounded (magnitude (u (atName a))) (size a) →
        sgn (D.coeff t a) = snap (size a) (u (atName a)) := by
  obtain ⟨p,lp,pr⟩ := A.dense _ _ A.room
  have hp : A.Inside p := ⟨lp,pr⟩
  obtain ⟨y,hy⟩ := Classical.axiomOfChoice
    (fun a => common_direction div nz e hh A.l A.r p (good a))
  obtain ⟨b,hb⟩ := Classical.axiomOfChoice hy
  obtain ⟨w,hw⟩ := Classical.axiomOfChoice (fun i => anchored_direction div nz e hh A i hp)
  refine ⟨⟨y,b,w⟩,⟨fun a => (hb a).1,fun a => (hb a).2.1,fun i => (hw i).1⟩,?_⟩
  intro t ht f ins u size
  rintro (a|⟨q,i⟩) ha strict bound
  · apply (hb a).2.2 t ht
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    apply (move_tiny hh A (ins i hi) hp _ (cs a)).mp
    have z := strict (some i) (by simp [parts,hi]) (by simp [atName])
    simpa only [u,piece,List.getElem?_eq_getElem hi,Option.getD_some] using! z
  · change i < t.each.length at ha
    let x := t.each[i]?.getD []
    have mem : x ∈ t.each := by simp [x,ha]
    exact ((hw q).2 t ht x mem (hh.res_bound A (ins i ha) hp x q bound)).trans
      (move_snap hh A hp (ins i ha) x q)
