module

public import BM.FrameModel
public import EH26.FrameBracket

@[expose] public section

/-! Two-dimensional brackets built only from shared exterior data. -/
namespace BM.Pivot
open Lean.Grind Std
variable {I F : Type} [Field F]
variable {fs : List (Row I F)} {xs ys : List I} {a b : I}

theorem Free.residual (h : Free fs (xs ++ ys)) :
    ∃ gs, Free gs xs ∧ ∀ g ∈ gs, Built fs ys g ∧ ∀ j ∈ ys, g j = 0 := by
  induction ys generalizing fs with
  | nil =>
    exact ⟨fs,by simpa using h,fun _ m => ⟨.base m,by simp⟩⟩
  | cons j js ih =>
    have k : Free fs ((xs ++ js) ++ [j]) := h.perm ((List.Perm.append_left xs
      (List.perm_cons_append_cons (l₁:=js) (l₂:=[]) j (by simp))).trans
      (by rw [List.append_assoc]))
    have t : Free fs (j::(xs ++ js)) :=
      h.perm (List.perm_cons_append_cons j (List.Perm.refl _)).symm
    obtain ⟨f,hf,_,nz⟩ := t.2
    obtain ⟨p,hp,np⟩ := hf.nz nz
    obtain ⟨gs,fr,m⟩ := ih (t.1.restrict (gs:=fs) (p:=p) (fun _ h => .inr h) np k)
    refine ⟨gs,fr,?_⟩
    intro g mg
    obtain ⟨u,z⟩ := m g mg
    suffices Built fs (j::js) g ∧ g j = 0 from ⟨this.1,List.forall_mem_cons.mpr ⟨this.2,z⟩⟩
    clear z mg
    induction u with
    | base h =>
      obtain ⟨g,mg,rfl⟩ := List.mem_map.mp h
      exact ⟨.pivot (.base hp) (.base mg) (.head _),by unfold kill; grind⟩
    | pivot _ _ q a b =>
      exact ⟨.pivot a.1 b.1 (List.mem_cons_of_mem _ q),by unfold kill; grind⟩

def bracket (p q : Row I F) (a b : I) := p a * q b - p b * q a

theorem Free.two (h : Free fs [a,b]) : ∃ p ∈ fs, ∃ q ∈ fs, bracket p q a b ≠ 0 := by
  obtain ⟨f,hf,z,n⟩ := h.2
  obtain ⟨g,hg,_,k⟩ := h.1.2
  obtain ⟨q,hq,nq⟩ := hg.nz k
  refine Classical.byContradiction fun no => ?_
  have zero : ∀ p ∈ fs, bracket p q a b = 0 :=
    fun p hp => Classical.byContradiction fun e => no ⟨p,hp,q,hq,e⟩
  have e : bracket f q a b = 0 := by
    clear z n
    unfold bracket at *
    induction hf with
    | base m => exact zero _ m
    | _ => grind
  have := z b (by simp)
  have v : f a * q b = 0 := by unfold bracket at e; grind
  exact n ((Field.of_mul_eq_zero v).resolve_right nq)

theorem Rank.pair {r : Nat} (rk : Rank fs r) (nd : (a::b::xs).Nodup)
    (l : xs.length + 2 = r) :
    ∃ p q, Built fs xs p ∧ Built fs xs q ∧
      (∀ j ∈ xs, p j = 0 ∧ q j = 0) ∧ bracket p q a b ≠ 0 := by
  have h := rk.free _ nd (by simpa using l)
  obtain ⟨gs,fr,z⟩ := Free.residual (xs:=[a,b]) (ys:=xs) h
  obtain ⟨p,hp,q,hq,n⟩ := fr.two
  exact ⟨p,q,(z _ hp).1,(z _ hq).1,fun j m => ⟨(z _ hp).2 j m,(z _ hq).2 j m⟩,n⟩

theorem Rank.ratio {r : Nat} (rk : Rank fs r) (nd : (a::b::xs).Nodup)
    (l : xs.length + 2 = r) {f g : Row I F} (hf : Span fs f) (hg : Span fs g)
    (z : ∀ j ∈ xs, f j = 0 ∧ g j = 0) (fa : f a = 0) (ga : g a = 0) (i : I) :
    f b * g i = g b * f i := by
  have u := rk.unique nd (by simpa using l) (hf.kill_mem hg b) (by
    simp only [List.forall_mem_cons,kill]
    refine ⟨by grind,by grind,fun j m => ?_⟩
    have := z j m; grind) i
  unfold kill at u; grind
end BM.Pivot
