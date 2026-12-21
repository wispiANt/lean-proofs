module

public import BM.Compact

@[expose] public section

/-! Rank via successive evaluation. Pivot elimination works on a list of
scalar functions and requires no determinant library. -/
namespace BM.Pivot
open Lean.Grind
variable {I F : Type} [Field F]
abbrev Row (I F : Type) := I → F

inductive Span (fs : List (Row I F)) : Row I F → Prop
  | base {f} (hf : f ∈ fs) : Span fs f
  | zero : Span fs (fun _ => 0)
  | sub {f g} (hf : Span fs f) (hg : Span fs g) : Span fs (fun i => f i - g i)
  | scale (c : F) {f} (hf : Span fs f) : Span fs (fun i => c * f i)

def kill (p : Row I F) (i : I) (f : Row I F) : Row I F :=
  fun t => p i * f t - f i * p t

variable {fs : List (Row I F)} {f g p : Row I F} {i : I}

theorem Span.kill_mem (hp : Span fs p) (hf : Span fs f) (i : I) :
    Span fs (kill p i f) :=
  (hf.scale (p i)).sub (hp.scale (f i))

theorem Span.nz (hf : Span fs f) (hn : f i ≠ 0) : ∃ p ∈ fs, p i ≠ 0 := by
  induction hf with
  | base h => exact ⟨_,h,hn⟩
  | zero => contradiction
  | @sub x y ha hb ia ib =>
    by_cases a : x i = 0
    · apply ib; intro b; apply hn; grind
    exact ia a
  | scale c ha ih => exact ih (by intro e; apply hn; simp [e,Semiring.mul_zero])

theorem Span.elim (hf : Span fs f) {gs : List (Row I F)}
    (sub : ∀ x ∈ fs, x = p ∨ x ∈ gs) (i : I) :
    Span (gs.map (kill p i)) (kill p i f) := by
  induction hf with
  | @base x h =>
    rcases sub x h with rfl|m
    · rw [show kill x i x = fun _ => 0 by funext t; unfold kill; grind]
      exact .zero
    exact .base (List.mem_map.mpr ⟨_,m,rfl⟩)
  | zero =>
    rw [show kill p i (fun _ => 0) = fun _ => 0 by funext t; unfold kill; grind]
    exact .zero
  | @sub x y _ _ a b =>
    rw [show kill p i (fun t => x t - y t) = fun t => kill p i x t - kill p i y t by
      funext t; unfold kill; grind]
    exact a.sub b
  | @scale c x _ a =>
    rw [show kill p i (fun t => c * x t) = fun t => c * kill p i x t by
      funext t; unfold kill; grind]
    exact a.scale c

theorem Span.restrict (hf : Span fs f) {gs : List (Row I F)}
    (sub : ∀ x ∈ fs, x = p ∨ x ∈ gs) (hi : p i ≠ 0) (h : f i = 0) :
    Span (gs.map (kill p i)) f := by
  have eq : (fun t => (p i)⁻¹ * kill p i f t) = f := by
    funext t
    rw [kill,h,Semiring.zero_mul,show ∀ u : F, u - 0 = u by intro; grind,← Semiring.mul_assoc,
      Field.inv_mul_cancel hi,Semiring.one_mul]
  exact eq ▸ (hf.elim sub i).scale (p i)⁻¹

def Free (fs : List (Row I F)) : List I → Prop
  | [] => True
  | i::is => Free fs is ∧ ∃ f, Span fs f ∧ (∀ j ∈ is, f j = 0) ∧ f i ≠ 0

variable {is js : List I}

theorem Free.restrict (h : Free fs is) {gs : List (Row I F)}
    (sub : ∀ x ∈ fs, x = p ∨ x ∈ gs) (hi : p i ≠ 0)
    (k : Free fs (is ++ [i])) : Free (gs.map (kill p i)) is := by
  induction is with
  | nil => trivial
  | cons a as ih =>
    rw [Free] at h
    rw [List.cons_append, Free] at k
    obtain ⟨u,f,hf,z,n⟩ := k
    exact ⟨ih h.1 u,f,hf.restrict sub hi (z i (by simp)),fun j m => z j (by simp [m]),n⟩

theorem Free.perm (h : Free fs is) (e : is.Perm js) : Free fs js := by
  induction e with
  | nil => trivial
  | cons x e ih =>
    obtain ⟨a,f,b,c,d⟩ := h
    exact ⟨ih a,f,b,fun j m => c j (e.mem_iff.mpr m),d⟩
  | swap x y xs =>
    simp only [Free,List.forall_mem_cons] at h ⊢
    obtain ⟨⟨tail,f,hf,zf,nf⟩,g,hg,⟨u,zg⟩,ng⟩ := h
    refine ⟨⟨tail,g,hg,zg,ng⟩,kill g y f,hg.kill_mem hf _,⟨?_,?_⟩,?_⟩
    · unfold kill; grind
    · intro j m; unfold kill; have := zf j m; have := zg j m; grind
    · simp only [kill,u,Semiring.mul_zero,show ∀ u : F, u - 0 = u by intro; grind]
      exact fun e => nf ((Field.of_mul_eq_zero e).resolve_left ng)
  | trans _ _ a b => exact b (a h)

theorem Free.bound (h : Free fs is) : is.length ≤ fs.length := by
  induction is generalizing fs with
  | nil => simp
  | cons i is ih =>
    have k := h.perm (List.perm_cons_append_cons (l₁:=is) (l₂:=[]) i (by simp))
    have tail := h.1
    have single : Free fs [i] := by
      clear h tail ih
      induction is with
      | nil => exact k
      | cons _ _ e => exact e k.1
    obtain ⟨f,hf,_,nz⟩ := single.2
    obtain ⟨p,hp,np⟩ := hf.nz nz
    obtain ⟨xs,ys,rfl⟩ := List.append_of_mem hp
    have a := ih (tail.restrict (gs:=xs ++ ys) (p:=p) (by simp; grind) np k)
    simp only [List.length_map,List.length_append,List.length_cons] at a ⊢
    omega

end BM.Pivot
