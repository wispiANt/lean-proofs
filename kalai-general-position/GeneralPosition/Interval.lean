module

public import GeneralPosition.Stages
public import GeneralPosition.Low

@[expose] public section

namespace Cascade.Scalar

def tests {α : Type} (p : ℕ → α → Bool) : List α → ℕ → Bool
  | [], i => decide (i = 0)
  | v::vs, i => p i v && tests p vs (i-1)

theorem tests_sound {α : Type} {p : ℕ → α → Bool} {vs : List α} {i q : ℕ}
    (h : tests p vs q = true) (hi : 1 ≤ i) (hq : i ≤ q) : ∃ v, p i v = true := by
  induction vs generalizing q with
  | nil => simp [tests] at h; omega
  | cons v vs ih =>
    rw [tests,Bool.and_eq_true] at h
    by_cases he : i = q
    · exact ⟨v,he.symm ▸ h.1⟩
    exact ih h.2 (by omega)

abbrev Layers := List (ℕ × List (ℕ × ℕ))

def value : Layers → ℕ
  | [] => 0
  | (F,_)::_ => F

def layers (a q n Z : ℕ) : Layers → ℕ → Bool
  | [], _ => true
  | (F,vs)::ls, h =>
    tests (fun i v => depth a q n h Z F (value ls) i v.1 v.2) vs q &&
      layers a q n Z ls (h+1)

def finish (a b q num den B Z : ℕ) (ls : Layers) (es : List ℕ) (e n T P : ℕ) : Bool :=
  decide (e = q ∧ cap b (B+1) < (n-(B+1))*(B+1)*(B+2) ∧ q*T+P < n+a-1 ∧
    Z*num ≤ scale*(n+a-1-q*T-P)*den) &&
  layers a q n Z ls 1 &&
  tests (fun i E => decide (B < i ∨ cap b i < i*(i+1)*(n-i)) ||
    (first a b q n B T P (value ls) Z i 0 E num den &&
     first a b q n B T P (value ls) Z i T E num den)) es q

def interval (a b q num den H : ℕ) (ss : Stages) (B Z : ℕ) (ls : Layers) (es : List ℕ) :=
  start a b H ss (finish a b q num den B Z ls es)

end Cascade.Scalar

namespace Cascade.Failure
open Scalar
variable {d r k : ℕ} (f : Failure d r k) {a b q n Z num den H B : ℕ} {ls : Layers}

theorem layers_sound (ha : a ≤ transverse f.X f.x) (hn : n ≤ f.U.ncard)
    {h : ℕ} {z : ℕ → ℝ} (hz : Profile f.rank q Z z) (hl : layers a q n Z ls h = true) :
    f.Depth q z h (value ls) := by
  induction ls generalizing h with
  | nil => exact f.zero_depth q h z
  | cons l ls ih =>
    obtain ⟨F,vs⟩ := l
    rw [layers,Bool.and_eq_true] at hl
    apply f.depth_step ha hn hz (ih hl.2)
    intro i hi hq
    obtain ⟨⟨x,y⟩,hv⟩ := tests_sound hl.1 hi hq
    exact ⟨x,y,hv⟩

theorem interval_sound {ss : Stages} {es : List ℕ}
    (ha : a ≤ transverse f.X f.x) (hb : transverse f.X f.x ≤ b) (hf : Factor q num den)
    (h : interval a b q num den H ss B Z ls es = true) : False := by
  obtain ⟨e,n,T,P,hn,ht,hp,hf'⟩ := f.start_sound ha hb h
  simp only [finish,Bool.and_eq_true,decide_eq_true_eq] at hf'
  obtain ⟨⟨⟨rfl,hr,hg,hZ⟩,hl⟩,hs⟩ := hf'
  apply f.low_contra ha hb hn ht hp (f.rank_limit hb hn hr) hf hg hZ
    (fun _ hz => f.layers_sound ha hn hz hl)
  intro i hi hq hiB hcap
  obtain ⟨E,hE⟩ := tests_sound hs hi hq
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hE
  exact ⟨E,hE.resolve_left (not_or.mpr ⟨hiB.not_gt,hcap.not_gt⟩)⟩

end Cascade.Failure

namespace Cascade.Scalar

def Excluded (a b : ℕ) : Prop :=
  ∀ (d r k : ℕ) (f : Failure d r k), a ≤ transverse f.X f.x → transverse f.X f.x ≤ b → False

theorem join {a b c : ℕ} (h : Excluded a b) (g : Excluded (b+1) c) : Excluded a c := by
  intro d r k f ha hc
  rcases le_or_gt (transverse f.X f.x) b with hb|hb
  · exact h d r k f ha hb
  exact g d r k f hb hc

theorem certify (a b q num den H : ℕ) (ss : Stages) (B Z : ℕ) (ls : Layers) (es : List ℕ)
    (hf : Factor q num den) (h : interval a b q num den H ss B Z ls es = true) :
    Excluded a b := fun _ _ _ f ha hb => f.interval_sound ha hb hf h

end Cascade.Scalar
