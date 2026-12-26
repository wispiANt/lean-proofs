module

public import ChanPak.Emit

@[expose] public section


open Computability
open scoped Classical
noncomputable section
namespace ChanPak.Wire
open Kind

def request (c : Dst → List Bool) (m : ℕ) (R S : ℕ → ℕ → Bool) :=
  line c (2*m) mark (m-1) (2*m) ++ (line c (2*m) extra (2*m-1) (2*m) ++
  (side c m 0 left fromP leP R ++ side c m m right fromQ leQ S))

private theorem shuffle {a b c d e f g h : Prop} :
    (c ∨ d ∨ (a ∨ g ∨ e) ∨ (b ∨ h ∨ f)) ↔ a ∨ b ∨ c ∨ d ∨ e ∨ f ∨ g ∨ h := by tauto

theorem request_spec {c : Dst → List Bool} {A : Set (List Bool)} (h : DecidesBits c A)
    {P Q : Marked} {m : ℕ} (hm : 2 ≤ m) (hp : size P = m) (hq : size Q = m)
    (F : Presentation P.carrier) (G : Presentation Q.carrier)
    (hf : ∃ i : Fin F.n, i.val = 0 ∧ F.label i = P.mark)
    (hg : ∃ i : Fin G.n, i.val = 0 ∧ G.label i = Q.mark) :
    request c m F.rel G.rel ∈ A ↔ CRLE P Q := by
  obtain ⟨a,fa,ra⟩ := suffix F hp hf
  obtain ⟨b,gb,rb⟩ := suffix G hq hg
  obtain ⟨e,ha,hb,hw,hz⟩ := numbering hm hp hq a b
  have s := side_writes c e 0 left fromP leP F.rel u a hw (by simpa using ha) fa ra
  have t := side_writes c e m right fromQ leQ G.rel v b hw hb gb rb
  obtain ⟨L,hL,hE⟩ := (single c e mark w none).append
    ((single c e extra z none).append (s.append t))
  have hcov : ∀ r, r ∈ L ↔ r ∈ facts P Q := by
    intro r
    rw [hL]
    simp only [facts,Set.mem_ofPred_eq]
    exact shuffle
  obtain ⟨valid,correct⟩ := image_ok hm hp hq e hcov
  simp only [hw,hz,Option.map_none,Option.getD_none] at hE
  rw [request,← hE,h _ valid,correct]

end ChanPak.Wire
