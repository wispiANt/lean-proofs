module

public import Myers.PaymentCertificate
public import Myers.Induction

@[expose] public section

/-! Add the four rotated inequalities. -/
namespace Myers.Payment
open Finset
variable {n : ℕ} (h : ℕ)

def due (v u : Profile) := localCharge h v u.a u.b u.r u.s

def costAt (v : Profile) :=
  Hodd 2 (v.a+v.b) 0 h + Hodd 2 v.a v.s h + Hodd 2 v.b v.r h +
    Hodd 2 0 (v.r+v.s) h

theorem local_balance (a b c d p q r s : ℕ) :
    let A : Profile := ⟨a,b,p,q⟩
    let B : Profile := ⟨b,c,q,r⟩
    let C : Profile := ⟨c,d,r,s⟩
    let D : Profile := ⟨d,a,s,p⟩
    4*w 6 h ≤ 2*(a*r+b*s+c*p+d*q) +
      (due h A C + costAt h A) + (due h B D + costAt h B) +
      (due h C A + costAt h C) + (due h D B + costAt h D) := by
  dsimp only [due,localCharge,totalDefect,costAt]
  have hb := cover_total (defect h a b r s) (defect h b c s p) (defect h c d p q) (defect h d a q r)
  dsimp only at hb
  rw [show defect h b c s p + defect h c d p q + defect h d a q r + defect h a b r s =
        defect h a b r s + defect h b c s p + defect h c d p q + defect h d a q r by ring,
      show defect h c d p q + defect h d a q r + defect h a b r s + defect h b c s p =
        defect h a b r s + defect h b c s p + defect h c d p q + defect h d a q r by ring,
      show defect h d a q r + defect h a b r s + defect h b c s p + defect h c d p q =
        defect h a b r s + defect h b c s p + defect h c d p q + defect h d a q r by ring]
  unfold defect raw at hb ⊢
  omega

section
variable (r b : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel b]
def pairCounts (x : Fin n) : Profile :=
  ⟨ch r 2 univ x, ch b 2 univ x, ch r 3 univ x, ch b 3 univ x⟩

def bill (x : Fin n) :=
  due h (pairCounts r b x) (pairCounts (fl r) (fl b) x) + costAt h (pairCounts r b x)

def Paid : Prop := ∑ x, bill h r b x ≤ 25 * w 7 h

theorem last_term (hL : Lines r b 3) :
    (∑ x, Hodd 2 0 (ch r 3 univ x + ch b 3 univ x) h) ≤ 9 * w 7 h := by
  have f2 : ∀ y, Hodd 2 0 y h = P^[2] (fun i => R (2+1) i - y) h := fun y => by
    unfold Hodd R; rw [w_succ (2+1)]; simp
  simp only [f2]
  exact same _ _ hL 2 h
end

theorem balance (π : Equiv.Perm (Fin n))
    (ha : Paid h (Red π) (Blue π))
    (hb : Paid h (Blue π) (fl (Red π)))
    (hc : Paid h (fl (Red π)) (fl (Blue π)))
    (hd : Paid h (fl (Blue π)) (Red π)) :
    n * R 5 h ≤ mono π 5 univ + 5^2 * w 7 h := by
  have he : ∀ v : Fin n, 4*w 6 h ≤
      2*(ch (Red π) 2 univ v * ch (fl (Red π)) 3 univ v +
        ch (Blue π) 2 univ v * ch (fl (Blue π)) 3 univ v +
        ch (fl (Red π)) 2 univ v * ch (Red π) 3 univ v +
        ch (fl (Blue π)) 2 univ v * ch (Blue π) 3 univ v) +
      bill h (Red π) (Blue π) v + bill h (Blue π) (fl (Red π)) v +
      bill h (fl (Red π)) (fl (Blue π)) v + bill h (fl (Blue π)) (Red π) v := fun v =>
    local_balance h _ _ _ _ _ _ _ _
  have hs := sum_le_sum (s := univ) fun v _ => he v
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum] at hs
  rw [tot_split, tot_split, tot_split (fl (Red π)) 2 3,
    tot_split (fl (Blue π)) 2 3, tot_flip (Red π), tot_flip (Blue π)] at hs
  unfold Paid at *
  unfold R mono
  norm_num at hs ⊢
  linarith
end Myers.Payment
