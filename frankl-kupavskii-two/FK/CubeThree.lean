module
public import FK.Cube
@[expose] public section

open Finset
namespace FK.Cube

private theorem segment {b x y z C u v w U V W s t : ℝ} (hb : 0 ≤ b)
    (hy : y ≤ x) (hz : z ≤ y) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t = 1)
    (hl : f b (9/100) u + f b (9/100) (v-u) + f b (9/100) (w-v) ≤ C)
    (hr : f b (9/100) U + f b (9/100) (V-U) + f b (9/100) (W-V) ≤ C)
    (hx : x ≤ s*u+t*U) (hxy : x+y ≤ s*v+t*V) (hxyz : x+y+z ≤ s*w+t*W) :
    f b (9/100) x + f b (9/100) y + f b (9/100) z ≤ C := by
  have hq : (0:ℝ) ≤ 9/100 := by norm_num
  have e := majorize hb hq hy hz hx hxy hxyz
  have e₁ := convexF hb hq hs ht hst (rfl : s*u+t*U = _)
  have e₂ := convexF hb hq hs ht hst (show s*v+t*V-(s*u+t*U) = s*(v-u)+t*(V-U) by ring)
  have e₃ := convexF hb hq hs ht hst (show s*w+t*W-(s*v+t*V) = s*(w-v)+t*(W-V) by ring)
  linear_combination e + e₁ + e₂ + e₃ + s*hl + t*hr + C*hst

def Low (M Q : ℝ) : Prop :=
  ∀ b C : ℝ, (b = 215/1000 ∧ C = 1431/10000 ∨ b = 280/1000 ∧ C = 862/10000 ∨
    b = 296/1000 ∧ C = 721/10000 ∨ b = 306/1000 ∧ C = 634/10000 ∨
    b = 330/1000 ∧ C = 424/10000 ∨ b = 345/1000 ∧ C = 292/10000) →
      b ≤ M + 2*(9/100) ∧ (b-2*(9/100)-M)*Q + 22*b*(9/100)^2 + C ≤ 0

set_option maxHeartbeats 4000000 in
theorem three {x y z d a : ℝ} (hy : y ≤ x) (hz : z ≤ y) (hd : d ≤ z)
    (hx : x ≤ a) (ha : 428/1000 ≤ a) (hu : a ≤ 1/2) (hc : y ≤ B (428/1000) a)
    (h₃ : x+y+z ≤ 1208/1000) (h₄ : x+y+z+d ≤ 1379/1000)
    {M Q : ℝ} (h : Low M Q) :
    ∃ b, d ≤ b ∧ b ≤ M + 2*(9/100) ∧
      (b-2*(9/100)-M)*Q + 22*b*(9/100)^2 +
        (f b (9/100) x + f b (9/100) y + f b (9/100) z) ≤ 0 := by
  unfold B at hc
  by_cases d0 : d ≤ 215/1000
  · obtain ⟨hm,he⟩ := h (215/1000) (1431/10000) (by norm_num)
    refine ⟨_,d0,hm,le_trans (add_le_add le_rfl ?_) he⟩
    by_cases u0 : a ≤ 1593/3500
    · obtain ⟨s,t,hs,ht,hst,ea⟩ := interpolate (show 107/250 ≤ a by linarith) (show a ≤ 1593/3500 by linarith)
      refine segment (u := 107/250) (v := 107/125) (w := 151/125) (U := 1593/3500) (V := 5821/7000) (W := 151/125)
        (by norm_num) hy hz hs ht hst (by norm_num [f,max_def]) (by norm_num [f,max_def]) ?_ ?_ ?_ <;> linarith
    · obtain ⟨s,t,hs,ht,hst,ea⟩ := interpolate (show 1593/3500 ≤ a by linarith) (show a ≤ 1/2 by linarith)
      refine segment (u := 1593/3500) (v := 5821/7000) (w := 151/125) (U := 1/2) (V := 989/1250) (W := 1353/1250)
        (by norm_num) hy hz hs ht hst (by norm_num [f,max_def]) (by norm_num [f,max_def]) ?_ ?_ ?_ <;> linarith
  by_cases d1 : d ≤ 280/1000
  · obtain ⟨hm,he⟩ := h (280/1000) (862/10000) (by norm_num)
    refine ⟨_,d1,hm,le_trans (add_le_add le_rfl ?_) he⟩
    by_cases u0 : a ≤ 412/875
    · obtain ⟨s,t,hs,ht,hst,ea⟩ := interpolate (show 107/250 ≤ a by linarith) (show a ≤ 412/875 by linarith)
      refine segment (u := 107/250) (v := 107/125) (w := 291/250) (U := 412/875) (V := 2861/3500) (W := 291/250)
        (by norm_num) hy hz hs ht hst (by norm_num [f,max_def]) (by norm_num [f,max_def]) ?_ ?_ ?_ <;> linarith
    · obtain ⟨s,t,hs,ht,hst,ea⟩ := interpolate (show 412/875 ≤ a by linarith) (show a ≤ 1/2 by linarith)
      refine segment (u := 412/875) (v := 2861/3500) (w := 291/250) (U := 1/2) (V := 989/1250) (W := 1353/1250)
        (by norm_num) hy hz hs ht hst (by norm_num [f,max_def]) (by norm_num [f,max_def]) ?_ ?_ ?_ <;> linarith
  by_cases d2 : d ≤ 296/1000
  · obtain ⟨hm,he⟩ := h (296/1000) (721/10000) (by norm_num)
    refine ⟨_,d2,hm,le_trans (add_le_add le_rfl ?_) he⟩
    by_cases u0 : a ≤ 2111/4500
    · obtain ⟨s,t,hs,ht,hst,ea⟩ := interpolate (show 107/250 ≤ a by linarith) (show a ≤ 2111/4500 by linarith)
      refine segment (u := 107/250) (v := 819/1000) (w := 1099/1000) (U := 2111/4500) (V := 819/1000) (W := 1099/1000)
        (by norm_num) hy hz hs ht hst (by norm_num [f,max_def]) (by norm_num [f,max_def]) ?_ ?_ ?_ <;> linarith
    by_cases u1 : a ≤ 6917/14000
    · obtain ⟨s,t,hs,ht,hst,ea⟩ := interpolate (show 2111/4500 ≤ a by linarith) (show a ≤ 6917/14000 by linarith)
      refine segment (u := 2111/4500) (v := 819/1000) (w := 1099/1000) (U := 6917/14000) (V := 22303/28000) (W := 1099/1000)
        (by norm_num) hy hz hs ht hst (by norm_num [f,max_def]) (by norm_num [f,max_def]) ?_ ?_ ?_ <;> linarith
    · obtain ⟨s,t,hs,ht,hst,ea⟩ := interpolate (show 6917/14000 ≤ a by linarith) (show a ≤ 1/2 by linarith)
      refine segment (u := 6917/14000) (v := 22303/28000) (w := 1099/1000) (U := 1/2) (V := 989/1250) (W := 1353/1250)
        (by norm_num) hy hz hs ht hst (by norm_num [f,max_def]) (by norm_num [f,max_def]) ?_ ?_ ?_ <;> linarith
  by_cases d3 : d ≤ 306/1000
  · obtain ⟨hm,he⟩ := h (306/1000) (634/10000) (by norm_num)
    refine ⟨_,d3,hm,le_trans (add_le_add le_rfl ?_) he⟩
    · obtain ⟨s,t,hs,ht,hst,ea⟩ := interpolate (show 107/250 ≤ a by linarith) (show a ≤ 1/2 by linarith)
      refine segment (u := 491/1000) (v := 787/1000) (w := 1083/1000) (U := 491/1000) (V := 787/1000) (W := 1083/1000)
        (by norm_num) hy hz hs ht hst (by norm_num [f,max_def]) (by norm_num [f,max_def]) ?_ ?_ ?_ <;> linarith
  by_cases d4 : d ≤ 330/1000
  · obtain ⟨hm,he⟩ := h (330/1000) (424/10000) (by norm_num)
    refine ⟨_,d4,hm,le_trans (add_le_add le_rfl ?_) he⟩
    · obtain ⟨s,t,hs,ht,hst,ea⟩ := interpolate (show 107/250 ≤ a by linarith) (show a ≤ 1/2 by linarith)
      refine segment (u := 461/1000) (v := 767/1000) (w := 1073/1000) (U := 461/1000) (V := 767/1000) (W := 1073/1000)
        (by norm_num) hy hz hs ht hst (by norm_num [f,max_def]) (by norm_num [f,max_def]) ?_ ?_ ?_ <;> linarith
  by_cases d5 : d ≤ 345/1000
  · obtain ⟨hm,he⟩ := h (345/1000) (292/10000) (by norm_num)
    refine ⟨_,d5,hm,le_trans (add_le_add le_rfl ?_) he⟩
    · obtain ⟨s,t,hs,ht,hst,ea⟩ := interpolate (show 107/250 ≤ a by linarith) (show a ≤ 1/2 by linarith)
      refine segment (u := 389/1000) (v := 719/1000) (w := 1049/1000) (U := 389/1000) (V := 719/1000) (W := 1049/1000)
        (by norm_num) hy hz hs ht hst (by norm_num [f,max_def]) (by norm_num [f,max_def]) ?_ ?_ ?_ <;> linarith
  linarith

end FK.Cube
