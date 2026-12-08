module

public import FracTT4.Local8.Basic
public import FracTT4.Local8.Ext
public import FracTT4.Local8.Ext6_0
public import FracTT4.Local8.Ext6_1
public import FracTT4.Local8.Ext6_2
public import FracTT4.Local8.Ext6_3
public import FracTT4.Local8.Ext6_4
public import FracTT4.Local8.Ext6_5
public import FracTT4.Local8.Ext6_6
public import FracTT4.Local8.Ext6_7

@[expose] public section

namespace FracTT4.L8

theorem reps6_split : reps6 = [5040031, 5040015, 5039007, 5038991, 5007263, 5007247, 5006239] ++ ([5006223, 4515743, 4515727, 4514719, 4514703, 4482959, 845711] ++ ([844703, 844687, 812959, 812943, 321423, 320415, 288655] ++ ([5038999, 5038983, 5007255, 5007239, 5006231, 4515719, 4514711] ++ ([4514695, 4482951, 844695, 844679, 812951, 812935, 320407] ++ ([320391, 5006751, 5006735, 5005727, 4515215, 4514191, 844175] ++ ([812447, 812431, 319887, 5038471, 5006727, 4515207, 4482439] ++ ([812439, 812423, 272271, 4252567, 4252551, 58263, 5006731]))))))) := by decide +kernel

theorem ext6 : ∀ R ∈ reps6, ∀ m < 2 ^ 6, ∃ e, extOK reps7 6 R m e = true := by
  intro R hR
  rw [reps6_split] at hR
  rcases List.mem_append.1 hR with h | hR
  · exact rowsOK_sound Ext6_0.lvl R (by rw [Ext6_0.keys]; exact h)
  rcases List.mem_append.1 hR with h | hR
  · exact rowsOK_sound Ext6_1.lvl R (by rw [Ext6_1.keys]; exact h)
  rcases List.mem_append.1 hR with h | hR
  · exact rowsOK_sound Ext6_2.lvl R (by rw [Ext6_2.keys]; exact h)
  rcases List.mem_append.1 hR with h | hR
  · exact rowsOK_sound Ext6_3.lvl R (by rw [Ext6_3.keys]; exact h)
  rcases List.mem_append.1 hR with h | hR
  · exact rowsOK_sound Ext6_4.lvl R (by rw [Ext6_4.keys]; exact h)
  rcases List.mem_append.1 hR with h | hR
  · exact rowsOK_sound Ext6_5.lvl R (by rw [Ext6_5.keys]; exact h)
  rcases List.mem_append.1 hR with h | hR
  · exact rowsOK_sound Ext6_6.lvl R (by rw [Ext6_6.keys]; exact h)
  exact rowsOK_sound Ext6_7.lvl R (by rw [Ext6_7.keys]; exact hR)

/-- Every Boolean tournament on `Fin 8`, relabeled by a permutation fixing `7`, agrees on
`{0,…,6}` with a census representative. -/
theorem cov7 : CovK reps7 7 :=
  cov_step ext6 (by norm_num) <| cov_step (cov_of_rows lvl5 keys5) (by norm_num) <|
  cov_step (cov_of_rows lvl4 keys4) (by norm_num) <| cov_step (cov_of_rows lvl3 keys3) (by norm_num) <|
  cov_step (cov_of_rows lvl2 keys2) (by norm_num) <| cov_step (cov_of_rows lvl1 keys1) (by norm_num) cov_base


end FracTT4.L8
