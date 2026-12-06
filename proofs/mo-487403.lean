import OMAStatements.S_mo_487403

open Real in
theorem OMA.solution : type_of% @OMA.S_mo_487403.main := by
  have hs := arctan_inv_2_add_arctan_inv_3
  have hd := two_mul_arctan_inv_2_sub_arctan_inv_7
  rw [arctan_inv_of_pos (by norm_num : 0 < (2 : ℝ)),
    arctan_inv_of_pos (by norm_num : 0 < (3 : ℝ))] at hs
  rw [arctan_inv_of_pos (by norm_num : 0 < (2 : ℝ)),
    arctan_inv_of_pos (by norm_num : 0 < (7 : ℝ))] at hd
  rw [arctan_one,
    show arctan 3 = 3 * π / 4 - arctan 2 by linarith,
    show arctan 7 = 2 * arctan 2 - π / 4 by linarith]
  ring
