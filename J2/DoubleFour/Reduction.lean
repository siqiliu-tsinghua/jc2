module

public import J2.DoubleFour.Rows
public import J2.Poles.DoubleMoments
public import J2.GD.Positive.Normalize

/-! # The missing coefficient in the four-moment interpolation -/

@[expose] public section
noncomputable section
namespace J2.DoubleFour
open Polynomial Poles

variable {K : Type*} [Field K] {d : ℕ} {A M G H : Polynomial K} {c b : K}
    {f S : Polynomial K} {z : K}

open scoped Classical

/-- Interpolation is short by one coefficient at equality. Subtract a
multiple of H first and recover that coefficient at a simple root. -/
theorem interpolate {s : Finset K} (hh : H = nodes s) (hs : s.Nonempty)
    (hm : M.Monic) (hg : G.natDegree < H.natDegree)
    (hd : 3*A.natDegree+M.natDegree ≤ H.natDegree)
    (hz : M.IsRoot z) (hc : c ≠ 0) (hb : bracket H M G = 1)
    (hv : ∀ t ∈ s, A.eval t ^ 3*M.eval t = c*G.eval t) :
    A ≠ 0 ∧ 3*A.natDegree+M.natDegree = H.natDegree ∧
      A^3*M = C (A.leadingCoeff^3)*H+C c*G := by
  let B := A^3*M
  let u := B.coeff H.natDegree
  have hH : H.Monic := hh.symm ▸ nodes_monic _
  have ht : H.natDegree = s.card := by rw [hh,nodes_degree]
  have hp := Finset.card_pos.mpr hs
  have hB : B.natDegree ≤ H.natDegree :=
    (natDegree_mul_le ..).trans (by rw [natDegree_pow]; exact hd)
  have he : B-C u*H = C c*G := by
    apply nodes_ext (s := s)
    · suffices (B-C u*H).natDegree ≤ H.natDegree-1 by omega
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rw [coeff_sub,coeff_C_mul]
      rcases (show H.natDegree ≤ i by omega).eq_or_lt with rfl|hi'
      · rw [hH.coeff_natDegree,mul_one]; exact sub_self _
      rw [coeff_eq_zero_of_natDegree_lt (hB.trans_lt hi'),
        coeff_eq_zero_of_natDegree_lt hi',mul_zero,sub_zero]
    · exact (natDegree_C_mul_le _ _).trans_lt (by omega)
    intro t htt
    have hx : H.eval t = 0 := by rw [hh,nodes_split htt]; simp
    simp only [B,eval_sub,eval_mul,eval_C,eval_pow,hx,mul_zero,sub_zero,hv t htt]
  have hu : u ≠ 0 := by
    intro heq
    rw [heq,map_zero,zero_mul,sub_zero] at he
    have ht' := congrArg (eval z) he
    simp only [B,eval_mul,eval_C,show M.eval z = 0 from hz,mul_zero] at ht'
    have hx := (mul_eq_zero.mp ht'.symm).resolve_left hc
    have h := congrArg (eval z) hb
    simp [bracket,hx,show M.eval z = 0 from hz] at h
  have ha : A ≠ 0 := by
    intro e
    apply hu
    simp [u,B,e]
  have hd' := le_antisymm hB (le_natDegree_of_ne_zero hu)
  have hl : u = A.leadingCoeff^3 := by
    unfold u
    rw [← hd',coeff_natDegree]
    simp [B,leadingCoeff_mul,leadingCoeff_pow,hm.leadingCoeff]
  refine ⟨ha,?_,?_⟩
  · unfold B at hd'
    rwa [natDegree_mul (pow_ne_zero _ ha) hm.ne_zero,natDegree_pow] at hd'
  rw [← hl,add_comm]
  exact sub_eq_iff_eq_add.mp he

theorem normalize (hg : G ≠ 0) (ha : A ≠ 0)
    (he : A^3*M = C (A.leadingCoeff^3)*H+C c*G) (hb : bracket H M G = 1) :
    ∃ b c' : K, b ≠ 0 ∧ bracket ((GD.unitLeading A)^3*M+C c'*GD.unitLeading G)
      M (GD.unitLeading G) = C b := by
  let u := A.leadingCoeff⁻¹
  let v := G.leadingCoeff
  have hu : u^3*A.leadingCoeff^3 = 1 := by
    rw [← mul_pow,inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr ha),one_pow]
  have hv : v ≠ 0 := leadingCoeff_ne_zero.mpr hg
  have h₁ : (GD.unitLeading A)^3*M+C (-(u^3*c*v))*GD.unitLeading G = H := by
    unfold GD.unitLeading
    rw [mul_pow,mul_right_comm _ _ M,he,← map_pow]
    change (_*H+C c*G)*C (u^3)+C (-(u^3*c*v))*(G*C v⁻¹) = _
    rw [map_neg,map_mul,map_mul]
    have h₂ : C (u^3)*C (A.leadingCoeff^3) = (1:Polynomial K) := by rw [← map_mul,hu,map_one]
    have h₃ : C v*C v⁻¹ = (1:Polynomial K) := by rw [← map_mul,mul_inv_cancel₀ hv,map_one]
    linear_combination H*h₂ - C (u^3)*C c*G*h₃
  refine ⟨v⁻¹,-(u^3*c*v),inv_ne_zero hv,?_⟩
  rw [h₁,GD.unitLeading,mul_comm G,bracket,derivative_C_mul]
  unfold bracket at hb
  linear_combination C v⁻¹*hb

open scoped Classical in
theorem reduce [CharZero K] [IsAlgClosed K] (h : PowerMoments f 2 3 4) (hf : f.Monic)
    (hd : f.natDegree = 15) (hc : Clock 4 5 f S 1) (hz : f.rootMultiplicity z = 1)
    (ht : ∀ t, f.rootMultiplicity t ≤ 2) (hs : (group f 2).Nonempty) :
    ∃ (d : ℕ) (A M G : Polynomial K) (c b : K), (5 ≤ d ∧ d ≤ 7) ∧
      A.Monic ∧ M.Monic ∧ G.Monic ∧ A.natDegree = d-5 ∧ M.natDegree = 15-2*d ∧
      G.natDegree = d-3 ∧ b ≠ 0 ∧ bracket (A^3*M+C c*G) M G = C b := by
  obtain ⟨M,hM,he,ho⟩ := group_factor hf (by decide : 0 < 2)
  let H := nodes (group f 2)
  have hh : H.Monic := nodes_monic _
  have dh : H.natDegree = (group f 2).card := nodes_degree _
  have hl : ∀ t, M.rootMultiplicity t ≤ 1 := by
    intro t
    rw [ho]
    have := ht t
    split <;> omega
  have hz' : M.IsRoot z := (rootMultiplicity_pos hM.ne_zero).mp (by simp [ho,hz])
  have hp : 0 < M.natDegree := lt_of_lt_of_le
    ((rootMultiplicity_pos hM.ne_zero).mpr hz') (order_le_degree M z)
  have dd : 15 = 2*H.natDegree + M.natDegree := by
    rw [← hd,he,(hh.pow _).natDegree_mul hM,natDegree_pow]
  have hn := h.count (by decide) hs
  obtain ⟨G,_,dg,hg⟩ := hc.double_reduction hh hM (by omega) he ht hl
  have hG : G ≠ 0 := ne_zero_of_natDegree_gt (show 0 < G.natDegree by omega)
  have hb : bracket H M G = 1 := by
    norm_num at hg
    unfold bracket
    linear_combination hg
  obtain ⟨A,c,hc,hA,ha⟩ := h.reduce (by decide) (e := 1) rfl hs he
  have hv (t : K) (ht' : t ∈ group f 2) : A.eval t ^ 3*M.eval t = (3*c)*G.eval t := by
    have h₀ : H.eval t = 0 := by simp [H,nodes_split ht']
    have h₁ := congrArg (eval t) hb
    simp [bracket,h₀] at h₁
    rw [← ha t ht',pow_one]
    linear_combination -(A.eval t)^3*M.eval t*h₁
  obtain ⟨h₁,h₂,h₃⟩ := interpolate (H := H) rfl hs hM (by omega) (by omega)
    hz' (by norm_num [hc] : 3*c ≠ 0) hb hv
  obtain ⟨b,c',hb',hv'⟩ := normalize hG h₁ h₃ hb
  exact ⟨H.natDegree,_,_,_,c',b,by omega,GD.unit_monic h₁,hM,GD.unit_monic hG,
    by rw [GD.unit_degree h₁]; omega,by omega,by rw [GD.unit_degree hG]; omega,hb',hv'⟩

end J2.DoubleFour
