module

public import J2.Poles.PowerMoments

/-! # Exclusion by cubic moments and the reduced double-root clock -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial

open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f S : Polynomial K} {z : K} {m n l : ℕ}

/-- In the presence of a simple root and a clock, enough cubic moments
would force the reduced clock factor to vanish at that simple root. -/
theorem PowerMoments.no_doubles (h : PowerMoments f 2 3 l) (hf : f.Monic)
    (hc : Clock m n f S 1) (hm : m < n) (hd : f.natDegree < 3*(l+1))
    (hz : f.rootMultiplicity z = 1) (ht : ∀ t, f.rootMultiplicity t ≤ 2)
    (hs : (group f 2).Nonempty) : False := by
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
  have dd : f.natDegree = 2*H.natDegree + M.natDegree := by
    rw [he,(hh.pow _).natDegree_mul hM,natDegree_pow]
  have hh' : 0 < H.natDegree := dh.symm ▸ Finset.card_pos.mpr hs
  obtain ⟨G,_,dg,hg⟩ := hc.double_reduction hh hM (by omega) he ht hl
  have dl : G.natDegree < H.natDegree := by
    have h₀ := Nat.mul_lt_mul_of_pos_right hm (show 0 < f.natDegree by omega)
    rw [dg] at h₀
    have := Nat.lt_of_mul_lt_mul_left h₀
    omega
  obtain ⟨A,c,hc,hA,ha⟩ := h.reduce (by decide) (e := 1) rfl hs he
  let d : K := (m:K)*2-n
  have hev (a : K) (ha : a ∈ group f 2) :
      d*(derivative H).eval a*M.eval a*G.eval a = 1 := by
    have hh₀ : H.eval a = 0 := by simp [H,nodes_split ha]
    have hh₁ := congrArg (eval a) hg
    simp only [eval_sub,eval_add,eval_mul,eval_natCast,eval_ofNat,eval_one,hh₀,
      mul_zero,zero_mul,add_zero,sub_zero] at hh₁
    exact hh₁
  have hdc : d*c ≠ 0 := by
    obtain ⟨a,ha⟩ := hs
    have h₀ := hev a ha
    exact mul_ne_zero (fun e => by simp [e] at h₀) hc
  have hpoly : A^3*M = C (d*c)*G := by
    apply nodes_ext (s := group f 2)
    · apply (natDegree_mul_le ..).trans_lt
      rw [natDegree_pow]
      omega
    · exact (natDegree_C_mul_le _ _).trans_lt (by omega)
    intro a h₀
    rw [eval_mul,eval_pow,eval_mul,eval_C,← ha a h₀,pow_one]
    linear_combination - (A.eval a)^3*M.eval a*hev a h₀
  have ht' := congrArg (eval z) hpoly
  rw [eval_mul,show M.eval z = 0 from hz',mul_zero,eval_mul,eval_C] at ht'
  have hg' := mul_eq_zero.mp ht'.symm |>.resolve_left hdc
  have hu := congrArg (eval z) hg
  simp [show M.eval z = 0 from hz',hg'] at hu

end J2.Poles
