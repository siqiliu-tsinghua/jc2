module

public import J2.Poles.Angle
public import J2.Path.SingleOrbit
public import J2.Cover.Full
public import J2.MomentOrder.Ceiling
public import J2.NineTwelve.Angle

/-! # The fifth order root at (260,390) and its nonzero coefficient of order 62 -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem singleVanishing {r s m D c γ k l N : ℕ}
    (h : Data r s D c m γ P Q R f J) (hz : f.rootMultiplicity z = k)
    (hl : ∀ t, t ≠ z → f.rootMultiplicity t ≤ l)
    (hγ : 0 < γ) (hc : ((γ:ℤ)-c)*m ≤ ↑(m*γ-D:ℕ)) (hd : D ≤ m*γ)
    (hk : 0 < k) (hm : k < m)
    (hi : s*D*m+D < i*m+r*D*m) (hn : i+2*(r*D) < N)
    (hw : c*l ≤ D) (hx : ((↑(r*D:ℕ)+i-↑(s*D:ℕ):ℤ)*l < D)) :
    Value (center z P) (center z Q) (r*k) N i 0 := by
  have hr : 0 < r := Nat.zero_lt_of_lt h.left
  have ht : 0 < r*m := Nat.mul_pos hr (hk.trans hm)
  have hp : AtIndex P (vertical (X^0)*Q) (r*m) N i 0 := by
    have hd' (n : ℕ) : n*D+n*(m*γ-D) = n*m*γ := by rw [← mul_add,Nat.add_sub_of_le hd,mul_assoc]
    refine MomentOrder.top_test h.table ht hγ h.source ?_ (hd' r) (hd' s) ?_
      (natDegree_X_pow _) (monic_X_pow _) ?_ (fun _ hp => (Nat.not_lt_zero _ hp).elim)
    · have := h.bound
      rw [add_mul] at this
      omega
    · rw [Nat.cast_mul,Nat.cast_mul r,mul_left_comm]
      exact mul_le_mul_of_nonneg_left hc (by simp)
    simpa only [zero_add,one_mul,mul_one,mul_add,mul_assoc,mul_left_comm,mul_comm] using
      Nat.mul_lt_mul_of_pos_left hi hr
  simp only [pow_zero,map_one,one_mul] at hp
  obtain ⟨B,T,ht',he⟩ := hp
  have hb := ht'.border_of_degree (by omega) (h.monic.pow r) (by rw [natDegree_pow,h.degree])
    (one_ne_zero (α := K)) (by rw [map_one,one_mul,h.first])
  rw [← he]
  refine ht'.select_power (by rw [hb,order_pow h.monic.ne_zero,hz]) (Nat.mul_pos hr hk)
    (Nat.mul_lt_mul_of_pos_left hm hr) hn (by simpa using h.source.multiple 1) ?_
  intro t hu _
  rw [hb,order_pow h.monic.ne_zero]
  have hb' := hl t hu
  constructor
  · exact_mod_cast (show c * (r * f.rootMultiplicity t) ≤ r * D by
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left c hb').trans hw))
  rw [Nat.cast_mul r (f.rootMultiplicity t),mul_left_comm,Nat.cast_mul r D]
  apply mul_lt_mul_of_pos_left _ (by exact_mod_cast hr)
  rw [Nat.cast_mul r D] at hx
  rcases le_total ((↑r:ℤ)*D+i-↑(s*D:ℕ)) 0 with he'|he'
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg he' (by simp)) (by exact_mod_cast h.dp)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast hb') he') hx

theorem track15 (g : Routed P Q H z 2 3 117 13 117 13 13 1 52 12 5 ⟨117,13,[]⟩) : False := by
  obtain ⟨_,_,_,_,h,_,_⟩ := Cover.full g.toBranch (γ := 14) rfl rfl
  obtain ⟨hz,hl⟩ := g.toBranch.single_orbit (l := 4) (by decide) (by decide +kernel)
  have hv := singleVanishing h hz hl (N := 300) (i := 62) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero (z^13)
  rw [hz] at hF
  obtain ⟨A,B,R,ht,hd,hr,hdiv⟩ := (h.toFace.chart hz (by decide)).contribution
    h.first h.second (h.toFace.centered _) (a := 31) (b := 3) (d := 1)
    (by decide +kernel) (by decide) rfl rfl (by decide) rfl (by decide) hF hv
  norm_num at ht
  obtain ⟨hn,he⟩ := NineTwelve.five_test ht h.jn hd hr hdiv
  exact (mul_ne_zero (by norm_num : (8:K) ≠ 0) (pow_ne_zero 2 hn)) (by simpa using he)

end J2.ThreeNinetyOne
