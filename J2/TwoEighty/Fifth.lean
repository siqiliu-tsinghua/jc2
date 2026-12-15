module

public import J2.Octic.Critical

/-! # The octic and decic cannot have a common critical fiber -/

@[expose] public section
noncomputable section
namespace J2.TwoEighty
open Polynomial Octic

variable {K : Type*} [Field K] {P Q : Plane K} {J : K}
  {h a b c d e m : Polynomial K}

variable {g9 g8 g7 g6 g5 g4 g3 g2 g1 g0 : K}

variable [CharZero K] [IsAlgClosed K]

set_option maxHeartbeats 1400000 in
theorem no_model (g : Degrees h a b c d e)
    (v : Model Q h a b c d e J) (hj : J ≠ 0) : False := by
  obtain ⟨g8,g6,g4,g2,g0,f⟩ := even g v
  have u := laws g v f
  obtain ⟨z,hh,ha,hb,hc,hd,he⟩ := critical u (nonzero u v f hj)
  have h₂ : (slice (jac (form h a b c d e) Q) 2).eval z = 0 := by
    rw [bracket]
    norm_num [Finset.sum_range_succ,p,f.q3,f.q2,f.q1,f.q0,derivative_mul,derivative_pow,
      map_ofNat,hh,ha,hb,hc,hd,he]
  rw [v.source.2,eval_mul,eval_C,eval_pow,eval_X] at h₂
  have hz : z = 0 := by simpa using (mul_eq_zero.mp h₂).resolve_left hj
  have h₀ : (slice (jac (form h a b c d e) Q) 0).eval z = 0 := by
    rw [bracket]
    norm_num [Finset.sum_range_succ,p,f.q1,f.q0,derivative_mul,derivative_pow,
      map_ofNat,hh,ha,hb,hc,hd,he]
  rw [hz,slice_border] at h₀
  exact v.origin h₀

theorem fifth {H : Plane K} {z : K} (h : Branch P Q H z 56 4 5 42 14 7 2 14 5 6) :
    False := by
  obtain ⟨_,_,_,_,_,_,_,_,t⟩ := Octic.input h
  obtain ⟨_,_,u⟩ := make t
  obtain ⟨_,_,v⟩ := normalize u
  obtain ⟨_,_,_,_,_,_,_,_,hj,g,w⟩ := model v
  exact no_model g w hj

end J2.TwoEighty
