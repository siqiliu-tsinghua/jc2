module

public import J2.NineTwelve.Split
public import J2.DoubleRim.Three

/-! # The corrected common row still has a controlled exterior source -/

@[expose] public section
noncomputable section
namespace J2.NineTwelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K]
    {P Q H R U V T W G A B : Plane K} {J u v w p q z a b l c d e t : K}
    {f g L M : K[X]} {m n i j k N : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

/-- The derivative in Q of a corrected Q²-P³ has only two lower terms. -/
theorem corrected (h : Expansion 2 3 F) (D : ℕ) (P Q : Plane K) :
    ∃ a b : K, localJac (↑(2*D:ℕ)) (↑(6*D:ℕ)) P (F D P Q) =
      (2*Q-MvPolynomial.C a*(x K^D*P)-MvPolynomial.C b*x K^(3*D))*
        localJac (↑(2*D:ℕ)) (↑(3*D:ℕ)) P Q := by
  induction h with
  | base =>
    refine ⟨0,0,?_⟩
    have hp := localJac_pow (↑(2*D:ℕ)) (↑(2*D:ℕ)) P P 3
    have hq := localJac_pow (↑(2*D:ℕ)) (↑(3*D:ℕ)) P Q 2
    rw [show localJac (↑(2*D:ℕ)) (↑(2*D:ℕ)) P P = 0 by unfold localJac; ring] at hp
    norm_num at hp hq
    push_cast
    rw [localJac_sub,show (6:ℤ)*D = 3*(2*D) by ring,hp,
      show (3:ℤ)*(2*D) = 2*(3*D) by ring,hq]
    simp
  | @sub F u v k h hk hw α ih =>
    obtain ⟨a,b,he⟩ := ih
    have hc := localJac_correction (i := u) (j := v)
      (E := ↑(2*D:ℕ)) (F := ↑(3*D:ℕ))
      (B := ↑(u*(2*D)+v*(3*D):ℕ)) (by push_cast;rfl)
      (T := ↑(6*D:ℕ)) (by
        rw [show 6 = k+u*2+v*3 from hw.symm,add_mul,add_mul,add_assoc,mul_assoc u,mul_assoc v]
        exact_mod_cast Nat.le_add_left _ _) P Q α
    rw [show (↑(6*D:ℕ):ℤ) - ↑(u*(2*D)+v*(3*D):ℕ) = ↑(k*D:ℕ) by
      rw [show 6 = k+u*2+v*3 from hw.symm];push_cast;ring,Int.toNat_natCast] at hc
    rw [localJac_sub,hc,he]
    by_cases hv : v = 0
    · exact ⟨a,b,by simp [hv]⟩
    obtain rfl : v = 1 := by omega
    rcases (show (u = 1 ∧ k = 1) ∨ (u = 0 ∧ k = 3) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨a+α,b,by simp;ring⟩
    exact ⟨a,b+α,by simp;ring⟩

theorem outside_jac (h : Face 2 3 12 3 24 P Q f J) (e : Expansion 2 3 F)
    (hq : Guides P 24 Q 36 36) :
    Guides P 24 (localJac 24 72 P (F 12 P Q)) 93 36 := by
  obtain ⟨a,b,he⟩ := corrected e 12 P Q
  rw [h.equation] at he
  intro w i j hw hi hp ht
  have hn : Q ≠ 0 := fun hz => pow_ne_zero 3 h.monic.ne_zero (by rw [← h.second,hz,map_zero])
  obtain ⟨l,hl⟩ := top_exists w hn
  have hu := hq hw hi hp hl
  have hk : Top w (2*Q) l := by
    rw [← map_ofNat MvPolynomial.C]
    exact hl.C_mul (by norm_num)
  have h₁ := (((bound_x K w).pow 12).mul hp.bound).C_mul a
  have h₂ := ((bound_x K w).pow (3*12)).C_mul b
  norm_num at h₁ h₂
  have h₃ : Top w (2*Q-MvPolynomial.C a*(x K^12*P)-MvPolynomial.C b*x K^(3*12)) l := by
    refine ⟨(hk.bound.sub (h₁.mono (by omega))).sub (h₂.mono (by omega)),?_⟩
    rw [map_sub,map_sub,h₁.face_zero (by omega : 12*w 0+i < l),
      h₂.face_zero (by omega : 36*w 0 < l),sub_zero,sub_zero]
    exact hk.ne
  have hx := (top_of_homogeneous (MvPolynomial.isWeightedHomogeneous_X K w 0)
    (MvPolynomial.X_ne_zero _)).pow 57
  norm_num at he
  rw [he] at ht
  have hh := ht.unique (h₃.mul (hx.C_mul h.jn))
  norm_num at hh
  omega

/-- The original equation gives divisibility by eight. The common
row at index 52 adds divisibility by six, on every exterior face. -/
theorem outside [IsAlgClosed K] (h : Face 2 3 12 3 24 P Q f J)
    (hz : f.rootMultiplicity z = 12) (ht : f.rootMultiplicity t = 3) :
    Guides P 24 Q 36 36 ∧ OuterOrders P 48 24 := by
  obtain ⟨i,hi⟩ := CommonRow.index h (z := z) (by omega) (by omega)
  obtain ⟨rfl,_⟩ := force h hz ht hi
  obtain ⟨F,g,e,u,_⟩ := hi.witness
  have hf := pow_ne_zero 2 h.monic.ne_zero
  have hu : Tall P 24 3 (f^2) := by
    refine ⟨by decide,by decide,layer_border h.first hf _,not_full_of_order hf (z := z) ?_ ?_,?_⟩
    · rw [order_pow h.monic.ne_zero,hz]; decide
    · rw [order_pow h.monic.ne_zero,hz,natDegree_pow,h.degree]; decide
    rw [natDegree_pow,h.degree]; decide
  have h₀ := hu.outer (layer_border h.second (pow_ne_zero _ h.monic.ne_zero) 36)
    h.jn (i := 57) (by decide) h.equation
  have lk := u.layer 72
  have lj := (e.jac (P := P) (r := 2) (D := 12) (q := 1) (by decide) (by decide)
    h.monic.ne_zero one_ne_zero (by rw [map_one,one_mul,h.second]) h.jn h.equation).layer 96
  norm_num at lk lj
  have hr : RowRel 24 (39-3) (f^2) (C (2*J)*f^3) := by
    simpa using scaled_rel 12 2 3 (1:K) (2*J) f
  have hd : Guides P 24 (localJac 24 72 P (F 12 P Q)) (24+72-3) (39-3) :=
    outside_jac h e h₀.1
  rw [map_mul] at hr
  have hg := hu.guide lk lj hr hd
  refine ⟨h₀.1,by decide,?_,?_⟩
  · apply MvPolynomial.mem_support_iff.mpr
    rw [← border_coeff,h.first,show 48 = (f^2).natDegree by
      rw [natDegree_pow,h.degree],coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hf
  intro w a hw hx ha hp b
  have hi := (h₀.2 hw hx ha hp b).2
  have hj := hu.divides hg lk lj hd hw hx ha hp b
  omega

end J2.NineTwelve
