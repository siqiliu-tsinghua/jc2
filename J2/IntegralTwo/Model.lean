module

public import J2.IntegralAxis.Model

/-! # A quadratic and quintic pair with a square Jacobian on an integral terminal orbit -/

@[expose] public section
noncomputable section
namespace J2.IntegralTwo
open MvPolynomial IntegralAxis Residue

variable {K : Type*} [Field K] {P Q W H : Plane K} {R f : Polynomial K}
  {e p m n c k l : ℕ} {a t b z J : K}

structure QuadraticPair (p k : ℕ) (P Q : Plane K) (R : Polynomial K) (J : K) : Prop where
  degree : R.natDegree = p
  jn : J ≠ 0
  source : jac P Q = C J*(y K+along R)^(k-2)
  first : Shape 2 k P
  second : Shape 5 k Q
  width : (4*coeffX P 2*coeffX P 0-coeffX P 1^2).natDegree ≤ 2*k

local notation "D" => pderiv 0

theorem identity (h : Bound (axis 0) P 2) :
    (2:Plane K)*(D (D P)*P)-(D P)^2 =
      vertical (4*coeffX P 2*coeffX P 0-coeffX P 1^2) := by
  have he := Bound.expand_x (n := 2) h
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,one_mul,pow_one] at he
  simp only [map_sub,map_mul,map_pow,map_ofNat]
  generalize coeffX P 2 = A, coeffX P 1 = B, coeffX P 0 = H at he ⊢
  rw [he]
  have d₂ : D (2:Plane K) = 0 := by rw [← map_ofNat (MvPolynomial.C : K →+* Plane K),pderiv_C]
  norm_num [pderiv_mul,vertical_dx,x,d₂]
  ring

variable [CharZero K]

theorem discriminant_bound (h : Width p W R P 0)
    (hp : 0 < p) (hw : pderiv 1 W = x K^l) (hk : l = p*k)
    (hb : Bound (axis 0) P 2) :
    (4*coeffX P 2*coeffX P 0-coeffX P 1^2).natDegree ≤ 2*k := by
  have h₁ := h.deriv hp hw
  rw [zero_add] at h₁
  have h₂ := h₁.deriv hp hw
  have hi := ((h₂.mul h).scale 2).sub (by
    rw [show l+l+0 = l*2 by omega]
    exact h₁.pow 2 : Width p W R (D P^2) (l+l+0))
  norm_num at hi
  rw [identity hb] at hi
  have he := hi.degree hp
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [mul_left_comm p 2,← hk]
  omega

theorem model_of_bounds (h : UnitFace 2 5 m c p P Q f J)
    (hp : 0 < p) (hd : R.natDegree = p)
    (hP : Bound (axis 0) (fold R (chart p (2*m) P)) 2)
    (hQ : Bound (axis 0) (fold R (chart p (5*m) Q)) 5)
    (ho : f.rootMultiplicity 0 = 1) (he : m = p*k+1) (hk : 2 ≤ k)
    (hc : c = 2+(p*(k-2)+(p-1))) :
    ∃ F G L, QuadraticPair p k F G R L := by
  have hm : 2 ≤ m := by have := Nat.mul_pos hp (show 0 < k by omega); omega
  have h₁ := h.low
  have h₂ := h.high
  simp only [Level,dir_one,mul_one] at h₁ h₂
  have hj := chart_source hp h₁ h₂ h.a.grid h.b.grid h.equation
    (k := k-2) (by rw [add_assoc,← hc,Nat.sub_add_cancel h.bound,add_mul])
  refine ⟨_,_,_,hd,neg_ne_zero.mpr (div_ne_zero h.jn (Nat.cast_ne_zero.mpr hp.ne')),
    fold_source R hj,?_,?_,?_⟩
  · exact shape_of_bound hp hm h.low h.a he (by omega) hP
      h.first h.monic.ne_zero ho
  · exact shape_of_bound hp hm h.high h.b he (by omega) hQ
      h.second h.monic.ne_zero ho
  obtain ⟨T,hT⟩ := h.a.arc
  have hw := read_chart_zero h₁ h.a.grid hp he R hT
  exact discriminant_bound hw (l := p*k) hp (by simp [x,y,along_dy]) rfl hP

theorem model (h : UnitFace 2 5 m c p P Q f J)
    (ha : a ≠ 0) (hr : Bend p a t b R) (ht : Tie (near a t b P) (near a t b Q) 2 5 k p 1)
    (ho : f.rootMultiplicity 0 = 1) (he : m = p*k+1) (hk : 2 ≤ k)
    (hc : c = 2+(p*(k-2)+(p-1))) :
    ∃ F G L, QuadraticPair p k F G R L := by
  refine model_of_bounds h ht.ap hr.degree ?_ ?_ ho he hk hc
  · exact hr.bound ha ht.ap h.low h.a.grid (n := 2*k) (by rw [he]; ring)
      (by simpa using ht.first)
  · exact hr.bound ha ht.ap h.high h.b.grid (n := 5*k) (by rw [he]; ring)
      (by simpa using ht.second)

variable [IsAlgClosed K]

theorem four (h : Branch P Q H z 65 2 5 52 13 13 3 13 10 4) :
    ∃ (U V : Plane K) (R : Polynomial K) (J : K), QuadraticPair 3 4 U V R J := by
  obtain ⟨U,V,L,g⟩ := unit h (γ := 16) rfl (by decide) (by decide) (by decide) (by decide)
  obtain ⟨ha,hb⟩ := Cover.positive_zero h
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 1 := by omega
  obtain ⟨a,hz,hr,_⟩ := Cover.orbit h
  obtain ⟨_,_,path,_,tie⟩ := (g.toFace.chart (hr a rfl) (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 3 1) (by decide)
  obtain ⟨t,b,rfl,rfl⟩ := Sixfold.quadratic path tie (by decide)
  obtain ⟨F,G,L',hM⟩ := model g hz (cubic hz t b) tie h₀ rfl (by decide) rfl
  exact ⟨_,_,_,_,hM⟩

end J2.IntegralTwo
