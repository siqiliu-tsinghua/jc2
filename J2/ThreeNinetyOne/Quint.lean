module

public import J2.Orbit363.Moments
public import J2.OneEighty.QuintColumn
public import J2.Poles.WeightValue
public import J2.Path.Covered
public import J2.Poles.Angle
public import J2.Cover.Full
public import J2.MomentOrder.Ceiling

/-! # The unramified quintuple terminal has a nonzero first residue -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

omit [IsAlgClosed K] in
theorem quintFull {A B S T U V W : K[X]} (p : Orbit363.Rows A B S T U V W J) :
    T.coeff 4 ≠ 0 := by
  intro hh
  have hs := p.ds
  have hs' : S ≠ 0 := by intro h; simp [h] at hs
  have ht : T.natDegree ≤ 3 := Nat.le_of_lt_succ (GD.degree_drop p.dt hh (by decide))
  have hu : U.natDegree ≤ 1 := by
    by_cases hz : U = 0
    · simp [hz]
    have hd : (4*(S*U)).natDegree ≤ 6 := by
      have := p.dv
      rw [show 4*(S*U) = V+3*T^2 by rw [p.eqV]; ring]
      compute_degree; omega
    rw [natDegree_mul (by norm_num) (mul_ne_zero hs' hz),natDegree_mul hs' hz] at hd
    omega
  have hv : V = 0 := by
    by_contra hz
    have hd : (3*(S*V)).natDegree ≤ 4 := by
      have := p.dw
      rw [show 3*(S*V) = W-2*T*U by rw [p.eqW]; ring]
      compute_degree; omega
    rw [natDegree_mul (by norm_num) (mul_ne_zero hs' hz),natDegree_mul hs' hz] at hd
    omega
  have hx : U = 0 := by
    by_contra hz
    have he : 4*(S*U) = 3*T^2 := by
      rw [← mul_assoc]
      exact sub_eq_zero.mp (p.eqV.symm.trans hv)
    have hn : T ≠ 0 := by
      intro h
      exact mul_ne_zero (by norm_num : (4 : K[X]) ≠ 0) (mul_ne_zero hs' hz) (by rw [he,h]; simp)
    have hw := p.dw
    rw [p.eqW,hv,mul_zero,add_zero,natDegree_mul (mul_ne_zero (by norm_num) hn) hz,
      natDegree_mul (by norm_num) hn] at hw
    have hd : (4*(S*U)).natDegree ≤ 2 := by
      rw [he]
      compute_degree; omega
    rw [natDegree_mul (by norm_num) (mul_ne_zero hs' hz),natDegree_mul hs' hz] at hd
    omega
  exact p.nonzero (by rw [← p.value,p.eqW,hx,hv]; simp)

omit [IsAlgClosed K] in
theorem quintResidue {A B : K[X]} (h : EndForm 2 3 5 1 A B a J)
    (ha : a ≠ 0) (hj : J ≠ 0) (hv : Amplitude A B 0) : False := by
  have g := h.normalize ha
  obtain ⟨_,_,_,_,_,r⟩ := Orbit363.rows g (by simp [ha,hj])
  apply quintFull r
  apply r.zero
  rw [mul_comm B]
  obtain ⟨R,hd,hr,he⟩ := hv.scale (a^3)⁻¹
  refine ⟨R,?_,?_,?_⟩
  · rwa [natDegree_mul_C (inv_ne_zero (pow_ne_zero _ ha))]
  · rw [natDegree_mul_C (inv_ne_zero (pow_ne_zero _ ha)),hr,mul_zero,zero_mul,zero_mul]
  refine dvd_trans ?_ he
  exact ⟨C (a^2),by rw [mul_assoc,← map_mul,inv_mul_cancel₀ (pow_ne_zero _ ha),map_one,mul_one]⟩

theorem track13 (g : Routed P Q H z 2 3 104 26 104 26 13 3 26 10 5 ⟨104,13,[]⟩) : False := by
  obtain ⟨U,V,_,_,h,hU,hV⟩ := Cover.full g.toBranch (γ := 16) rfl rfl
  have hp : AtIndex U (vertical (X^0)*V) (2*26) 170 30 0 :=
    MomentOrder.top_test h.table (by decide) (by decide) h.source (by decide)
      (E' := 780) rfl (F' := 1170) rfl (by decide) (natDegree_X_pow _) (monic_X_pow _)
      (by decide) (fun _ hp => (Nat.not_lt_zero _ hp).elim)
  simp only [pow_zero,map_one,one_mul] at hp
  obtain ⟨x,hx,hv⟩ := g.toBranch.covered_zero h.toFace hU hV (a := 1) (l := 2) hp
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨F,hF,hn⟩ := order_factor h.monic.ne_zero x
  rw [hx] at hF
  obtain ⟨A,B,R,ht,hd,hr,hdiv⟩ := (h.toFace.chart hx (by decide)).contribution
    h.first h.second (h.toFace.centered _) (a := 5) (b := 1) (d := 1)
    (by decide +kernel) (by decide) rfl rfl (by decide) rfl (by decide) hF hv
  exact quintResidue ht hn (by simp [h.jn]) (Amplitude.of_lead ht.da (by decide) hd hr hdiv)

end J2.ThreeNinetyOne
