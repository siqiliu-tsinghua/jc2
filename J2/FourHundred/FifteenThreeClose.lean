module

public import J2.FourHundred.FifteenThreeIdentity

/-! # A degree six polynomial cannot contain a quartic square as a factor -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

variable [CharZero K] {τ h s r c A V W : K[X]}

omit [CharZero K] in
theorem Degrees.low_terms (d : Degrees τ h s r c)
    (ha : A.natDegree ≤ 1) (hv : V.natDegree ≤ 3) :
    (restOne τ h A).natDegree ≤ 1 ∧ (restTwo τ h s r c A V).natDegree ≤ 5 := by
  obtain ⟨ht,hh,hs,hr,hc⟩ := d
  constructor
  · unfold restOne
    compute_degree; omega
  · unfold restTwo
    compute_degree; omega

omit [CharZero K] in
theorem Degrees.eliminate (d : Degrees τ h s r c)
    (ha : A.natDegree ≤ 1) (hv : V.natDegree ≤ 3)
    (hn : firstSlot τ h s r c A V W ≠ 0)
    (h₁ : (firstSlot τ h s r c A V W).natDegree ≤ 0)
    (h₂ : (secondSlot τ h s r c A V W).natDegree = 6) : False := by
  have hr := d.sharp
  have hh := d.constant
  have nr := ne_zero_of_natDegree_gt (show 0 < r.natDegree by omega)
  have nh : h ≠ 0 := by
    rintro rfl
    simp only [firstSlot,restOne,zero_mul,zero_pow (by decide : 3 ≠ 0),mul_zero,
      add_zero] at hn h₁
    rw [natDegree_mul nr (right_ne_zero_of_mul hn)] at h₁
    omega
  obtain ⟨hd,he⟩ := d.low_terms ha hv
  let I := firstSlot τ h s r c A V W
  let II := secondSlot τ h s r c A V W
  let U := (I-restOne τ h A)*r+h*restTwo τ h s r c A V
  have hu : U.natDegree ≤ 5 := by
    change I.natDegree ≤ 0 at h₁
    unfold U
    compute_degree; omega
  have hn₂ : II ≠ 0 := ne_zero_of_natDegree_gt (by rw [show II.natDegree = _ from h₂]; decide :
    0 < II.natDegree)
  have hm : (h*II).natDegree = 6 := by
    rw [natDegree_mul nh hn₂,show II.natDegree = _ from h₂]; omega
  have hi : U-h*II = (factorL h s c A V+45*h^2)*r^2 := by
    unfold U I II firstSlot secondSlot
    ring
  have hg : ((factorL h s c A V+45*h^2)*r^2).natDegree = 6 := by
    rw [← hi,natDegree_sub_eq_right_of_natDegree_lt (by omega),hm]
  by_cases hl : factorL h s c A V+45*h^2 = 0
  · rw [hl,zero_mul,natDegree_zero] at hg
    contradiction
  rw [natDegree_mul hl (pow_ne_zero _ nr),natDegree_pow] at hg
  omega

theorem System.impossible (w : System P Q J) : False := by
  obtain ⟨τ,h,s,r,c,e⟩ := w.sextic
  have t := w.input e
  have ht := e.tau
  have k := w.mirror
  obtain ⟨a,b,v,z,u,hm⟩ := k.matching
  obtain ⟨h₁,hn⟩ := k.minus_one hm
  have h₂ := k.minus_three hm
  have l := slot_one t a b v z u
  have m := slot_two t a b v z u
  have nz : (6561:K[X]) ≠ 0 := by norm_num
  have nz' : (27:K[X]) ≠ 0 := by norm_num
  have hd : (6561:K[X]).natDegree = 0 := by norm_num
  have hd' : (27:K[X]).natDegree = 0 := by norm_num
  have nn := right_ne_zero_of_mul (l.symm.trans_ne (mul_ne_zero nz hn))
  apply e.toDegrees.eliminate (A:=C a*X) (V:=C v*X^3) (by compute_degree)
    (by compute_degree) nn
  · have he := congrArg Polynomial.natDegree l
    rw [natDegree_mul nz hn,natDegree_mul nz' nn,hd,hd'] at he
    omega
  · have du : (τ*coeffX (model (back 6 P) a b v z u) 11).natDegree ≤ 1 := by
      compute_degree; omega
    have dv : (coeffX (model (back 6 P) a b v z u) 13+
        τ*coeffX (model (back 6 P) a b v z u) 11).natDegree = 6 := by
      rw [natDegree_add_eq_left_of_natDegree_lt (by omega),h₂]
    have ne := ne_zero_of_natDegree_gt (lt_of_lt_of_eq (by decide : 0 < 6) dv.symm)
    have nn' := right_ne_zero_of_mul (m.symm.trans_ne (mul_ne_zero nz ne))
    have he := congrArg Polynomial.natDegree m
    rw [natDegree_mul nz ne,natDegree_mul nz' nn',hd,hd'] at he
    omega

end J2.FourHundred.FifteenThree
