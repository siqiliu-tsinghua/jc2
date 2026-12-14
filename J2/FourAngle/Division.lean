module

public import J2.GD.TerminalGap

/-! # Euclidean division for the octic and dodecic terminal polynomials -/

@[expose] public section
noncomputable section
namespace J2.FourAngle
open Polynomial

variable {K : Type*} [Field K] [CharZero K]
    {A B U V W H T R S D F G P Q : Polynomial K} {a b c u L : K}

omit [CharZero K] in
theorem strip {m n : ℕ} (hp : P.natDegree = m) (hm : 0 < m)
    (h : (P*Q).natDegree ≤ n) : Q.natDegree ≤ n-m := by
  by_cases hq : Q = 0
  · simp [hq]
  rw [natDegree_mul (by intro h; simp [h] at hp; omega) hq] at h
  omega

omit [CharZero K] in
theorem divide (ha : A.natDegree = 8) (hb : B.natDegree = 12) :
    ∃ U H, U.natDegree = 4 ∧ H.natDegree ≤ 7 ∧ B = U*A+H := by
  have hr := natDegree_mod_lt B (show A.natDegree ≠ 0 by omega)
  have he : B = B/A*A+B%A := by rw [mul_comm,add_comm,EuclideanDomain.mod_add_div]
  refine ⟨B/A,B%A,?_,by omega,he⟩
  have hx : (B/A*A).natDegree = 12 := by
    rw [eq_sub_of_add_eq he.symm,natDegree_sub_eq_left_of_natDegree_lt (by omega),hb]
  have hu : B/A ≠ 0 := by intro h; simp [h] at hx
  rw [natDegree_mul hu (by intro h; simp [h] at ha)] at hx
  omega

omit [CharZero K] in
theorem deg_of_product {m n : ℕ} (hp : P.natDegree = m)
    (hn : 0 < n) (h : (P*Q).natDegree = n) : Q.natDegree = n-m := by
  have h₁ : P ≠ 0 := by intro h₁; simp [h₁] at h; omega
  have h₂ : Q ≠ 0 := by intro h₂; simp [h₂] at h; omega
  rw [natDegree_mul h₁ h₂] at h
  omega

/-- Write B = U A + H and then A = U² + V. The power gap gives two
further divisions with remainders of degree at most one. -/
structure Rows (A B U H V T R S : Polynomial K) : Prop where
  du : U.natDegree = 4
  dh : H.natDegree ≤ 7
  dv : V.natDegree ≤ 3
  dt : T.natDegree ≤ 2
  dr : R.natDegree ≤ 1
  ds : S.natDegree = 1
  first : A = U^2+V
  second : B = U*A+H
  third : T = 8*H-4*U*V
  fourth : R = 3*V^2-U*T
  fifth : S = V*T-6*U*R

set_option maxHeartbeats 900000 in
theorem rows (ha : A.natDegree = 8) (hb : B.natDegree = 12)
    (hf : (A^3-B^2).natDegree = 5) : ∃ U H V T R S, Rows A B U H V T R S := by
  obtain ⟨U,H,hu,hh,he⟩ := divide ha hb
  let F := A^3-B^2
  have hF : F.natDegree = 5 := hf
  let V := A-U^2
  let T := 8*H-4*U*V
  let R := 3*V^2-U*T
  let S := V*T-6*U*R
  have he' : A = U^2+V := by unfold V; ring
  have hd : (A*(A*V-2*U*H)).natDegree ≤ 14 := by
    rw [show A*(A*V-2*U*H) = F+H^2 by unfold F V; rw [he]; ring]
    compute_degree; omega
  have hx : (A*V-2*U*H).natDegree ≤ 6 := strip ha (by decide) hd
  have hv : V.natDegree ≤ 3 := by
    have hl : (A*V).natDegree ≤ 11 := by
      have := natDegree_add_le (A*V-2*U*H) (2*U*H)
      rw [sub_add_cancel] at this
      exact this.trans (max_le (by omega) (by compute_degree; omega))
    exact strip ha (by decide) hl
  have ht : T.natDegree ≤ 2 := by
    let Z := A*V-2*U*H
    have hz : Z.natDegree ≤ 6 := hx
    have hl : (U*T).natDegree ≤ 6 := by
      rw [show U*T = 4*V^2-4*Z by unfold T Z V; ring]
      compute_degree; omega
    exact strip hu (by decide) hl
  have hr : R.natDegree ≤ 1 := by
    have hl : (16*U^2*R).natDegree ≤ 9 := by
      rw [show 16*U^2*R = 64*F-64*V^3+24*U*V*T+T^2 by
        unfold R T F V; rw [he]; ring]
      compute_degree; omega
    have hu' : (16*U^2).natDegree = 8 := by
      rw [natDegree_mul (by norm_num) (pow_ne_zero _ (by intro h; simp [h] at hu)),
        natDegree_pow,hu,natDegree_ofNat]
    exact strip hu' (by decide) hl
  refine ⟨U,H,V,T,R,S,hu,hh,hv,ht,hr,?_,he',he,rfl,rfl,rfl⟩
  have hs : (8*U*S).natDegree = 5 := by
    rw [show 8*U*S = (64*V*R-3*T^2)-192*F by unfold S R T F V; rw [he]; ring]
    have hh' : (64*V*R-3*T^2).natDegree ≤ 4 := by compute_degree; omega
    have hg : (192*F).natDegree = 5 := by
      rw [natDegree_mul (by norm_num) (by intro h; simp [h] at hF),natDegree_ofNat,hF]
    rw [natDegree_sub_eq_right_of_natDegree_lt (by omega),hg]
  have hu' : (8*U).natDegree = 4 := by
    rw [natDegree_mul (by norm_num) (by intro h; simp [h] at hu),natDegree_ofNat,hu]
  exact deg_of_product hu' (by decide) hs

end J2.FourAngle
