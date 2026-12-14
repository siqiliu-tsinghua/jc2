module

public import J2.FourAngle.Square

/-! # The three-moment obstruction without a normal form -/

@[expose] public section
noncomputable section
namespace J2.FourAngle
open Polynomial

variable {K : Type*} [Field K] [CharZero K]
    {A B U V W H T R S D F G P Q : Polynomial K} {a b c u L : K}

/-- The three zero moments of D B/A would give a constant remainder
when D V is divided by U. -/
theorem Rows.constant (h : Rows A B U H V T R S) (ha : A.natDegree = 8)
    (hd : D.natDegree = 2) (hp : P.natDegree ≤ 4) (hdv : A ∣ D*B-P) :
    ∃ c : K, U ∣ D*V-C c := by
  have h₀ : A ∣ D*H-P := by
    convert dvd_sub hdv (dvd_mul_right A (D*U)) using 1
    rw [h.second]; ring
  obtain ⟨I,hI⟩ := h₀
  have h₁ : I.natDegree ≤ 1 := by
    have hh := h.dh
    have hw : (A*I).natDegree ≤ 9 := by rw [← hI]; compute_degree; omega
    exact strip ha (by decide) hw
  have h₂ : (D*V-2*U*I).natDegree ≤ 0 := by
    have ht := h.dt
    have hv := h.dv
    have hw : (4*U*(D*V-2*U*I)).natDegree ≤ 4 := by
      rw [show 4*U*(D*V-2*U*I) = 8*P+8*V*I-D*T by
        rw [h.third]
        have hx := hI
        rw [h.first] at hx
        linear_combination 8*hx]
      compute_degree; omega
    have hu : (4*U).natDegree = 4 := by
      rw [natDegree_mul (by norm_num) (by intro h₀; have := h.du; simp [h₀] at this),
        natDegree_ofNat,h.du]
    exact strip hu (by decide) hw
  obtain ⟨c,hc⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero h₂)
  exact ⟨c,2*I,by rw [hc]; ring⟩

theorem Rows.factor (h : Rows A B U H V T R S) (hd : D.natDegree = 2)
    (hv : U ∣ D*V-C c) : ∃ W, W.natDegree = 2 ∧ V = R*W := by
  obtain ⟨I,hI⟩ := hv
  have h₁ : D*R-3*C c*V = 0 := by
    have h₂ : U ∣ D*R-3*C c*V :=
      ⟨3*I*V-D*T,by rw [h.fourth]; linear_combination 3*V*hI⟩
    by_contra hn
    have ht := h.dr
    have hl := h.dv
    have hw : (D*R-3*C c*V).natDegree ≤ 3 := by compute_degree; omega
    have := natDegree_le_of_dvd h₂ hn
    have := h.du
    omega
  have hc : 3*C c ≠ 0 := by
    intro hz
    rw [hz,zero_mul,sub_zero] at h₁
    exact mul_ne_zero (by intro h₀; simp [h₀] at hd) h.nonzero h₁
  have hs : (3:K)*c ≠ 0 := by
    intro he
    exact hc (by rw [← map_ofNat C 3,← map_mul,he,map_zero])
  refine ⟨C (3*c)⁻¹*D,by rw [natDegree_C_mul (inv_ne_zero hs),hd],?_⟩
  rw [show R*(C (3*c)⁻¹*D) = C (3*c)⁻¹*(D*R) by ring,sub_eq_zero.mp h₁,
    ← map_ofNat C 3,← map_mul,← mul_assoc,← map_mul,inv_mul_cancel₀ hs,map_one,one_mul]

/-- No quadratic weight can leave three successive missing coefficients
at the first possible term of an octic 2:3 angle. -/
theorem obstruction [IsAlgClosed K] {b : ℕ} (h : EndForm 2 3 4 b A B u L)
    (hl : L ≠ 0) (hd : D.natDegree = 2) (hp : P.natDegree ≤ 4)
    (hdv : A ∣ D*B-P) : False := by
  have hf := (h.power_gap (by decide) (by decide) (by decide) hl).2
  rw [h.da,h.db] at hf
  obtain ⟨_,_,_,_,_,_,r⟩ := rows h.da h.db (by rw [← natDegree_neg (A^3-B^2),neg_sub]; omega)
  obtain ⟨_,hc⟩ := r.constant h.da hd hp hdv
  obtain ⟨_,hw,he⟩ := r.factor hd hc
  exact r.no_quadratic hw he

end J2.FourAngle
