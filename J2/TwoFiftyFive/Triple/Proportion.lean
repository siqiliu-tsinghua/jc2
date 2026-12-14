module

public import J2.TwoFiftyFive.Triple.System

/-! # Proportional remainders for the triple phase -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Triple
open Polynomial

variable {F : Type*} [Field F] {n d l g : ℕ} {p : Bool}
  {T D L G : Polynomial F} {r c u : F}

/-- The clock determines the square of the derivative modulo the triple factor.
This removes two powers of D and L from the independent phase equation. -/
theorem System.congr (h : System n d l g p T D L G r u c) :
    T ∣ C (u^2)*(line r p ^ 7*D^4*L)-C (49*c)*G^2 := by
  let A := 7*derivative T*D*L*G
  let B := 3*derivative D*L*G-D*derivative L*G-5*D*L*derivative G
  have hub : C u = A + T*B := by rw [← h.eqn]; unfold bracket A B; ring
  obtain ⟨V,hV⟩ := h.phase
  unfold amplitudePoly at hV
  rw [map_pow,hub,map_mul,map_ofNat]
  refine ⟨B*(2*A+T*B)*(line r p ^ 7*D^4*L) + 49*V*G^2, ?_⟩
  unfold A
  linear_combination 49*G^2*hV

theorem System.proportional (h : System n d l g p T D L G r u c)
    {U V : Polynomial F} (hU : T ∣ G^2-U) (hV : T ∣ line r p ^ 7*D^4*L-V)
    (hu : U.natDegree < n) (hv : V.natDegree < n) (i j : ℕ) :
    U.coeff i * V.coeff j - U.coeff j * V.coeff i = 0 := by
  have hdv : T ∣ C (u^2)*V-C (49*c)*U := by
    have H := dvd_add (dvd_sub h.congr (dvd_mul_of_dvd_right hV (C (u^2))))
      (dvd_mul_of_dvd_right hU (C (49*c)))
    convert H using 1
    ring
  have eq : C (u^2)*V-C (49*c)*U = 0 := by
    by_contra hn
    have hdeg := natDegree_le_of_dvd hdv hn
    rw [h.dt] at hdeg
    exact (not_lt_of_ge hdeg) ((natDegree_sub_le ..).trans_lt (max_lt
      ((natDegree_C_mul_le ..).trans_lt hv) ((natDegree_C_mul_le ..).trans_lt hu)))
  have he (k : ℕ) : u^2*V.coeff k - 49*c*U.coeff k = 0 := by
    simpa only [coeff_sub,coeff_zero,coeff_C_mul] using congrArg (fun Q : Polynomial F => Q.coeff k) eq
  apply mul_left_cancel₀ (pow_ne_zero 2 h.source)
  linear_combination U.coeff i * he j - U.coeff j * he i

end J2.TwoFiftyFive.Triple
