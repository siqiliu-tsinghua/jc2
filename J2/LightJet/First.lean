module

public import J2.LightJet.Tangent
public import J2.Residue.SimplePole

/-! # Removing both initial rows of the residue by one spectral shift -/

@[expose] public section
noncomputable section
namespace J2.LightJet
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K]
    {P Q U V R S H G : Plane K} {A B D F L M W : Polynomial K}
    {v z J d : K} {i m n N : ℕ}

open MvPolynomial (pderiv pderiv_mul pderiv_comm)

def first (P : Plane K) : Polynomial K := border (pderiv 0 P)

def Flat (P : Plane K) : Prop := (border P).natDegree = 0 ∧ (first P).natDegree = 0

def Cleared (P Q : Plane K) : Prop := ∃ H, Flat (Q-P*H)

section
omit [CharZero K]
theorem coeff (P : Plane K) (j : ℕ) : (first P).coeff j = entry P 1 j := by
  rw [first,border_coeff]
  simpa [entry] using entry_dx P 0 j

theorem mul (P Q : Plane K) : first (P*Q) = first P*border Q+border P*first Q := by
  simp [first]; ring

theorem padded (P : Plane K) : first (x K^2*P) = 0 := by
  ext j
  rw [coeff,entry_x_pow_mul (by decide),coeff_zero]

theorem at_zero (P : Plane K) : first (vertical (border P)) = 0 := by
  ext j
  rw [coeff,← slice_coeff,slice_vertical,coeff_C,ite_eq_right (by decide),coeff_zero]

theorem lift_zero (H : Polynomial K) : first (vertical H) = 0 := by
  simpa using at_zero (vertical H)

theorem Flat.mul (h : Flat P) (g : Flat Q) : Flat (P*Q) := by
  obtain ⟨h₁,h₂⟩ := h
  obtain ⟨g₁,g₂⟩ := g
  unfold Flat
  rw [map_mul,LightJet.mul]
  constructor <;> apply Nat.eq_zero_of_le_zero <;> compute_degree <;> omega

theorem Cleared.mul (h : Cleared P Q) (g : Flat G) : Cleared P (G*Q) := by
  obtain ⟨H,hH⟩ := h
  exact ⟨G*H,by rw [show G*Q-P*(G*H) = G*(Q-P*H) by ring]; exact g.mul hH⟩

theorem cleared (he : border Q = border P*L+C z) (hh : first Q = first P*L+border P*M) :
    Cleared P Q := by
  refine ⟨vertical L+x K*vertical M,?_⟩
  have hx : first (x K) = 1 := by simp [first,x]
  have h₁ : border (Q-P*(vertical L+x K*vertical M)) = C z := by
    simp [he]
  have h₂ : first (Q-P*(vertical L+x K*vertical M)) = 0 := by
    have hsub (P Q : Plane K) : first (P-Q) = first P-first Q := by simp [first]
    have hadd (P Q : Plane K) : first (P+Q) = first P+first Q := by simp [first]
    rw [hsub,mul,hadd,mul,hx,lift_zero,lift_zero,hh]
    simp
  simp [Flat,h₁,h₂]

end

theorem select (ha : (border P).natDegree = 2) (hb : (border Q).natDegree = 3)
    (hj : x K^2 ∣ jac P Q) : ∃ d : K, Cleared (P+MvPolynomial.C d) Q := by
  obtain ⟨J,hJ⟩ := hj
  have h₁ := congrArg border hJ
  simp only [jac,map_sub,map_mul,border_dy,map_pow,border_x,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,sub_eq_zero] at h₁
  change first P*derivative (border Q) = derivative (border P)*first Q at h₁
  have h₂ := congrArg first hJ
  rw [padded] at h₂
  unfold first jac at h₂
  simp only [map_sub,pderiv_mul,map_add,map_mul,border_dy] at h₂
  rw [pderiv_comm 0 1 Q,pderiv_comm 0 1 P,border_dy,border_dy] at h₂
  obtain ⟨W,hw,hv⟩ := tangent ha hb h₁ (M := first (pderiv 0 P))
    ⟨first (pderiv 0 Q),by unfold first; linear_combination h₂⟩
  obtain ⟨d,t,H,he⟩ := value ha hb
  refine ⟨d,cleared (L := H) (z := t) (M := W*derivative H) ?_ ?_⟩
  · simpa using he
  have he' := congrArg derivative he
  simp only [derivative_mul,map_add,derivative_C,add_zero] at he'
  rw [show first (P+MvPolynomial.C d) = first P by simp [first],hw,hv,he',map_add,border_C]
  ring

end J2.LightJet
