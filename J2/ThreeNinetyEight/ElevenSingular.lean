module

public import J2.ThreeNinetyEight.ElevenBefore

/-! # Singular leading matrices for a moving quartic -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.ExtraEleven
open Polynomial Residue Poles Minors

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q B H U V W G : Plane K} {f A Y Z : K[X]} {J z t w a b θ Λ μ ν : K}
    {M : ℕ → K[X]} {i j k h p N : ℕ}

omit [CharZero K] [IsAlgClosed K]

def order (r : Fin h) := 6+2*(r.val/4)
def total (r s : Fin h) := r.val/4+s.val/4
def rem (r s : Fin h) := r.val%4+s.val%4

def Leading (P Q F : Plane K) (j p : ℕ) (v : K) :=
  Mark P Q (y K^j*F^p) (12+2*p) v

def Early (P Q F : Plane K) (k : ℕ) :=
  ∀ ⦃j p i : ℕ⦄ ⦃v : K⦄, p ≤ k → i < 12+2*p → Mark P Q (y K^j*F^p) i v → v = 0

def Skew (P Q F : Plane K) :=
  ∀ ⦃j p : ℕ⦄ ⦃v : K⦄, p ≤ 4 → Leading P Q F j p v → (j+2*p)%4 ≠ 2 → v = 0

theorem Input.singular (s : Input P Q B f J M) (hg : Rank G 4)
    (hh : h+1 ≤ 12) (hi : i < 1024) (hv : 33*(h+1)+(h+1)*(h+1) < 3*i)
    (hs : (∑ r : Fin (h+1), order r)+(∑ r : Fin (h+1), order r) = i)
    (hk : ∀ r t : Fin (h+1), total r t ≤ k)
    (he : Early P Q G k) :
    ∃ A : Matrix (Fin (h+1)) (Fin (h+1)) K, A.det = 0 ∧
      ∀ r t, Leading P Q G (rem r t) (total r t) (A r t) := by
  have ht : Minors.Table P Q B 66 1024 h M := fun j hj => s.tab j (by omega)
  obtain ⟨D,hd,u,hu,hu'⟩ := ht.moving (Equiv.refl _) (weights G)
    (fun r => (hg.weights_rank r).bound.mono (by omega)) (hg.free _)
  let A := Matrix.of fun r t => (D r t).coeff (order r+order t)
  have eq (r t : Fin (h+1)) : order r+order t = 12+2*total r t := by
    unfold order total
    omega
  have hm (r t : Fin (h+1)) (l : ℕ) :
      Mark P Q (y K^(rem r t)*G^(total r t)) l ((D r t).coeff l) := by
    rw [rem,total,pow_add,pow_add,mul_mul_mul_comm]
    exact mark (hd r t) _
  refine ⟨A,?_,fun r t => ?_⟩
  · have ht : ∀ r t, At (order r+order t) (D r t) (A r t) := by
      intro r t
      exact first_at (X_pow_dvd_iff.mpr fun l hl =>
        he (hk r t) (by rwa [eq] at hl) (hm r t l))
    have ha := At.det ht
    rw [hs,hu'] at ha
    have hu'' := ha.coeff
    obtain ⟨R,hr,_⟩ := ha
    have hdv := (GD.xpow_cancel hu).mp (show X^i ∣ _ from ⟨R,hr⟩)
    have h₀ := s.vanish hh hi hv (by omega) hdv
    obtain ⟨W,hw⟩ := hdv
    rw [hw] at h₀ hu''
    rw [mul_left_comm] at hu''
    have h₁ := coeff_X_pow_mul W i 0
    have h₂ := coeff_X_pow_mul (u*W) i 0
    simp only [zero_add,coeff_zero_eq_eval_zero,eval_mul] at h₁ h₂
    rw [← hu'',h₂,← h₁,h₀,mul_zero]
  simp only [A,Matrix.of_apply,eq]
  exact hm r t _

theorem pivot {A : Matrix (Fin h) (Fin h) K} (ha : A.det = 0)
    (π : Fin h → Fin h) (hp : ∀ i, π (π i) = i)
    (hu : ∀ i j, i < j → A i (π j) = 0) :
    ∃ i, A i (π i) = 0 := by
  let e : Equiv.Perm (Fin h) := ⟨π,π,hp,hp⟩
  have ht : (A.submatrix id e).IsLowerTriangular := fun _ _ h => hu _ _ h
  have hv := Matrix.det_permute' e A
  rw [ha,mul_zero,Matrix.det_of_isLowerTriangular _ ht] at hv
  by_contra! hn
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hn i) hv

end J2.ThreeNinetyEight.ExtraEleven
