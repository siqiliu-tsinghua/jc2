module

public import J2.Residue.CarryPowers
public import J2.Residue.Linear

/-! # The first nonzero moments are unchanged by translations of positive order -/

@[expose] public section
noncomputable section
namespace J2.Residue
open MvPolynomial

variable {K : Type*} [Field K] {P Q U V : Plane K} {z v : K}
    {a r s c k p q i j m N d t : ℕ}

/-- All moments up to degree `d` vanish at the orders strictly below `i`. -/
def Before (P Q : Plane K) (m N i d : ℕ) : Prop :=
  ∀ j < i, ∀ p ≤ d, Value P (y K^p*Q) m N j 0

namespace Before

theorem translate (h : Before P Q m N i d) (hi : i < N) (hi' : 0 < i) (ha : 0 < a) (z : K)
    (hp : p+q ≤ d) (hj : j ≤ i)
    (hv : Value P (y K^(p+q)*Q) m N j v) :
    Value P (shiftY a z^p*(y K^q*Q)) m N j v := by
  induction p generalizing q j v with
  | zero => simpa using hv
  | succ p ih =>
    have u := ih (q:=q+1) (by omega) hj (by
      rw [show p+(q+1) = p+1+q by omega]
      exact hv)
    have e : Value P (C z*(x K^a*(shiftY a z^p*(y K^q*Q)))) m N j 0 := by
      by_cases he : a ≤ j
      · have w := ih (q:=q) (j:=j-a) (by omega) (by omega)
          (h _ (by omega) _ (by omega))
        simpa [Nat.sub_add_cancel he] using w.pad z a
      · have w := (ih (q:=q) (j:=0) (by omega) (by omega)
          (h _ (by omega) _ (by omega))).pad z a
        obtain ⟨B,R,hR,hB,_⟩ := w
        refine ⟨B,R,hR,hB,hR.cancel (by omega) ?_⟩
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
    have w := u.add e
    rw [add_zero] at w
    convert w using 1
    rw [pow_succ,shiftY,pow_succ]
    ring

theorem shift (h : Before P Q m N i d) (hi : i < N) (hi' : 0 < i) (hm : 0 < m) (ha : 0 < a) (z : K)
    (hp : p ≤ d) (hj : j ≤ i) (hv : Value P (y K^p*Q) m N j v) :
    Value (subst (x K) (shiftY a z) P) (y K^p*subst (x K) (shiftY a z) Q) m N j v := by
  have u := (h.translate hi hi' ha (-z) (p:=p) (q:=0) (by omega) hj hv).shift hm ha z
  have hw : subst (x K) (shiftY a z) (shiftY a (-z)) = y K := by
    simp [shiftY,add_assoc]
  rw [pow_zero,one_mul,map_mul,map_pow,hw] at u
  exact u

theorem along (h : Before (P^t) Q m N i d) (hi : i < N) (hi' : 0 < i) (hm : 0 < m)
    (path : Shifts r s c k P Q U V) :
    ∀ {p j : ℕ} {v : K}, p ≤ d → j ≤ i → Value (P^t) (y K^p*Q) m N j v →
      Value (U^t) (y K^p*V) m N j v := by
  induction path with
  | refl => exact fun _ _ hv => hv
  | @push U V H a z _ t' _ _ _ ih =>
    have h' : Before (U^t) V m N i d :=
      fun j hj p hp => ih hp hj.le (h j hj p hp)
    intro p j v hp hj hv
    simpa only [map_pow] using h'.shift hi hi' hm t'.ap z hp hj (ih hp hj hv)

end Before

end J2.Residue
