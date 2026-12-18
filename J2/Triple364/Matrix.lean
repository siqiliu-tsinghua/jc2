module

public import J2.Triple364.Root

/-! # Integer polynomial entries of the odd coefficient systems -/

@[expose] public section
noncomputable section
namespace J2.Triple364
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H W : Plane K} {f R : Polynomial K}
    {e p n k a b i m j l r s c : ℕ} {J z u t B D L : K}
variable {g F G U₀ V₀ : K[X]} {a₀ b₀ c₀ d₀ v₀ : K}

open Check.Horner

def step (r s : ℤ) (F : ℕ → List ℤ) (n i : ℕ) : List ℤ :=
  if i ≤ n then (F (n-i)).map (w r s n i*·) else []

theorem propagated {L : ℕ → List ℤ} (r s : ℤ) (n : ℕ)
    (hf : ∀ i, e ≤ i → f.coeff i = 0) {q : ℕ}
    (hg : ∀ j, 125*g.coeff j*u^j = u^(5+q)*val t (L j)) :
    125*u^n*(cross r s f g).coeff n = u^5 *
      ∑ i ∈ Finset.range e, val t (step r s L n i)*(u^(q+i)*f.coeff i) := by
  rw [cross_sum r s n hf,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [step]
  by_cases hi : i ≤ n
  · rw [ite_eq_left hi,ite_eq_left hi,val_scale]
    have hh := hg (n-i)
    rw [pow_add] at hh
    rw [pow_add,show u^n = u^i*u^(n-i) by rw [← pow_add,Nat.add_sub_of_le hi]]
    linear_combination (w r s n i:K)*f.coeff i*u^i*hh
  rw [ite_eq_right hi,ite_eq_right hi,val]
  ring

def leftTerm (m n i : ℕ) := step (10-(m:ℤ)) 14 right n i
def rightTerm (m n i : ℕ) := step ((m:ℤ)-14) (-10) left n i

def raw (m n j : ℕ) :=
  if j < 5 then leftTerm m n j else rightTerm m n (j-5)

def vector (P Q : Plane K) (u : K) (m j : ℕ) :=
  if j < 5 then u^(2+j)*(coeffX P m).coeff j else u^(j-5)*(coeffX Q m).coeff (j-5)

abbrev Matrix := ℕ → ℕ → List ℤ

def applyRow (M : Matrix) (t : K) (v : ℕ → K) (n : ℕ) :=
  ∑ j ∈ Finset.range 12, val t (M n j)*v j

theorem transform (hp : Table P 5) (hq : Table Q 7) (hr : Root P Q u t)
    (he : EvenTo m (coeffX P)) (hv : EvenTo m (coeffX Q)) (ho : m%2 = 1) (n : ℕ) :
    125*u^n*(X*coeffX (localJac 10 14 P Q) m).coeff n =
      u^5*applyRow (raw m) t (vector P Q u m) n := by
  have hh : X*coeffX (localJac 10 14 P Q) m =
      cross (10-(m:ℤ)) 14 (coeffX P m) (border Q) +
      cross ((m:ℤ)-14) (-10) (coeffX Q m) (border P) := by
    rw [first he hv ho,cross,cross]
    push_cast
    ring
  have h₅ : ∀ i, 5 ≤ i → (coeffX P m).coeff i = 0 := fun i hi => hp.off (by omega)
  have h₇ : ∀ i, 7 ≤ i → (coeffX Q m).coeff i = 0 := fun i hi => hq.off (by omega)
  rw [hh,coeff_add,mul_add,propagated _ _ n h₅ (q := 2) hr.second,
    propagated _ _ n h₇ (q := 0) hr.first,← mul_add,applyRow,
    show 12 = 5+7 by decide,Finset.sum_range_add]
  congr 2

end J2.Triple364
