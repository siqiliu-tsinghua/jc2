module

public import J2.FourSplit.Split
public import J2.Moment.Three
public import J2.Residue.ReadZoom

/-! # Orders of the three translated rows at the ramified split -/

@[expose] public section
noncomputable section
namespace J2.FourSplit
open Polynomial Residue Moment Cluster

variable {K : Type*} [Field K] {P Q U V G : Plane K}
  {A B C' : Polynomial K} {i j d : ℕ} {z v : K}

theorem Four.order (f : Four U V) (hp : border U = X^8)
    (h : Mark U (y K^j*V) 8 A) (hj : j ≤ 2) (hd : 2*d ≤ 9*(j+5)+6) :
    X^d ∣ A := by
  have hq : zoom 9 2 V = x K^(9*12)*focus 9 2 12 V := zoom_eq (m := 9*12) f.tie.second
  have hy : zoom 9 2 (y K^j*V) = x K^(9*(j+12))*(y K^j*focus 9 2 12 V) := by
    rw [map_mul,map_pow,hq,show zoom 9 2 (y K) = x K^9*y K by rw [zoom,subst_y],
      mul_pow,← pow_mul,Nat.mul_add,pow_add]
    ring
  obtain ⟨B,R,hR,hB,hc⟩ := (h.poly hp).jet (N := 300) (by decide) (by decide)
  apply X_pow_dvd_iff.mpr
  intro i hi
  have hv : Value U (y K^j*V) 8 300 i (A.coeff i) := ⟨_,_,hR,hB.trans hp,hc i (by omega)⟩
  by_contra hn
  have hlo := hv.zoom_min (n := 9*(j+12)) hn (by decide) (by decide) (by decide) f.tie.first
    ⟨_,hy⟩ (by omega)
  apply hn
  apply f.early (i := 2*i+9*7-9*(j+12)) (G := y K^j) (by omega)
  exact hv.zoom_to (by decide) (by decide) (by decide) f.tie.first hy (by omega) (by omega)

theorem translate {r s c k : ℕ} (path : Shifts r s c k (center z P) (center z Q) U V) :
    ∃ p : Polynomial K, U = move p P ∧ V = move p Q := by
  induction path with
  | refl => exact ⟨-C z,by simp [move,moveY,center],by simp [move,moveY,center]⟩
  | @push _ _ _ i w _ t _ _ _ ih =>
    obtain ⟨p,rfl,rfl⟩ := ih
    refine ⟨p-C w*X^i,?_,?_⟩ <;>
      simp [move,moveY,subst_subst,subst_along,shiftY,sub_eq_add_neg,add_assoc,add_comm]

/-- In the translated coordinate the two products in the determinant
start in degrees 59 and 60. In the original coordinate both stop at 58. -/
theorem determinant [CharZero K] [IsAlgClosed K]
    (g : UnitChart (center z P) (center z Q) 2 3 20 7 4) (hp : border (center z P) = X^8)
    (ha : Mark P Q 8 A) (hb : Mark P (y K*Q) 8 B) (hc : Mark P (y K*(y K*Q)) 8 C')
    (h₁ : A.natDegree ≤ 25) (h₂ : B.natDegree ≤ 29) (h₃ : C'.natDegree ≤ 33) :
    A.coeff 25*C'.coeff 33 = B.coeff 29*B.coeff 29 := by
  obtain ⟨U,V,path,f⟩ := split g
  have hu := path.border_eq.1.trans hp
  obtain ⟨p,rfl,rfl⟩ := translate path
  have hd : X^25 ∣ A := f.order hu (j := 0)
    (by rw [pow_zero,one_mul]; exact ha.shift (by decide) p) (by decide) (by decide)
  have he : X^30 ∣ B+p*A := f.order hu (j := 1)
    (by rw [pow_one]; exact ha.next hb (by decide) p) (by decide) (by decide)
  have hf : X^34 ∣ C'+p*B+p*(B+p*A) := f.order hu (j := 2)
    (by rw [pow_two,mul_assoc]; exact ha.third hb hc (by decide) p) (by decide) (by decide)
  have ht : X^59 ∣ A*C'-B*B := by
    rw [show A*C'-B*B = A*(C'+p*B+p*(B+p*A))-(B+p*A)*(B+p*A) by ring]
    refine dvd_sub ?_ ?_
    · rw [show 59 = 25+34 by decide,pow_add]
      exact mul_dvd_mul hd hf
    apply (pow_dvd_pow X (by decide : 59 ≤ 30+30)).trans
    rw [pow_add]
    exact mul_dvd_mul he he
  have hz := X_pow_dvd_iff.mp ht (25+33) (by decide)
  rw [coeff_sub,coeff_mul_add_eq_of_natDegree_le h₁ h₃,
    show 25+33=29+29 by decide,coeff_mul_add_eq_of_natDegree_le h₂ h₂] at hz
  exact sub_eq_zero.mp hz

end J2.FourSplit
