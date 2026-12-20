module

public import J2.ThreeEightyNine.TwoLift

/-! # Six first-order tests eliminate the adjustment to the quadratic -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K} {a : K → Arc K} {w : Arc K} {r : ℕ} {H : Plane K} {F L W : K[X]} {t p : K}

theorem Gains.twice {d e : ℕ} {D U V D' U' V' : K[X]} (h : Gains A b a (G*H) i j k)
    (g : Twin P Q R T f J A 4) (hc : Charts P Q A b a) (hf : Mother f F L W c)
    (ha : Active A a) (hG : Jet K d G D U V) (hH : Jet K e H D' U' V')
    (hD : F ∣ D) (hD' : F ∣ D')
    (hb : 719+(d+e) ≤ 750 ∧ 719+(d+e)+1 ≤ i+723 ∧ 2*(719+(d+e))+1 ≤ j+1446) :
    row T 4 (D*D') = 0 :=
  h.read g hc hf (hG.mul hH)
    (dvd_add (dvd_mul_of_dvd_left hD _) (dvd_mul_of_dvd_right hD' _)) hb (.inl ha)

namespace Twin

theorem six (g : Twin P Q R T f J A 4) (h : Charts P Q A b a) (hf : Mother f F L W c)
    (m : Forms A b F) (ht : t*entry (T 2) 3 65 = row T 4 (F^2*(X-C b)))
    (hp : row T 4 ((X-C b)*(F*(m.quad p*F))) = 0) :
    SixTests (residue T F (m.quad p)) F (m.quad p) (X-C b) := by
  have ha := (g.active h hf m ht).2
  have hQ : Gains A b a (m.Q₅ p t) 3 9 0 :=
    ⟨m.mid_Q p t,fun _ hz => g.ninth h hf m ht hp hz,fun _ _ _ => Van.nil _⟩
  obtain ⟨hq,hH⟩ := g.gains h hf m
  have hZ := Gains.line A b a
  have hj := m.test_Q p t
  have hD := dvd_mul_left F (m.quad p)
  have h₀ := (hq.mul hQ).twice g h hf ha m.test_q hj (dvd_refl _) hD (by decide)
  have h₂ := ((hZ.mul hQ).mul hQ).twice g h hf ha ((Jet.line b).mul hj) hj
    (dvd_mul_of_dvd_right hD _) hD (by decide)
  have h₃ := (((hZ.pow 2).mul hQ).mul hQ).twice g h hf ha ((Jet.line b).sq.mul hj) hj
    (dvd_mul_of_dvd_right hD _) hD (by decide)
  have h₄ := ((((hZ.pow 2).mul (hH p)).mul hQ).mul hQ).twice g h hf ha
    (((Jet.line b).sq.mul (m.test_H p)).mul hj) hj (dvd_mul_of_dvd_right hD _) hD (by decide)
  have h₅ := (((hZ.pow 2).mul (hQ.pow 2)).mul hQ).twice g h hf ha
    ((Jet.line b).sq.mul hj.sq) hj
    (dvd_mul_of_dvd_right (hD.trans (dvd_pow_self _ (by decide))) _) hD (by decide)
  have he (D : K[X]) : residue T F (m.quad p) D = row T 4 (F^2*m.quad p*D) := rfl
  constructor
  · rw [he]; convert h₀ using 2; ring
  · rw [he]; convert hp using 2; ring
  · rw [he]; convert h₂ using 2; ring
  · rw [he]; convert h₃ using 2; ring
  · rw [he]; convert h₄ using 2; ring
  · rw [he]; convert h₅ using 2; ring
  intro G
  rw [he,show F^2*m.quad p*(F^2*G) = F^(1+3*1)*(m.quad p*G) by ring]
  exact g.toThree.full_denominator hf (r:=1) (by decide) _

theorem uncorrected (g : Twin P Q R T f J A 4) (h : Charts P Q A b a)
    (hf : Mother f F L W c) (m : Forms A b F) (ht : t*entry (T 2) 3 65 = row T 4 (F^2*(X-C b)))
    (hp : row T 4 ((X-C b)*(F*(m.quad p*F))) = 0) : p = 0 :=
  g.toThree.erase hf (m.expansion p) (m.degree p) (g.six h hf m ht hp)

end Twin

end J2.ThreeEightyNine.Eights
