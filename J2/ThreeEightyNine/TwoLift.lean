module

public import J2.ThreeEightyNine.TwoFixed

/-! # Lifting the quintic to ninth order by the tests at 728 and 727 -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K} {a : K → Arc K} {w : Arc K} {r : ℕ} {H : Plane K} {F L W : K[X]} {t p : K}

namespace Twin

theorem tune (g : Twin P Q R T f J A 4) (h : Charts P Q A b a)
    (hf : Mother f F L W c) (m : Forms A b F) :
    ∃ t p : K, t*entry (T 2) 3 65 = row T 4 (F^2*(X-C b)) ∧
      row T 4 ((X-C b)*(F*(m.quad p*F))) = 0 := by
  let d := row T 4 (F^2*(X-C b))
  let t := d/entry (T 2) 3 65
  have ht : t*entry (T 2) 3 65 = d := div_mul_cancel₀ _ g.toThree.seed
  have hd : d ≠ 0 := ht ▸ mul_ne_zero (g.active h hf m ht).1 g.toThree.seed
  let p := row T 4 ((X-C b)*(F*(m.quad 0*F)))/d
  refine ⟨t,p,ht,?_⟩
  rw [show (X-C b)*(F*(m.quad p*F)) =
    (X-C b)*(F*(m.quad 0*F))-C p*(F^2*(X-C b)) by
      unfold Forms.quad; rw [sub_zero,map_sub]; ring,
    map_sub,← smul_eq_C_mul,map_smul,smul_eq_mul]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ hd).symm

theorem seventh (g : Twin P Q R T f J A 4) (h : Charts P Q A b a) (hf : Mother f F L W c)
    (m : Forms A b F) (ht : t*entry (T 2) 3 65 = row T 4 (F^2*(X-C b)))
    (p : K) (hz : z^2 = A) : Van 7 ((a z).view z (m.Q₅ p t)) := by
  have hn : z ≠ 0 := fun he => g.ne (by rw [← hz,he]; simp)
  have he : 2*z*(a z).w*(z*(2*z*(a z).w)) = t := by
    apply mul_left_cancel₀ hn
    linear_combination g.balance h hf m ht hz
  have hd := g.calibrate h hf m hz
  have hh := (m.third_H _ hz p hd).mul (m.third_q _ hz hd)
  rw [he] at hh
  rw [Forms.Q₅,map_sub,map_mul,map_mul,map_pow,Arc.view_C,Arc.view_x,← pow_mul]
  exact hh.diff (Term.pure t _ _)

theorem eighth (g : Twin P Q R T f J A 4) (h : Charts P Q A b a) (hf : Mother f F L W c)
    (m : Forms A b F) (ht : t*entry (T 2) 3 65 = row T 4 (F^2*(X-C b)))
    (hp : row T 4 ((X-C b)*(F*(m.quad p*F))) = 0)
    (hz : z^2 = A) : Van 8 ((a z).view z (m.Q₅ p t)) := by
  have ha := (g.active h hf m ht).2
  have hd := g.calibrate h hf m hz
  obtain ⟨v,hv⟩ := (Fixed.fifth (ha z hz) hz m hd p t).top
    (g.seventh h hf m ht p hz) (by decide)
  have hj := m.test_q.mul (m.test_Q p t)
  have h₁ := ((Jet.line b).mul hj).first g (l:=728) (by decide) (by
    apply g.row_base hf
    rw [zero_mul,add_zero]
    exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_right _ _)
      (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)) _)
  rw [hp] at h₁
  have hn : z ≠ 0 := fun he => g.ne (by rw [← hz,he]; simp)
  have hu : z*(2*z*(a z).w) ≠ 0 :=
    mul_ne_zero hn (mul_ne_zero (mul_ne_zero (by norm_num) hn) (ha z hz))
  apply hv.zero
  apply (mul_eq_zero.mp (show z*(2*z*(a z).w)*v = 0 from ?_)).resolve_left hu
  apply g.compare_term h hz (r:=5) (by decide) (hj.beside g (by decide) (by decide)) h₁
  · rw [map_mul]; exact m.mid_q.mul (m.mid_Q _ _)
  · intro s hs
    rw [map_mul]
    exact (m.third_q _ hs (g.calibrate h hf m hs)).order.mul (g.seventh h hf m ht p hs)
  · exact fun s hs he => (ha s hs he).elim
  rw [map_mul,show (a z).gap = 1 by simp [Arc.gap,ha z hz]]
  exact (m.third_q _ hz hd).mul hv

theorem ninth (g : Twin P Q R T f J A 4) (h : Charts P Q A b a) (hf : Mother f F L W c)
    (m : Forms A b F) (ht : t*entry (T 2) 3 65 = row T 4 (F^2*(X-C b)))
    (hp : row T 4 ((X-C b)*(F*(m.quad p*F))) = 0)
    (hz : z^2 = A) : Van 9 ((a z).view z (m.Q₅ p t)) := by
  have ha := (g.active h hf m ht).2
  have hd := g.calibrate h hf m hz
  obtain ⟨v,hv⟩ := (Fixed.fifth (ha z hz) hz m hd p t).top
    (g.eighth h hf m ht hp hz) (by decide)
  have hj := (Jet.line b).mul (m.test_Q p t)
  have h₀ := hj.base g (l:=727) (by decide)
  rw [g.row_base hf (dvd_mul_of_dvd_right (dvd_mul_left F (m.quad p)) (X-C b))] at h₀
  have hn : z ≠ 0 := fun he => g.ne (by rw [← hz,he]; simp)
  apply hv.zero
  apply (mul_eq_zero.mp (show z*v = 0 from ?_)).resolve_left hn
  apply g.compare_term h hz (r:=4) (by decide) h₀
    (((Jet.line b).mul hj).beside g (by decide) (by decide))
  · rw [map_mul,mid_line]
    exact ((((Van.pure 3).right _).mul (m.mid_Q _ _)).low (by decide))
  · intro s hs
    rw [map_mul]
    exact (g.eighth h hf m ht hp hs).left _
  · exact fun s hs he => (ha s hs he).elim
  rw [map_mul,show (a z).gap = 1 by simp [Arc.gap,ha z hz]]
  exact (((a z).line z b).low (by decide : 1 ≤ 2)).mul hv

end Twin

end J2.ThreeEightyNine.Eights
